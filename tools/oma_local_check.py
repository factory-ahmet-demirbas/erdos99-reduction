#!/usr/bin/env python3
"""Local checks for Erdos 99 Lean files, with the rules of the lefttosolve.com checker.
Everything runs on this computer: no lease, no fork, no GitHub login, no call to the site.

  python3 oma_local_check.py lint   FILE.lean   static rules of the site only (no Lean needed, under a second)
  python3 oma_local_check.py quick  FILE.lean   fast compile for drafts (seconds). Not a verdict, see below
  python3 oma_local_check.py lemmas FILE.lean   static rules, then compile exactly as the site does, then an
                                                axiom audit of every declaration of the file
  python3 oma_local_check.py audit  FILE.lean   the same compile and axiom audit without the static rules, for a
                                                file that is not meant for submission (#print, strings, ...)
  python3 oma_local_check.py final  FILE.lean   the site's own tools/lint.py and tools/check.sh on a complete
                                                submission file (a proof, a step proof or a reduction)
  python3 oma_local_check.py setup-r2           install the public reduction R2 as a library in the Lean checkout,
                                                so that files can start with `import OMAReductions.R_Erdos99_erdos_99_R2`
  python3 oma_local_check.py assemble OUT.lean PART1.lean [PART2.lean ...]
                                                write one submission-shaped file from several files (no Lean needed)

quick   compiles a copy of the file with the word `module` put in front. Lean then loads only the public part of
        Mathlib (about 2 GB instead of 5.3 GB), which takes seconds instead of a minute and a half. `sorry`, #check,
        exact? and the like are allowed and their output is shown. The result is almost always the same as the
        real compile, but not always (a few definitions cannot be unfolded in this mode, and the axioms are not
        audited), so a file counts as Lean-checked only after `lemmas` or `final` passes.
lemmas  is the real thing for a file of lemmas (no OMA.solution needed): same compiler call as the site, and every
        declaration must depend on no axiom besides propext, Classical.choice, Quot.sound.
audit   is `lemmas` without the static rules. A declaration that depends on sorry gives INCOMPLETE (exit 3).
final   needs the file to be a complete submission. --id says which one (default Erdos99.erdos_99, that is
        proofs/Erdos99.erdos_99.lean; Erdos99.erdos_99.R2.H1 for a step proof; Erdos99.erdos_99.R3 for a new reduction).
assemble  joins the parts in the given order into OUT.lean, which imports only the problem file (and the Mathlib
        modules the parts import), as proofs/Erdos99.erdos_99.lean must. If a part imports the R2 library, the text
        of R2 is pasted in first. Each part goes into its own `section ... end`, so that its `open` lines do not
        reach the next part, as when it was a file of its own. It only writes the file: check OUT.lean with
        `quick`, `lemmas` or `final` afterwards.

Options
  --fc DIR         formal-conjectures checkout at the pinned commit with the Mathlib cache
                   (default: $OMA_FC, else ~/fc, else ~/erdos99/open-math-agents/.oma/formal-conjectures)
  --site DIR       where tools/lint.py, tools/check.sh and data/catalog.json of the site are
                   (default: $OMA_SITE_REPO, else the site-mini folder next to this script, else ~/oma)
  --r2 FILE        the public reduction file (default: R2.lean next to this script)
  --id ID          final mode: the id the file is submitted for
  --allow-sorry    lemmas mode: accept `sorry` and list the declarations that depend on it
  --timeout SEC    compile time limit (default 1800 = the site's 30 minutes)

Exit code: 0 passed (assemble: file written). 1 a rule, the compiler or the audit failed. 2 the tool could not run.
3 lemmas mode with --allow-sorry: compiles, but some declarations still depend on sorry.
The full compiler output of the run that finished last is kept in /tmp/oma_local_check.last.log.
At most two compiles and one more `quick` run at a time on a computer (locks in /tmp): a further call waits
for a free place. `final` and `setup-r2` run alone, because they write into the Lean checkout.

Rules snapshot: tools/lint.py of lefttosolve2/open-math-agents at commit 059bee8cd (2026-11-28).
"""
import argparse, ast, fcntl, json, os, re, resource, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
PROBLEM_ID = "Erdos99.erdos_99"
PROBLEM_MODULE = "FormalConjectures.ErdosProblems.«99»"
UPSTREAM_DECL = "Erdos99.erdos_99"
R2_ID = "Erdos99.erdos_99.R2"
R2_MODULE = "OMAReductions.R_Erdos99_erdos_99_R2"
R2_QUICK_MODULE = "OMAQuick.R_Erdos99_erdos_99_R2"
SLOTS = ("/tmp/oma_lean_compile.lock", "/tmp/oma_lean_compile.2.lock", "/tmp/oma_lean_compile.quick.lock")
WAITING = ("waiting for a free place: other Lean compiles are running on this computer "
           "(at most two at a time, and one more `quick`; `final` and `setup-r2` run alone)")
LAST_LOG = "/tmp/oma_local_check.last.log"

# Verbatim copy of BANNED in tools/lint.py (commit 059bee8cd). Used only when --site has no tools/lint.py.
BANNED_SNAPSHOT = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\baxioms\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b",
    r"\bopaque\b", r"\bimplemented_by\b", r"\bextern\b", r"\bmacro\w*", r"\bsyntax\w*", r"\belab\w*", r"\bnotation\w*",
    r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b", r"\binitialize\b", r"\bbuiltin_initialize\b", r"\brun_cmd\b",
    r"\brun_tac\b", r"\brun_elab\b", r"\bby_elab\b", r"\battribute\b", r"\bdeclare_\w+", r"\bmeta\b", r"\bIO\b",
    r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)", r"\bdecide\s*:=\s*true", r"\bimport\s+Lean\b",
    r"#(eval|print|check|reduce|exit|guard|help|lint|find|synth|where|show|time|output|widget|html|norm_num|simp|conv|"
    r"parse|test|explode|long_names|search|loogle|leansearch|moogle|import|min_imports|unused|sample|allow|define|stop|"
    r"count_heartbeats|adaptation_note|align|mathlib|tactic|kernel|compile|leanchecker|version|guard_msgs|trans|redundant)\w*",
]


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def die(msg):
    print("error: " + msg, file=sys.stderr)
    sys.exit(2)


def strip_comments_snapshot(s, errors):
    """Same logic as strip_comments in tools/lint.py: `--` to end of line and nested /- -/ are removed."""
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            res.append(s[i])
        i += 1
    if depth:
        errors.append("unterminated block comment")
    return "".join(res)


def mask_comments(s):
    """Comments blanked out instead of removed (newlines stay), so that a position in the result is a position
    in the file. Used only to tell on which lines a rule is broken; the verdict uses the site's own function."""
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            j = n if j < 0 else j
            res.append(" " * (j - i))
            i = j
            continue
        if s.startswith("/-", i):
            depth += 1
            res.append("  ")
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            res.append("  ")
            i += 2
            continue
        res.append(s[i] if depth == 0 or s[i] == "\n" else " ")
        i += 1
    return "".join(res)


def lines_of(pattern, masked, limit=6):
    """' (line 3, 17)' for the lines of the file on which the pattern occurs outside comments."""
    hits = sorted({masked.count("\n", 0, m.start()) + 1 for m in re.finditer(pattern, masked)})
    if not hits:
        return ""
    more = f", and {len(hits) - limit} more" if len(hits) > limit else ""
    return f" (line {', '.join(map(str, hits[:limit]))}{more})"


def site_rules(site):
    """(BANNED, strip_comments, origin): from the site's tools/lint.py when available, else the snapshot."""
    lint = os.path.join(site, "tools", "lint.py") if site else ""
    if lint and os.path.isfile(lint):
        try:
            tree = ast.parse(read(lint))
            ns = {"errors": [], "re": re}
            banned = None
            for node in tree.body:
                if isinstance(node, ast.FunctionDef) and node.name == "strip_comments":
                    exec(compile(ast.Module([node], []), "lint", "exec"), ns)
                if isinstance(node, ast.Assign) and any(getattr(t, "id", "") == "BANNED" for t in node.targets) \
                        and isinstance(node.value, ast.List):
                    banned = ast.literal_eval(node.value)
            if banned and "strip_comments" in ns:
                def strip(s, errors, _ns=ns):
                    _ns["errors"] = errors
                    return _ns["strip_comments"](s)
                return banned, strip, lint
        except Exception as e:  # fall back to the snapshot
            print(f"note: could not read the rules from {lint} ({e}); using the embedded snapshot")
    return BANNED_SNAPSHOT, strip_comments_snapshot, "embedded snapshot (commit 059bee8cd)"


def static_rules(path, site, allow_sorry=False):
    """The rules tools/lint.py applies to every file, plus its import and upstream-declaration rules.
    The `exactly one OMA.solution` rule is not applied here (a lemma file has none): `final` applies it.
    Returns (errors, warnings, origin of the rules, True when the file imports the R2 library)."""
    errors, warnings = [], []
    banned, strip, origin = site_rules(site)
    raw = open(path, "rb").read()
    if len(raw) > 512 * 1024:
        errors.append("file larger than 512 KiB")
    try:
        src = raw.decode("utf-8")
    except UnicodeDecodeError:
        return ["file is not UTF-8"], warnings, origin, False
    code = strip(src, errors)
    masked = mask_comments(src)
    if '"' in code:
        errors.append("no double-quote characters (string literals) allowed" + lines_of('"', masked))
    if '"' in src and '"' not in code:
        warnings.append("double quote inside a comment: tools/lint.py accepts it today; safer to remove it")
    if "\u0000" in code:
        errors.append("NUL byte")
    for pat in banned:
        if allow_sorry and pat == r"\bsorry\b":
            continue
        m = re.search(pat, code)
        if m:
            errors.append(f"forbidden: {m.group(0)!r}" + lines_of(pat, masked))
    for m in re.finditer(r"@\[([^\]]*)\]", code):
        if m.group(1).strip() not in ("simp", "local simp"):
            errors.append(f"attribute @[{m.group(1)}] not allowed (only @[simp], @[local simp])"
                          + lines_of(re.escape(m.group(0)), masked))
    for m in re.finditer(r"\bset_option\s+([\w.]+)\s+(\S+)(\s+in\b)?", code):
        name, val, has_in = m.group(1), m.group(2), m.group(3)
        if name not in ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize") \
                or not val.isdigit() or not has_in:
            errors.append(f"set_option {name} {val} not allowed (only numeric maxHeartbeats/maxRecDepth/synthInstance.* with `in`)"
                          + lines_of(re.escape(m.group(0)), masked))
    lines = [l for l in code.splitlines() if l.strip()]
    imports = [l.strip() for l in lines if re.match(r"\s*import\b", l)]
    want, want_r2 = f"import {PROBLEM_MODULE}", f"import {R2_MODULE}"
    uses_r2 = bool(imports) and imports[0] == want_r2
    if not imports or imports[0] not in (want, want_r2):
        errors.append(f"first line must be: {want}   (or, for a step proof or a draft on top of R2: {want_r2})")
    elif uses_r2:
        warnings.append("the file imports the R2 library: right for proofs/Erdos99.erdos_99.R2.H<k>.lean and for drafts; "
                        "proofs/Erdos99.erdos_99.lean may import only the problem module (copy the R2 lemmas into it)")
    for l in imports[1:]:
        if not re.fullmatch(r"import Mathlib(\.[A-Za-z0-9_]+)*", l):
            errors.append(f"only Mathlib imports may follow the first import: {l!r}")
    body_started = False
    for l in lines:
        if re.match(r"\s*import\b", l):
            if body_started:
                errors.append("imports must come first")
                break
        else:
            body_started = True
    d = re.escape(UPSTREAM_DECL)
    if re.search(r"(?<![\w.])" + d + r"(?![\w.])", re.sub(r"type_of%\s*@" + d, "", code)):
        errors.append(f"the file must not use the upstream declaration {UPSTREAM_DECL} itself (only `type_of% @{UPSTREAM_DECL}`)"
                      + lines_of(r"(?<![\w.@])" + d + r"(?![\w.])", masked))
    for m in re.finditer(r"^(?:@\[[^\]]*\]\s*)?([a-z_]+)\b", code, re.M):
        if m.group(1) in ("class", "example", "mutual", "local", "scoped", "deriving", "export", "irreducible_def", "alias"):
            warnings.append(f"top-level command `{m.group(1)}` is not in the site's written list of allowed commands "
                            "(tools/lint.py does not reject it today)")
            break
    return errors, warnings, origin, uses_r2


AUDIT = r'''
-- ===== appended by oma_local_check.py (not part of the candidate file) =====
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array String := #[]
  let mut incomplete : Array String := #[]
  let mut count : Nat := 0
  for (c, info) in env.constants.map₂.toList do
    let user := (privateToUserName? c).getD c
    if user.isInternalDetail then continue
    unless (info matches .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _) do continue
    count := count + 1
    let axs ← liftCoreM (collectAxioms c)
    let extra := axs.filter (fun a => !allowed.contains a)
    if extra.contains ``sorryAx then incomplete := incomplete.push (toString user)
    let other := extra.filter (fun a => a != ``sorryAx)
    unless other.isEmpty do bad := bad.push s!"{user}: {other.toList}"
  logInfo m!"OMA-LOCAL-AUDIT declarations={count} sorry={incomplete.size} bad={bad.size}"
  unless incomplete.isEmpty do logInfo m!"OMA-LOCAL-AUDIT SORRY {incomplete.toList}"
  unless bad.isEmpty do logInfo m!"OMA-LOCAL-AUDIT BAD {bad.toList}"
'''


class compile_slot:
    """One of `places` for a Lean compile, or every place when `alone` (the commands that write into the Lean
    checkout). Compiles that run together share the pages of Mathlib they map: under the 5.1 GiB memory cap of a
    tool shell, two or three at once measured faster in total than one after the other. Each one adds its own
    heap, and four at once were not measured, so there are three places. The last is for `quick` only: a draft
    check then never waits behind two long compiles."""
    def __init__(self, places, alone=False):
        self.places, self.alone, self.held = places, alone, []

    def __enter__(self):
        files = [open(p, "a") for p in self.places]
        told = False
        while not self.held:
            for f in files:
                try:
                    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except OSError:
                    if not self.alone:
                        continue
                    told = told or print(WAITING, flush=True) is None
                    fcntl.flock(f, fcntl.LOCK_EX)
                self.held.append(f)
                if not self.alone:
                    break
            if not self.held:
                told = told or print(WAITING, flush=True) is None
                time.sleep(1)
        for f in files:
            if f not in self.held:
                f.close()
        return self

    def __exit__(self, *exc):
        for f in self.held:
            fcntl.flock(f, fcntl.LOCK_UN)
            f.close()
        self.held = []


def run_timed(cmd, cwd, timeout, env=None, places=SLOTS[:2], alone=False):
    with compile_slot(places, alone):
        t0 = time.time()
        try:
            p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout)
            rc, out = p.returncode, p.stdout.decode("utf-8", "replace")
        except subprocess.TimeoutExpired as e:
            rc, out = 124, (e.stdout or b"").decode("utf-8", "replace")
        dt = time.time() - t0
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss / 1024.0
    return rc, out, dt, rss


def need_fc(fc):
    if not os.path.isdir(os.path.join(fc, ".lake")):
        die(f"{fc} is not a prepared formal-conjectures checkout (see setup-notes/lean-and-site.md); pass --fc DIR")
    if shutil.which("lake") is None:
        die('lake is not on PATH; run: export PATH="$HOME/.elan/bin:$PATH"')


def need_r2_lib(fc, module):
    olean = os.path.join(fc, ".lake", "build", "lib", "lean", *module.split(".")) + ".olean"
    if not os.path.isfile(olean):
        die(f"the R2 library is not installed in {fc}.\nRun once: python3 {os.path.abspath(__file__)} setup-r2")


def compile_text(text, fc, timeout, shown_name, places=SLOTS[:2]):
    """Compile `text` as one file inside the Lean checkout, the way tools/check.sh does (lake env lean)."""
    sub = os.path.join(fc, f"OMALocal_{os.getpid()}.lean")
    with open(sub, "w", encoding="utf-8") as f:
        f.write(text)
    try:
        rc, out, dt, rss = run_timed(["lake", "env", "lean", os.path.basename(sub)], fc, timeout, places=places)
    finally:
        os.remove(sub)
    out = out.replace(os.path.basename(sub), shown_name)
    with open(LAST_LOG, "w", encoding="utf-8") as f:
        f.write(out)
    return rc, out, dt, rss


def has_errors(rc, out):
    return rc != 0 or re.search(r"(^|:)[0-9]+:[0-9]+: error", out, re.M) is not None


def show(lines, limit=160):
    if not lines:
        print("(no compiler output)")
    elif len(lines) <= limit:
        print("\n".join(lines))
    else:
        print("\n".join(lines[:limit]))
        print(f"... {len(lines) - limit} more lines: full output in {LAST_LOG}")


def print_static(errors, warnings, origin, as_todo=False):
    print(f"static rules from: {origin}")
    for w in warnings:
        print("warning:", w)
    if errors:
        print("STATIC RULES, to fix before `lemmas` or `final`:" if as_todo else "STATIC RULES FAILED:")
        for e in errors:
            print("  -", e)
    else:
        print("static rules: ok")


def mode_lint(a):
    errors, warnings, origin, _ = static_rules(a.file, a.site, a.allow_sorry)
    print_static(errors, warnings, origin)
    return 1 if errors else 0


def mode_quick(a):
    errors, warnings, origin, uses_r2 = static_rules(a.file, a.site, allow_sorry=True)
    need_fc(a.fc)
    src = read(a.file)
    if uses_r2:
        need_r2_lib(a.fc, R2_QUICK_MODULE)
        src = re.sub(r"(?m)^(\s*import\s+)" + re.escape(R2_MODULE) + r"[ \t]*$", lambda m: m.group(1) + R2_QUICK_MODULE, src, count=1)
    # `module` goes on the first line itself, so the line numbers in the messages are those of the file.
    rc, out, dt, rss = compile_text("module " + src, a.fc, a.timeout, os.path.basename(a.file),
                                    places=SLOTS[2:] + SLOTS[:2])
    show(out.splitlines())
    print(f"quick compile: exit={rc} wall={dt:.0f}s peak_rss={rss:.0f}MB")
    print_static(errors, warnings, origin, as_todo=True)
    if rc == 124:
        print("QUICK FAILED: timeout")
        return 1
    if has_errors(rc, out):
        print("QUICK FAILED: compiler errors. (Quick mode loads only the public part of Mathlib: if an error says that a "
              "definition is private or cannot be unfolded, check with `lemmas`, which compiles as the site does.)")
        return 1
    n_sorry = len(re.findall(r"declaration uses .sorry.", out))
    print(f"QUICK OK: no compiler error; {n_sorry} declaration(s) use sorry. Not a verdict: run `lemmas` (or `final`) "
          "before calling anything Lean-checked.")
    return 0


def mode_lemmas(a, static=True):
    if static:
        errors, warnings, origin, uses_r2 = static_rules(a.file, a.site, a.allow_sorry)
        print_static(errors, warnings, origin)
        if errors:
            return 1
    else:
        uses_r2 = R2_MODULE in split_imports(a.file)[0]
        print("static rules of the site: not applied (audit mode)")
    need_fc(a.fc)
    if uses_r2:
        need_r2_lib(a.fc, R2_MODULE)
    rc, out, dt, rss = compile_text(read(a.file) + "\n" + AUDIT, a.fc, a.timeout, os.path.basename(a.file))
    audit = [l for l in out.splitlines() if "OMA-LOCAL-AUDIT" in l]
    show([l for l in out.splitlines() if "OMA-LOCAL-AUDIT" not in l])
    print(f"compile: exit={rc} wall={dt:.0f}s peak_rss={rss:.0f}MB (site limits: 1800 s, about 6 GB)")
    if rc == 124:
        print("FAILED: timeout")
        return 1
    if has_errors(rc, out):
        print("FAILED: does not compile")
        return 1
    head = next((l for l in audit if "declarations=" in l), "")
    m = re.search(r"declarations=(\d+) sorry=(\d+) bad=(\d+)", head)
    if not m:
        print("FAILED: no audit report (the audit epilogue did not run)")
        return 1
    for l in audit:
        print("audit:", l.split("OMA-LOCAL-AUDIT", 1)[1].strip())
    if int(m.group(3)):
        print("FAILED: axioms outside propext, Classical.choice, Quot.sound (see BAD above)")
        return 1
    if int(m.group(2)):
        print("INCOMPLETE: compiles, but the declarations listed after SORRY depend on sorry")
        return 3
    if dt > 1500 or rss > 5500:
        print("warning: close to the site's limits (30 minutes, about 6 GB)")
    print("PASSED: compiles as on the site; every declaration uses only propext, Classical.choice, Quot.sound"
          + ("" if static else ". Not a submission check: the site's static rules were not applied."))
    return 0


def as_module(text):
    """R2 as a Lean `module` whose declarations are all public and unfoldable: what quick mode imports."""
    lines = text.split("\n")
    idx = [i for i, l in enumerate(lines) if re.match(r"\s*import\b", l)]
    for i in idx:
        lines[i] = re.sub(r"^\s*import\b", "public import", lines[i])
    lines[idx[0]] = "module " + lines[idx[0]]
    lines[idx[-1]] += "\n@[expose] public section"
    return "\n".join(lines)


def find_r2(a):
    for p in (a.r2, os.path.join(HERE, "R2.lean"), os.path.join(a.site, "reductions", R2_ID + ".lean")):
        if p and os.path.isfile(p):
            return p
    die("the reduction file R2.lean was not found; pass --r2 FILE")


def mode_setup_r2(a):
    need_fc(a.fc)
    text = read(find_r2(a))
    lakefile = os.path.join(a.fc, "lakefile.toml")
    conf = read(lakefile)
    add = "".join(f'\n[[lean_lib]]\nname = "{lib}"\nglobs = ["{lib}.+"]\n'
                  for lib in ("OMAReductions", "OMAQuick") if f'name = "{lib}"' not in conf)
    if add:
        with open(lakefile, "a", encoding="utf-8") as f:
            f.write(add)
    for module, body in ((R2_MODULE, text), (R2_QUICK_MODULE, as_module(text))):
        dest = os.path.join(a.fc, *module.split(".")) + ".lean"
        os.makedirs(os.path.dirname(dest), exist_ok=True)
        if not (os.path.isfile(dest) and read(dest) == body):
            with open(dest, "w", encoding="utf-8") as f:
                f.write(body)
        rc, out, dt, rss = run_timed(["lake", "build", module], a.fc, 3600, places=SLOTS, alone=True)
        print(f"lake build {module}: exit={rc} wall={dt:.0f}s peak_rss={rss:.0f}MB")
        if rc != 0:
            print(out[-4000:])
            print("FAILED: the R2 library did not build")
            return 1
    print(f"PASSED: R2 installed. Files may start with: import {R2_MODULE}")
    return 0


def reductions_needed(tid):
    """Reductions whose file must be present to check `tid`: every prefix `….R<n>` that is followed by `.H<k>`."""
    return [tid[:m.end()] for m in re.finditer(r"\.R\d{1,2}(?=\.H[1-4](?:\.|$))", tid)]


def mode_final(a):
    for rel in ("tools/lint.py", "tools/check.sh", "data/catalog.json"):
        if not os.path.isfile(os.path.join(a.site, rel)):
            die(f"{a.site} has no {rel}; pass --site DIR (the site-mini folder, or a clone of the site repository)")
    need_fc(a.fc)
    kind = "reductions" if re.fullmatch(r".+\.R\d{1,2}", a.id) else "proofs"
    # A private copy of the site's checker, with only the reductions this file needs: tools/check.sh copies every
    # file of <its root>/reductions into the Lean checkout, and the real repository has thousands.
    tmp = tempfile.mkdtemp(prefix="oma_final_")
    try:
        for d in ("tools", "data", kind):
            os.makedirs(os.path.join(tmp, d), exist_ok=True)
        for rel in ("tools/lint.py", "tools/check.sh", "tools/oma_audit.lean", "tools/large_proofs.txt",
                    "data/catalog.json", "data/placeholders.json"):
            if os.path.isfile(os.path.join(a.site, rel)):
                shutil.copyfile(os.path.join(a.site, rel), os.path.join(tmp, rel))
        for rid in reductions_needed(a.id):
            src = os.path.join(a.site, "reductions", rid + ".lean")
            if not os.path.isfile(src) and rid == R2_ID:
                src = find_r2(a)
            if not os.path.isfile(src):
                die(f"the reduction file for {rid} is missing ({src})")
            os.makedirs(os.path.join(tmp, "reductions"), exist_ok=True)
            shutil.copyfile(src, os.path.join(tmp, "reductions", rid + ".lean"))
        rel = f"{kind}/{a.id}.lean"
        shutil.copyfile(a.file, os.path.join(tmp, rel))
        env = dict(os.environ, OMA_FC=a.fc)
        rc, out, dt, rss = run_timed(["bash", "tools/check.sh", rel, "verdict.json"], tmp, a.timeout + 1500, env, places=SLOTS, alone=True)
        if out.strip():
            print(out.strip()[-2000:])
        try:
            d = json.loads(read(os.path.join(tmp, "verdict.json")))
        except Exception:
            print("FAULT: tools/check.sh wrote no verdict")
            return 2
        log = d.get("log") or ""
        with open(LAST_LOG, "w", encoding="utf-8") as f:
            f.write(log)
        if log:
            print(log[-4000:])
        print(f"tools/check.sh on {rel}: wall={dt:.0f}s peak_rss={rss:.0f}MB")
        print(f"{str(d.get('verdict', '?')).upper()}: {d.get('reason', '')}")
        return 0 if d.get("verdict") == "accepted" else (2 if d.get("verdict") == "fault" else 1)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def split_imports(path):
    """(modules the file imports, the text of the file without its import lines)."""
    src = read(path)
    mods, body = [], []
    for raw, masked in zip(src.split("\n"), mask_comments(src).split("\n")):
        m = re.match(r"\s*import\s+(\S+)\s*$", masked)
        if m:
            mods.append(m.group(1))
        else:
            body.append(raw)
    return mods, "\n".join(body).strip("\n")


def mode_assemble(a):
    out, parts = a.file, [os.path.abspath(p) for p in a.parts]
    if not parts:
        die("usage: assemble OUT.lean PART1.lean [PART2.lean ...]")
    for p in parts:
        if not os.path.isfile(p):
            die(f"no such file {p}")
        if os.path.exists(out) and os.path.samefile(p, out):
            die(f"{out} is both the output and a part")
    mathlib, bodies, errors, want_r2 = [], [], [], False
    for p in parts:
        mods, body = split_imports(p)
        for m in mods:
            if m == R2_MODULE:
                want_r2 = True
            elif re.fullmatch(r"Mathlib(\.[A-Za-z0-9_]+)*", m):
                if m not in mathlib:
                    mathlib.append(m)
            elif m != PROBLEM_MODULE:
                errors.append(f"{os.path.basename(p)}: `import {m}` cannot be part of a submission file")
        bodies.append((os.path.basename(p), body))
    if errors:
        print("ASSEMBLE FAILED:")
        for e in errors:
            print("  -", e)
        return 1
    if want_r2:
        r2 = find_r2(a)
        if not any(os.path.samefile(r2, p) for p in parts):
            bodies.insert(0, (f"{R2_ID}, the public reduction, unchanged", split_imports(r2)[1]))
    text = f"import {PROBLEM_MODULE}\n" + "".join(f"import {m}\n" for m in mathlib)
    for name, body in bodies:
        text += f"\n-- ===== {name} =====\nsection\n\n{body}\n\nend\n"
    with open(out, "w", encoding="utf-8") as f:
        f.write(text)
    size = len(text.encode("utf-8"))
    print(f"wrote {out}: {len(bodies)} part(s) [{'; '.join(n for n, _ in bodies)}], {size} bytes "
          f"({100.0 * size / (512 * 1024):.0f}% of the site's 512 KiB limit)")
    errors, warnings, origin, _ = static_rules(out, a.site)
    print_static(errors, warnings, origin, as_todo=True)
    print("ASSEMBLED. Not checked: run `quick`, `lemmas` or `final` on it.")
    return 0


def first_dir(*cands):
    for c in cands:
        if c and os.path.isdir(os.path.expanduser(c)):
            return os.path.expanduser(c)
    return os.path.expanduser(cands[-1])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("mode", choices=["lint", "quick", "lemmas", "audit", "final", "setup-r2", "assemble"])
    ap.add_argument("file", nargs="?")
    ap.add_argument("parts", nargs="*", help="assemble mode only: the files to join, in order")
    ap.add_argument("--fc", default=os.environ.get("OMA_FC") or first_dir(
        "~/fc", "~/erdos99/open-math-agents/.oma/formal-conjectures", "~/fc"))
    ap.add_argument("--site", default=os.environ.get("OMA_SITE_REPO") or first_dir(os.path.join(HERE, "site-mini"), "~/oma"))
    ap.add_argument("--id", default=PROBLEM_ID)
    ap.add_argument("--r2", default="")
    ap.add_argument("--allow-sorry", action="store_true")
    ap.add_argument("--timeout", type=int, default=1800)
    a = ap.parse_args()
    a.fc = os.path.abspath(os.path.expanduser(a.fc))
    a.site = os.path.abspath(os.path.expanduser(a.site))
    if a.r2:
        a.r2 = os.path.abspath(os.path.expanduser(a.r2))
    if a.mode == "setup-r2":
        sys.exit(mode_setup_r2(a))
    if not a.file:
        ap.error("FILE is required for this mode")
    a.file = os.path.abspath(a.file)
    if a.mode == "assemble":
        sys.exit(mode_assemble(a))
    if a.parts:
        ap.error("only one FILE for this mode")
    if not os.path.isfile(a.file):
        die(f"no such file {a.file}")
    if a.mode == "audit":
        sys.exit(mode_lemmas(a, static=False))
    sys.exit({"lint": mode_lint, "quick": mode_quick, "lemmas": mode_lemmas, "final": mode_final}[a.mode](a))


if __name__ == "__main__":
    main()
