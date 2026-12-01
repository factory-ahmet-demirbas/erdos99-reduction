# Checks

Which builds were run, on which computers, and with which results. State of this file: 1 Dec 2026, 00:50 UTC.

## 1. Builds of the Lean text before the comment edits

The 25 source files of this repository differ by comments only from the files of the two builds of this section (see section 2). `modules.json` gives bytes and sha256 of every file before and after the edits.

**Original build**, 30 Nov 2026, computer A (Linux, 4 CPUs, 7.9 GB of memory). One call of `lean` 4.33.1 per module, one after the other, against a checkout of formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. Result: all 25 modules with exit code 0, no error and no `sorry` warning; 3,705 s of wall time in total, 69 to 410 s per module; peak resident memory of one compile 4.1 to 4.5 GB, most of it the compiled Mathlib that Lean maps into memory. The `#print axioms` commands of the files printed `[propext, Classical.choice, Quot.sound]`. The output is in `logs/original-build/`; `modules.json` has time and memory per module (`original_build`). One correction: the field `sorry_warnings` of `logs/original-build/build.log` was counted by a search for the warning with straight quotes, but Lean 4.33.1 writes it with backquotes (``declaration uses `sorry` ``), so that field could not have shown a warning. The claim does not rest on it: a search of the 25 output files for the word `sorry` in any spelling finds no line, and the 25 source files do not contain the word. `build-all.sh` of this repository counts every line that contains the word.

**Second build**, 30 Nov 2026, computer B (Linux, 4 CPUs, 7.8 GB of memory), by another agent of the project with a driver script of its own: the same setup and the same call of `lean` per module, in the same order. By its report all 25 modules compiled with exit code 0, no error line and no line that contains `sorry` (it tried this test on a file with a `sorry`, where it fires), in 3,291 s, and a file outside the chain printed the same three axioms for `StepH2.holds`, `StepH3.holds`, `StepH4.holds` and `SiteCheck.target_of_FP19`. The module `Reduction.Solution` used about 4.5 GB of memory of its own there, the other modules at most 1.8 GB. The same report has two further checks. A scan of the 25 sources found none of the words `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern` as a whole word and no import outside Mathlib, formal-conjectures and the chain; the compiled modules hold 5,010 constants, among them no axiom, no opaque constant and none that uses `sorryAx` directly. And the type of each of `StepH2.holds`, `StepH3.holds`, `StepH4.holds` is the hypothesis `H2`, `H3`, `H4` of the site-format file itself, not a copy of its text.

## 2. The comment edits

After these two builds the sources were prepared for publication. The edits are inside comments only:

- the twelve files that contain text of N. Stewart's Erdos-99-Partial got a first comment that names the source repository, the source files, the commit, the licence and the changes;
- session identifiers and paths of the working folders of the project were removed from comments;
- one sentence of the header comment of `SRC/OMAReductions/R_Erdos99_erdos_99_R3.lean` was corrected: "`H1` is as hard as the target ..." in place of "`H1` is not weaker than the target ...".

A script split every file into comments and the rest, before and after the edits, and compared the rest line by line, without empty lines and without white space at the ends of lines: identical for all 25 files (47,152 lines of code). `diff` marks 399 lines in 97 places, 113 lines of the files before the edits and 286 lines of the files after them; each of these lines lies wholly inside a comment. Doc comments count as comments here; Lean stores them with the compiled file, but they are not part of a statement or a proof.

## 3. Builds of this tree

| Build | Computer | Commands | Result |
|---|---|---|---|
| First test of the Lake project | A | `lake update` (it wrote `lake-manifest.json`), `lake exe cache get`, then `./build-all.sh SkeletonChain.Interface` | all with exit code 0. `SkeletonChain.Interface` compiled in 124 s of wall time with peak memory 4,026 MB; its output has no error and no line with the word `sorry`. `lake env lean` on a test file that imports the module also ended with exit code 0. |
| Full build from a fresh copy of the first version of the zip of this tree (what changed after it: below the table) | A | `lake exe cache get`, `./build-all.sh` | all 25 modules with exit code 0, no line that reports an error and no line with the word `sorry`. Started 23:14 UTC on 30 Nov 2026, ended 00:20 UTC on 1 Dec 2026. `lake exe cache get` cloned the ten dependencies from GitHub and unpacked the compiled Mathlib in 169 s; the 8,689 packed files of the compiled Mathlib were already on the computer from earlier work of the project (the command wrote `No files to download`), so their download was not tested. The 25 calls of `lake build <module>` took 3,680 s of wall time together, 109 to 285 s each; the first one also compiled the 282 modules of formal-conjectures that the problem file needs. Peak resident memory of one call: 4,003 to 4,348 MB. The plain `lake build` at the end, which builds the whole library, found nothing left to compile: 9,014 jobs, the stored output of 21 modules of this repository shown again, among them the last module `Reduction.SiteCheck`, which imports all others directly or through its imports (exit code 0, 7 s). `scripts/PrintAxioms.lean` printed `[propext, Classical.choice, Quot.sound]` for each of the five theorems. `build-all.sh` ended with exit code 0 after 3,793 s. Output in `logs/lake-build/`. |
| The same build, from a fresh copy of the same zip | B | `lake exe cache get`, `./build-all.sh`, run by another agent of the project | By the report of that agent: pass. Computer B is the computer of the second build of section 1 (Linux, 4 CPUs, 7.8 GB of memory); its processes may use 5.1 GiB of memory and 1 GiB of swap. The first version of the zip (the same bytes and sha256 as for computer A) was unzipped into an empty folder. `lake exe cache get`: exit code 0, 188 s; the packed files of the compiled Mathlib were already on that computer too, so their download was not tested. `./build-all.sh`: exit code 0 after 3,895 s, from 23:22 UTC on 30 Nov 2026 to 00:27 UTC on 1 Dec 2026. All 25 modules with exit code 0, no line that reports an error and no line with the word `sorry`, also by a count of its own over the 25 output files; 3,785 s for the 25 calls together, 106 to 348 s each. The plain `lake build` at the end found nothing left to compile (6 s). `scripts/PrintAxioms.lean` printed `[propext, Classical.choice, Quot.sound]` for each of the five theorems. Peak resident memory of one call: 3,761 to 4,300 MB. The compile of `Reduction.Solution` held 4,519 MB of its own, every other module at most 1,746 MB; while it ran, the swap was full at one moment. No process was killed, but that computer had no memory to spare. Three more results of the same report. A script of its own finds the code outside comments equal to the sources of the second build of section 1 in 25 of 25 files, and `diff` marks 399 lines there as well. The compiled modules of its two builds hold the same 5,010 constants with the same types and values. In the second version of the zip the 25 sources, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `build-all.sh` and the two files of `scripts/` are byte for byte the files that it built. Its limits: one run, on the computer of the second build of section 1; way 1 of the README was not run. |

The full builds on the computers A and B unpacked the first version of the zip of this tree (973,331 bytes, sha256 `aa2d4b221bae9dbe9bc853f2591e91e2be334c5b12a4e9d423bdda040fa6aa47`). The tree was changed after that, as follows.

- Changed: `NOTICE`, `README.md`, `site/README.md`, `CHECKS.md`, and the two `H4` step files of `site/`. In each of the two step files two comments were reworded (4 lines replaced by 3); with the comments removed, each file is byte for byte what it was. Lake does not build the files of `site/`.
- Added: `logs/` (the working notes that the write-up cites, 63 files, and `README.md`), `logs/lake-build/` (the output of this build, 28 files), `tools/` (the helper script `oma_local_check.py`), `writeup/` (the write-up, 6 files).
- Not changed: all files of `SRC/`, `scripts/` and `logs/original-build/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `build-all.sh`, `modules.json`, `LICENSE` and the other files of `site/`. A script compared each of the 70 files of the zip that was built with this tree; of its 32 Lean files only the two `H4` step files differ.
- The zip had a second version (2,370,149 bytes, sha256 `eb3c5118d0a9dcf950559f2a0f31b81afe8c4740be2337adbcc7a9b727fc1ccb`) with these changes and additions. This third version differs from the second in four files, and no file was added or removed. In `writeup/README.md` one sentence was corrected: it counted the two referee reports and the literature check among the unpublished files, and they are published in `writeup/`. In `README.md` the section "Build" now says that way 1 was not run from scratch and that way 2 is the way that was run, with times and peak memory and with the fact that no download of the compiled Mathlib was timed, and the item `writeup/` of the section "Other folders" follows the corrected sentence. `logs/E-64.md`, the note of the experiment that ran the builds on computer B, is its final version; the second version of the zip had its first state, a partial note published at 21:55 UTC on 30 Nov 2026. `CHECKS.md` was written anew: row A now says that `lake exe cache get` found the packed Mathlib files on the computer, row B has the result of computer B, section 2 has the count of `diff` (399 lines; it said 405, the count of a Python library whose comparison is not the shortest one), and this item is new. Neither the second nor the third version was built: the files that the build uses (`SRC/`, `scripts/`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `build-all.sh`) are byte for byte those of the first version.

Full build on computer A, per module: wall time and peak resident memory of the call `lake build <module>`, next to the original build of section 1. The output file of a call holds the output of the module that the call compiled and, shown again by Lake (`Replayed`), the stored output of the modules that this module imports; what follows counts the lines of the compiled module itself. The outputs hold the same 25 `#print axioms` lines as in the original build, each with the list `[propext, Classical.choice, Quot.sound]`. The compiler printed 326 warnings about deprecated names and other notes of linters, the same number in every module as in the original build. One more warning, `This file has no module docstring`, comes from a linter of formal-conjectures: 14 times in this build, 36 times in the original build. The code of that linter tests a flag and sets it in two steps, so it can fire once or several times for a file when Lean works on the commands of the file in parallel. Over the whole build the memory in use on the computer, not counting file cache, was at most 5,673 MB. After the build the folder `.lake` held 8,175 MB; 399 MB of it are in `.lake/build`, the compiled modules of this repository.

| Nr | Module | Wall s | Peak MB | Original: wall s | Original: peak MB |
|---|---|---|---|---|---|
| 1 | `SkeletonChain.Interface` | 220 | 4,065 | 120 | 4,501 |
| 2 | `SkeletonChain.ContactMinimal` | 128 | 4,018 | 76 | 4,489 |
| 3 | `SkeletonChain.StrictStress` | 120 | 4,046 | 82 | 4,486 |
| 4 | `SkeletonChain.SkeletonRelease` | 169 | 4,063 | 133 | 4,489 |
| 5 | `SkeletonChain.SkeletonEHyp` | 135 | 4,033 | 98 | 4,445 |
| 6 | `SkeletonChain.SkeletonSecondOrderA` | 239 | 4,029 | 235 | 4,463 |
| 7 | `SkeletonChain.SkeletonSecondOrderB` | 161 | 4,060 | 110 | 4,355 |
| 8 | `SkeletonChain.SkeletonGlue` | 119 | 4,030 | 78 | 4,414 |
| 9 | `SkeletonChain.PointwiseStress` | 111 | 4,061 | 82 | 4,492 |
| 10 | `SkeletonChain.SkeletonMain` | 114 | 4,069 | 80 | 4,491 |
| 11 | `Reduction.DensityBound` | 122 | 4,058 | 410 | 4,499 |
| 12 | `Reduction.RobustInterface` | 109 | 4,022 | 69 | 4,471 |
| 13 | `Reduction.Core01` | 149 | 4,033 | 126 | 4,494 |
| 14 | `Reduction.Core02` | 152 | 4,037 | 141 | 4,380 |
| 15 | `Reduction.Core03` | 160 | 4,053 | 309 | 4,138 |
| 16 | `Reduction.Core04` | 167 | 4,077 | 137 | 4,362 |
| 17 | `Reduction.Core05` | 185 | 4,092 | 368 | 4,318 |
| 18 | `Reduction.Solution` | 285 | 4,348 | 339 | 4,496 |
| 19 | `Reduction.RobustMain` | 113 | 4,003 | 118 | 4,438 |
| 20 | `Reduction.Main` | 129 | 4,061 | 109 | 4,432 |
| 21 | `OMAReductions.R_Erdos99_erdos_99_R3` | 125 | 4,034 | 106 | 4,317 |
| 22 | `Reduction.StepH2` | 123 | 4,021 | 92 | 4,307 |
| 23 | `Reduction.StepH3` | 118 | 4,025 | 88 | 4,368 |
| 24 | `Reduction.StepH4` | 115 | 4,041 | 103 | 4,362 |
| 25 | `Reduction.SiteCheck` | 112 | 4,049 | 96 | 4,341 |
| | Sum, largest | 3,680 | 4,348 | 3,705 | 4,501 |

Way 1 of the README, a plain `lake build` from scratch with modules compiled at the same time, has not been run.
