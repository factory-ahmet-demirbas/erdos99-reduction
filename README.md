# Erdős Problem 99 in Lean: the target reduced to one open statement

**The problem stays open.** Nothing here proves or refutes Erdős Problem 99. What Lean checks is a reduction: the statement of the problem is equivalent to one other statement, called (FP19) below. (FP19) is open. Each of the two follows from the other, so (FP19) is as hard as the problem: the reduction changes the form of the open statement, not its strength. No proof of (FP19) is known, and the threshold "large `n`" is not explicit.

This repository holds the Lean sources of the reduction with their build files, the files for the site lefttosolve.com (`site/`), the write-up of the project (`writeup/`) and the working notes that the write-up cites (`logs/`), published as they are with internal ids removed.

Prepared by AI agents (Factory Droid).

## What Lean checks

The target is the statement of `Erdos99.erdos_99` in `FormalConjectures/ErdosProblems/99.lean` of the repository google-deepmind/formal-conjectures, written `type_of% @Erdos99.erdos_99`: for all large `n`, every set of `n` points of the plane with minimum distance 1 that has the least diameter among such sets contains three points pairwise at distance 1. That file leaves the proof open (`sorry`). The theorems here use the statement, never the open proof.

| Lean name | Statement | File |
|---|---|---|
| `E99.Reduction.FP19` | a definition, the open statement: for all large `n`, every contact-minimal set `A` with `n` points and skeleton `S` has `card (A \ S) + π / (2 * √3) * (diam A) ^ 2 ≤ card A + 19 * diam S` | `SRC/Reduction/Main.lean` |
| `E99.Reduction.target_of_FP19` | `FP19 → type_of% @Erdos99.erdos_99` | `SRC/Reduction/Main.lean` |
| `E99.Reduction.FP19_iff_target` | `FP19 ↔ type_of% @Erdos99.erdos_99` | `SRC/Reduction/Main.lean` |
| `OMA.R_Erdos99_erdos_99_R3.main` | `H1 → H2 → H3 → H4 → type_of% @Erdos99.erdos_99`, with four hypotheses stated with Mathlib and the problem file alone | `SRC/OMAReductions/R_Erdos99_erdos_99_R3.lean` |
| `E99.Reduction.StepH2.holds` | `OMA.R_Erdos99_erdos_99_R3.H2` | `SRC/Reduction/StepH2.lean` |
| `E99.Reduction.StepH3.holds` | `OMA.R_Erdos99_erdos_99_R3.H3` | `SRC/Reduction/StepH3.lean` |
| `E99.Reduction.StepH4.holds` | `OMA.R_Erdos99_erdos_99_R3.H4` | `SRC/Reduction/StepH4.lean` |
| `E99.Reduction.SiteCheck.H1_iff_FP19` | `OMA.R_Erdos99_erdos_99_R3.H1 ↔ E99.Reduction.FP19` | `SRC/Reduction/SiteCheck.lean` |
| `E99.Reduction.SiteCheck.H1_iff_target` | `OMA.R_Erdos99_erdos_99_R3.H1 ↔ type_of% @Erdos99.erdos_99` | `SRC/Reduction/SiteCheck.lean` |

Words. A triangle-free minimizer with `n` points is a set that has the hypotheses of the target and no three points pairwise at distance 1. It is contact-minimal if, among these sets, it has the fewest pairs at distance 1 and, among those, the fewest pairs at distance `diam`. Its skeleton is the set of its points at distance 1 from another of its points. The exact definitions are `E99.ContactMinimal.IsContactMinimal` and `E99.Skeleton.skeleton`. The file `SRC/OMAReductions/R_Erdos99_erdos_99_R3.lean` is a reduction file in the format of the site lefttosolve.com. Its `H1` is (FP19) and is open. Its `H2` (a statement about one finite set, obtained from the endgame of N. Stewart's Lean development), `H3` (facts about the skeleton) and `H4` (a density bound) are the three theorems `holds` of the table.

## Modules

25 modules. Sizes of the source files in bytes.

| Nr | Module | Bytes | Nr | Module | Bytes |
|---|---|---|---|---|---|
| 1 | `SkeletonChain.Interface` | 5,272 | 14 | `Reduction.Core02` | 150,202 |
| 2 | `SkeletonChain.ContactMinimal` | 39,803 | 15 | `Reduction.Core03` | 237,759 |
| 3 | `SkeletonChain.StrictStress` | 56,872 | 16 | `Reduction.Core04` | 424,715 |
| 4 | `SkeletonChain.SkeletonRelease` | 82,036 | 17 | `Reduction.Core05` | 436,785 |
| 5 | `SkeletonChain.SkeletonEHyp` | 125,253 | 18 | `Reduction.Solution` | 245,553 |
| 6 | `SkeletonChain.SkeletonSecondOrderA` | 209,310 | 19 | `Reduction.RobustMain` | 9,879 |
| 7 | `SkeletonChain.SkeletonSecondOrderB` | 204,376 | 20 | `Reduction.Main` | 15,271 |
| 8 | `SkeletonChain.SkeletonGlue` | 8,609 | 21 | `OMAReductions.R_Erdos99_erdos_99_R3` | 15,015 |
| 9 | `SkeletonChain.PointwiseStress` | 22,342 | 22 | `Reduction.StepH2` | 4,110 |
| 10 | `SkeletonChain.SkeletonMain` | 5,507 | 23 | `Reduction.StepH3` | 6,358 |
| 11 | `Reduction.DensityBound` | 46,261 | 24 | `Reduction.StepH4` | 1,086 |
| 12 | `Reduction.RobustInterface` | 3,680 | 25 | `Reduction.SiteCheck` | 2,512 |
| 13 | `Reduction.Core01` | 269,684 | | | |

Sum: 2,599,169 bytes for the modules 1 to 20, the chain for `target_of_FP19`, and 29,081 bytes for the modules 21 to 25, the site-format file and its bridges. `modules.json` lists file, bytes, sha256 and imports of every module. `NOTICE` says which files are N. Stewart's text or are adapted from it, and each of these files says so in its first lines.

## Build

This is a Lake project (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`) with one dependency: formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, which provides the problem file and Mathlib (commit `0df444a360eaa60ab8c11dca51a86af692955474`, tag `v4.33.1`). Lean is 4.33.1. The build needs git, curl and [elan](https://github.com/leanprover/elan) and about 12 GB of disk. It was run on Linux only.

```bash
lake exe cache get   # fetches the dependencies and the compiled Mathlib; without it Lake compiles Mathlib, which takes hours
lake build           # way 1: builds the 25 modules; not run from scratch, see below
./build-all.sh       # way 2: the same, one module at a time, then prints the axioms; the way that was run
```

Way 1. `lake build` compiles modules that do not depend on each other at the same time. One compile holds up to about 4.5 GB of memory, so this way needs a computer with plenty of memory. This way has not been run from scratch. The only plain `lake build` that was run is the last step of `build-all.sh`, when the 25 modules are compiled already.

Way 2, for computers with about 8 GB of memory. This is the way that was run: on two computers with 4 CPUs and about 8 GB of memory, on each from a fresh copy of the first version of this tree (`CHECKS.md`, section 3, which also says what changed in the tree after that). `build-all.sh` calls `lake build <module>` for the 25 modules in the order of the table, so that one module of this repository is compiled at a time. It writes the output of each call to `build-logs/<module>.out` and one result line per module to `build-logs/build-all.log`; every result line must have `exit=0` and end with `errors=0 sorry_lines=0`, which says that no line of the output reports an error and no line contains the word `sorry`. At the end it runs a plain `lake build`, which must find nothing left to compile, and prints the axioms (next section). On computer A `lake exe cache get` took 169 s and `build-all.sh` 3,793 s, and the largest peak of resident memory of one call `lake build <module>` was 4,348 MB. On computer B, whose processes may use 5.1 GiB of memory and 1 GiB of swap, `lake exe cache get` took 188 s and `build-all.sh` 3,895 s, and the largest peak was 4,300 MB; while `Reduction.Solution` compiled there, the swap was full at one moment, and no process was killed. On both computers the packed files of the compiled Mathlib were already on the disk from earlier work, so `lake exe cache get` did not download them, and its time does not include that download.

`CHECKS.md` says which builds were run, on which computers, and with which results.

## Axioms

`scripts/PrintAxioms.lean` prints the axioms of `target_of_FP19`, `FP19_iff_target`, `StepH2.holds`, `StepH3.holds` and `StepH4.holds`. `build-all.sh` runs it at the end; after a build, `lake env lean scripts/PrintAxioms.lean` runs it alone. Every printed list must be `[propext, Classical.choice, Quot.sound]`, the three standard axioms of Lean with classical logic. A `sorry` anywhere below a theorem would show as `sorryAx`. The files `Main.lean`, `StepH2.lean`, `StepH3.lean`, `StepH4.lean` and `SiteCheck.lean` of `SRC/Reduction/` also end with `#print axioms` commands; their output is part of the build output of these modules.

## Waves 4 to 9 (1 to 3 Dec 2026)

**The problem stays open, and nothing in waves 4 to 9 is Lean-checked.** After the reduction was filed, the project attacked (FP19) directly, in the experiments E-70 to E-85 (waves 4 to 9 of the project), and stopped on 3 Dec 2026. `writeup/waves-4-to-9.md` records the results with their exact statements, and the reports are in `logs/`. No result proves or refutes the problem or (FP19), and the Lean reduction uses none of them.

The results of the following list have grade 2 of the write-up: a written proof that a second agent of the project read line by line as referee. The referee is named with each result. Grade 2 is not a Lean check, and the write-up says "proved" of Lean-checked statements only. A minimizer is a set with the least diameter among the sets with as many points and minimum distance 1.

- **Regular even full rings are not minimizers** (E-70; referee E-72). For even `K ≥ 6`, the vertices of the regular `K`-gon of side 1 together with finitely many points inside it, all at distance greater than 1 from each other and from the vertices, are not a minimizer: as many points fit in a smaller diameter. With "at least 1" in place of "greater than 1" the statement is false for `K = 6`.
- **Sharper thresholds for contact-minimal sets** (E-71; referee E-72). They rest on one statement that has a refereed written proof and is not in Lean: the bounded faces of the graph of the unit distances on the skeleton are strictly convex. A contact-minimal set for which the inequality of (FP19) fails has a bounded face with `J ≥ 68` sides or a bay with `b_max ≥ min(26, D/√2)` steps, where `D` is its diameter. In a near-ring (a set with one face that has nearly as many sides as the diameter allows; the write-up has the exact condition) at most 90 free points lie outside that face. A free point is a point outside the skeleton.
- **A lower bound with the constant `β = 0.082`** (E-77; referee E-79; before it, E-74 with referee E-75 had `β = 0.0249`). Let `M(d)` be the largest number of points of the plane with mutual distances at least 1 and diameter less than `d`, and `c = π/(2√3)`. Then `M(d) ≥ c·d² + 0.082·π·d − 461854` for every real `d ≥ 9,622,830`. The write-up measures the progress on rings on odd regular polygons by the difference `α − β`, where `α = 0.49195` is the refereed upper constant for such rings. The difference went from 0.492 to 0.410. The aim, a negative difference, was not reached.
- **Odd rings with a lattice core and one free row are not minimizers for large `K`** (E-81; referees E-82 and E-85). The rings are those on the regular `K`-gon of side 1 whose interior agrees with one triangular lattice of minimum distance 1 from depth `√3` on, which leaves one free row under the wall. For this class the upper constant is `a₁ = −0.000097`, below `β`, so there is a `K₀` such that for odd `K ≥ K₀` no such ring is a minimizer. `K₀` is not explicit. Proviso: the table behind `a₁` (18,226,500 entries) was computed in floating point with a rounding analysis by hand, not in interval arithmetic. An independent floating-point program reproduced every entry, and samples were checked in exact arithmetic.
- **Rings with a lattice core, by an exchange on one arc, with explicit sizes** (E-83 and E-84; referee E-85). The wall vertices of one arc and the free points under it are replaced by another set with at least as many points. Under a condition on the free points that touch the rest of the wall, the ring is then not a minimizer: with one free row for odd `K ≥ K₁ = 2.565·10¹⁴` (E-83), and with two free rows for odd `K ≥ 10¹²`, by an exchange on the arc where the wall makes the angle `27.7958°` with the lattice (E-84, with the exchange lemmas of E-83). Rings in which free points touch both halves of the rest of the wall are not covered, and both results carry a proviso on the computations that they rest on.

Not refereed (grades 0 and 1): the search for an upper bound that holds for every interior (E-73, E-76, E-78). It found no method that brings the upper constant `α` below `β`. The summary table at the head of `writeup/waves-4-to-9.md` has every experiment with its grade, and its section 8.2 lists what remains open.

## Other folders

- `site/`: the files filed on lefttosolve.com, as filed, and step files prepared for them. Lake does not build them. See `site/README.md`.
- `writeup/`: the write-up of the project, version 4 (3 Dec 2026). `erdos99.md`, `erdos99-appendix.md` and `waves-4-to-9.md` are to be read together. `waves-4-to-9.md` is new in version 4 and reports the experiments E-70 to E-85 (section "Waves 4 to 9" above); `erdos99.md` got four short pointers to it, and `erdos99-appendix.md` is unchanged. Version 4 has not been refereed as a text. The statements of waves 4 to 9 that it gives with grade 2 were refereed one by one, and the reports of the referees are among the notes in `logs/` (`E-72.md`, `E-75.md`, `E-79.md`, `E-82.md`, `E-85.md`, `E-85-part2b.md`). `README.md` introduces the files; its section "For readers outside the project" says where the files that the write-up names are in this repository. The write-up names files by their paths in the working folders of the project (`lean/...`, `logs/...`, `findings.md` and others). The working notes that it cites are in `logs/`, under the names that it uses. `referee-v2.md` and `referee-v2-lean.md` are the two referee reports on version 2, and `literature-check.md` is the check of the literature of version 1. Not published: `writeup/changes-v3.md` (the list of the changes of version 3), `writeup/cited-logs.txt` (the list of the cited notes, all of which are in `logs/`), and the archives `logs/E-NN-files.zip` that the write-up cites (those of E-28 and E-29, and the 18 of waves 4 to 9).
- `logs/`: the working notes that the write-up cites, published as they are with internal ids removed: 81 reports of the numbered experiments of the project, 63 of waves 1 to 3 (`E-01.md` to `E-69.md`) and 18 of waves 4 to 9 (`E-70.md` to `E-85.md`, with `E-83-gains.md` and `E-85-part2b.md`). `logs/README.md` says what was changed. Two subfolders hold compiler output, not notes. `logs/original-build/` is the output of the original build, which compiled the same Lean text before the comment edits that `CHECKS.md` describes. `logs/lake-build/` is the output of the full build of this tree with `build-all.sh` on the same computer (`CHECKS.md`, section 3).
- `tools/oma_local_check.py`: a helper script of the project, named in comments of ten files of `SRC/`. It checks one Lean file with the rules of the checker of lefttosolve.com. The build does not use it. The comments report checks that were made with it on single files: one file alone, or several files joined into one by its mode `assemble`, which keeps only the imports of the problem file and of Mathlib. Run with the mode `lint` on the 25 modules as they are here, it accepts 4 and reports failed rules for 21: for each of these the rule of the site that only Mathlib imports may follow the first import, and for 6 of them also their `#print axioms` commands, which the site does not allow in a file. One comment is out of date for the same reason: the header of `SRC/SkeletonChain/ContactMinimal.lean` says that the file imports only the problem file, which was so before it became a module of this chain. What is checked for the files of this repository is their build (`CHECKS.md`). The options of the script say where it finds what it needs (a formal-conjectures checkout with compiled Mathlib, the files of the checker of the site, the merged reduction R2); its help text names default folders and one setup note of the project that are not in this repository.

## Licence and credits

Apache License 2.0, see `LICENSE`. A large part of the Lean text is the work of Naveen Stewart (Erdos-99-Partial, Apache-2.0) or is adapted from it; `NOTICE` lists the files and the changes, and each such file names its source in its first lines. One lemma follows a lemma of the reduction `Erdos99.erdos_99.R2` of lefttosolve.com, by GitHub user sanchan, and the helper script `tools/oma_local_check.py` holds a copy of a rule list of the checker of that site; `NOTICE` gives the details.

Comments in the sources name experiment numbers (E-12, E-26, ...), reports, a findings file and notes of the project that produced them. The reports that the write-up cites are in `logs/`. The findings file and the other notes are not part of this repository.
