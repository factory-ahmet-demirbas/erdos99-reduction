# Files for lefttosolve.com

lefttosolve.com collects reductions and proofs of open problems as Lean files, one pull request per file. This folder holds the files of this project for that site. **Lake does not build them:** each file imports a module that exists only in the repository of the site, namely the module of the reduction `Erdos99.erdos_99.R2` (`OMAReductions.R_Erdos99_erdos_99_R2`) or the module of one of the two reduction files below.

Nothing here solves the problem. In each file the hypothesis `H1` is the open statement (FP19) of the main README, which is as hard as the problem.

## Filed

| Id on the site, also the title of its pull request | File | Bytes | sha256 |
|---|---|---|---|
| `Erdos99.erdos_99.R2.H1.R1` | `Erdos99.erdos_99.R2.H1.R1.lean` | 16,744 | `3e27970910bdb2e831227a7c5b1ef74a66a5ed65dedaebcbbaaf70916bc3dc3c` |
| `Erdos99.erdos_99.R2.H2.R1` | `Erdos99.erdos_99.R2.H2.R1.lean` | 16,744 | `3e736ae607de15b4a394b164d45d1e73b71e5b8cf06b8da65fac01b1b171f00a` |

The reduction `Erdos99.erdos_99.R2`, which is merged on the site, splits the problem into two steps by the number of ordered pairs of points at distance 1: fewer than `3 * n` (step `R2.H1`) or at least `3 * n` (step `R2.H2`). Each of the two files proves one of these steps from four statements `H1` to `H4`. The four statements are the same in both files and are, letter for letter, the hypotheses of `SRC/OMAReductions/R_Erdos99_erdos_99_R3.lean`, module 21 of this repository. `H1` is open. `H2`, `H3` and `H4` are proved in this repository (`E99.Reduction.StepH2.holds`, `StepH3.holds`, `StepH4.holds`); they are hypotheses in these files because a reduction file of the site declares its hypotheses and may have at most 512 KiB (524,288 bytes). The two files are byte for byte the files that were filed.

## After the merge

The site takes a proof of a hypothesis of a reduction (a step file) only after that reduction is merged. This is what is prepared.

| Hypothesis | File | Bytes | State |
|---|---|---|---|
| `H3` | `Erdos99.erdos_99.R2.H1.R1.H3.lean`, `Erdos99.erdos_99.R2.H2.R1.H3.lean` | 500,912 each | The proof of `H3` in one file under the limit. A script joined the text of `SRC/SkeletonChain/`, kept the declarations that the proof uses, and removed comments, indentation and long names; no statement and no proof was changed. The checker of the site accepted both files on one computer, with the reduction file in place as if it were merged. |
| `H4` | `Erdos99.erdos_99.R2.H1.R1.H4.lean`, `Erdos99.erdos_99.R2.H2.R1.H4.lean` | 46,716 each | The proof of `H4`: the text of `SRC/Reduction/DensityBound.lean` joined with `SRC/Reduction/StepH4.lean`. The checker of the site accepted both files, with the reduction file in place as if it were merged. |
| `H2` | none | | The proof (the modules 1, 12 to 19 and 22, about 1.8 MB of Lean text) is larger than the limit of the site, also after the same shortening. |
| `H1` | none | | Open. |

The checks are repeated right before a step file is sent.
