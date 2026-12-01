import FormalConjectures.ErdosProblems.«99»
import Mathlib
import OMAReductions.R_Erdos99_erdos_99_R3
import Reduction.Main
import Reduction.StepH2
import Reduction.StepH3
import Reduction.StepH4

/-!
# The reduction file against the chain

Experiment E-45 of the Erdős 99 workstream, 30 Nov 2026. Report:
the project log E-45.

The reduction file `OMAReductions/R_Erdos99_erdos_99_R3.lean` (for the site lefttosolve.com)
states four hypotheses with Mathlib and the problem file alone and proves
`main : H1 → H2 → H3 → H4 → type_of% @Erdos99.erdos_99`. This module shows that nothing was lost
in writing the hypotheses out.

* `H1_iff_FP19`: `H1` is the open statement (FP19) of `Reduction.Main`. The proof is
  `FP19_iff_card`, which puts `n` in the place of `|A|`; the rest is unfolding.
* `H2_holds`, `H3_holds`, `H4_holds`: the other three hypotheses hold (modules
  `Reduction.StepH2`, `Reduction.StepH3`, `Reduction.StepH4`).
* `target_of_FP19`: (FP19) implies the target, through `main` of the reduction file. This is the
  theorem `E99.Reduction.target_of_FP19` again, with the glue of the reduction file in the place
  of the glue of `Reduction.Main`.
* `H1_iff_target`: `H1` holds if and only if the target holds.
-/

namespace E99.Reduction.SiteCheck

open EuclideanGeometry

/-- `H1` of the reduction file is (FP19). -/
theorem H1_iff_FP19 : OMA.R_Erdos99_erdos_99_R3.H1 ↔ E99.Reduction.FP19 :=
  E99.Reduction.FP19_iff_card.symm

theorem H2_holds : OMA.R_Erdos99_erdos_99_R3.H2 := E99.Reduction.StepH2.holds

theorem H3_holds : OMA.R_Erdos99_erdos_99_R3.H3 := E99.Reduction.StepH3.holds

theorem H4_holds : OMA.R_Erdos99_erdos_99_R3.H4 := E99.Reduction.StepH4.holds

/-- (FP19) implies the target, through `main` of the reduction file. -/
theorem target_of_FP19 : E99.Reduction.FP19 → type_of% @Erdos99.erdos_99 := fun h =>
  OMA.R_Erdos99_erdos_99_R3.main (H1_iff_FP19.2 h) H2_holds H3_holds H4_holds

/-- `H1` of the reduction file holds if and only if the target holds. -/
theorem H1_iff_target : OMA.R_Erdos99_erdos_99_R3.H1 ↔ type_of% @Erdos99.erdos_99 :=
  H1_iff_FP19.trans E99.Reduction.FP19_iff_target

end E99.Reduction.SiteCheck

#print axioms OMA.R_Erdos99_erdos_99_R3.main
#print axioms E99.Reduction.SiteCheck.H1_iff_FP19
#print axioms E99.Reduction.SiteCheck.H2_holds
#print axioms E99.Reduction.SiteCheck.H3_holds
#print axioms E99.Reduction.SiteCheck.H4_holds
#print axioms E99.Reduction.SiteCheck.target_of_FP19
#print axioms E99.Reduction.SiteCheck.H1_iff_target
