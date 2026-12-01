import FormalConjectures.ErdosProblems.«99»
import Mathlib
import OMAReductions.R_Erdos99_erdos_99_R3
import Reduction.DensityBound

/-!
# Hypothesis `H4` of the reduction file holds

Experiment E-45 of the Erdős 99 workstream, 30 Nov 2026. Report:
the project log E-45.

`H4` of the reduction file `OMAReductions/R_Erdos99_erdos_99_R3.lean` is the density bound
`E99.DensityBound.sqrt_sub_two_le_diam_of_hasMinDist1` (module `Reduction.DensityBound`,
experiment E-18) with `n = |A|`.

A step file `proofs/Erdos99.erdos_99.R3.H4.lean` of the site consists of the text of
`DensityBound.lean`, the text of this module from `namespace` to `end`, and the line
`theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3.H4 := E99.Reduction.StepH4.holds`.
-/

namespace E99.Reduction.StepH4

open EuclideanGeometry

/-- **`H4` of the reduction file holds.** -/
theorem holds : OMA.R_Erdos99_erdos_99_R3.H4 := by
  unfold OMA.R_Erdos99_erdos_99_R3.H4
  exact fun A hA => E99.DensityBound.sqrt_sub_two_le_diam_of_hasMinDist1 rfl hA

end E99.Reduction.StepH4

#print axioms E99.Reduction.StepH4.holds
