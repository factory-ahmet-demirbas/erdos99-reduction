import Reduction.Main
import Reduction.StepH2
import Reduction.StepH3
import Reduction.StepH4

/-!
Prints the axioms of the main theorems. Run it after the build:
`lake env lean scripts/PrintAxioms.lean`. Every list must be
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms E99.Reduction.target_of_FP19
#print axioms E99.Reduction.FP19_iff_target
#print axioms E99.Reduction.StepH2.holds
#print axioms E99.Reduction.StepH3.holds
#print axioms E99.Reduction.StepH4.holds
