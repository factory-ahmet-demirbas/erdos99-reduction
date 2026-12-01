import FormalConjectures.ErdosProblems.«99»
import Mathlib
import Reduction.Solution

/-!
# E-29: Theorem E with a deficit in the density hypothesis, without H7 and without half of H4

This file belongs to the chain `RobustE/`, which is the chain of E-26 (`TheoremE/`, N. Stewart's
development cut down to the dependency closure of the final theorem) with two changes of hypothesis.

1. The field `density` of `Erdos99.EHypR` reads `c * D ^ 2 ≤ n + deficitK * D` with `deficitK = 19`
   instead of `c * D ^ 2 ≤ n`.  Twelve proofs were adapted.
2. The fields `pinnedCount` (H7) and `boundary` (second half of H4) are removed.  Two proofs were
   replaced (`rhombi_card_ge`, `boundary_hullVertex_eventually`), two lemmas of N. Stewart's
   `Core01.lean` were put back (`affineSpan_eq_top_of_not_collinear`, `exists_support_vector`), and
   three declarations were deleted (`exists_diam_partner_of_frontier`, `pinned_count_of`,
   `pinned_count`).

All other text is unchanged.  See the project log E-29.

* `Erdos99.theoremER : Erdos99.TheoremER`: the statement for the structure `EHypR` (seven fields).
* `Erdos99.theoremE_deficit`: the same with all hypotheses written out and any deficit `K ≤ 19`.
* `Erdos99.theoremE_seven`: the case `K = 0`, that is Theorem E of E-26 with the exact density
  `c * D ^ 2 ≤ n`, without H7 and without the second half of H4.
* `Erdos99.theoremE_deficit_nine`: the form with the nine hypotheses of E-26 (H7 and the second
  half of H4 are assumed and not used).
* `Erdos99.theoremE_skeleton_surplus`: the form for a subset with the single counting hypothesis
  `|A \ S| + c * diam A ^ 2 ≤ |A| + 19 * diam S`.
* `Erdos99.theoremE_skeleton`: the form for a subset `S ⊆ A`: `A` has the full density
  `c * diam A ^ 2 ≤ |A|`, at most `19 * diam S` points of `A` are outside `S`, and `S` has H1, H2,
  the first half of H4, H5, H6 and H8.
-/

namespace Erdos99

theorem theoremER : TheoremER := by
  show ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHypR X
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 erdos99_finite_multiplicity
  refine ⟨N, fun X hcard hE => ?_⟩
  have hex : ∃ Y : Finset Plane, Y.card = X.card ∧ EHypR Y := ⟨X, rfl, hE⟩
  exact (Classical.choose_spec hex).2.noUnitTriangle
    (hN X.card hcard (numOptimalClasses_lt_top _) _ (isOptimal_choose hex))

end Erdos99

section RobustStatement

open scoped BigOperators Real
open Filter

noncomputable section

open Classical

namespace Erdos99

/-- E-29.  There is `N` such that no finite set `X` of the plane with at least `N` points has
H1, H2, the first half of H4, H5, H6, H8 of the project log E-03 and `c * D ^ 2 ≤ n + K * D`, for any
fixed `K ≤ 19` (`c = π / (2 * √3)`, `n = X.card`, `D = diam X`).  The same `N` serves all `K ≤ 19`.
H7 and the second half of H4 are not assumed. -/
theorem theoremE_deficit :
    ∃ N : ℕ, ∀ K : ℝ, K ≤ 19 → ∀ X : Finset Plane, N ≤ X.card →
      IsSeparated X →
      ¬ HasUnitTriangle X →
      π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) + K * diam X →
      ¬ Collinear ℝ (X : Set Plane) →
      (∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
        ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
      (contactGraph X).Connected →
      2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2 →
      False := by
  obtain ⟨N, hN⟩ := theoremER
  refine ⟨N, fun K hK X hcard h1 h2 h3 h4a h5 h6 h8 => ?_⟩
  have hD : 0 ≤ diam X := Metric.diam_nonneg
  have hd : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) + deficitK * diam X := by
    have hKD : K * diam X ≤ 19 * diam X := mul_le_mul_of_nonneg_right hK hD
    unfold deficitK
    linarith
  exact hN X hcard ⟨h1, h2, hd, h4a, h5, h6, h8⟩

/-- E-29: Theorem E with the exact density `c * D ^ 2 ≤ n` (the hypothesis H3 of E-26), without H7
and without the second half of H4.  This is the case `K = 0` of `theoremE_deficit`. -/
theorem theoremE_seven :
    ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card →
      IsSeparated X →
      ¬ HasUnitTriangle X →
      π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) →
      ¬ Collinear ℝ (X : Set Plane) →
      (∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
        ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
      (contactGraph X).Connected →
      2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2 →
      False := by
  obtain ⟨N, hN⟩ := theoremE_deficit
  refine ⟨N, fun X hcard h1 h2 h3 h4a h5 h6 h8 => ?_⟩
  have hd : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) + 0 * diam X := by
    rw [zero_mul, add_zero]; exact h3
  exact hN 0 (by norm_num) X hcard h1 h2 hd h4a h5 h6 h8

/-- E-29, the form with the nine hypotheses of E-26 (`Interface.lean`), with the
density weakened by `K * D`, `K ≤ 19`.  The second half of H4 and H7 are assumed and not used. -/
theorem theoremE_deficit_nine :
    ∃ N : ℕ, ∀ K : ℝ, K ≤ 19 → ∀ X : Finset Plane, N ≤ X.card →
      IsSeparated X →
      ¬ HasUnitTriangle X →
      π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) + K * diam X →
      ¬ Collinear ℝ (X : Set Plane) →
      (∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → ∃ y ∈ X, dist x y = diam X) →
      (∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
        ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
      (contactGraph X).Connected →
      ((hullVertices X).card < X.card →
        2 * (X.card - (hullVertices X).card) + 1 +
          ((unitEdges X).filter (fun e => ∀ x ∈ e, x ∈ hullVertices X)).card ≤
            (unitEdges X).card) →
      2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2 →
      False := by
  obtain ⟨N, hN⟩ := theoremE_deficit
  exact ⟨N, fun K hK X hcard h1 h2 h3 h4a _ h5 h6 _ h8 => hN K hK X hcard h1 h2 h3 h4a h5 h6 h8⟩

/-- E-29, the form for a subset (for example the points of `A` that have a unit contact).
There is `N` such that the following is impossible: `S ⊆ A` are finite sets of the plane,
`c * diam A ^ 2 ≤ |A|`, at most `19 * diam S` points of `A` are outside `S`, `S` has at least `N`
points, and `S` has H1, H2, the first half of H4, H5, H6 and H8.  Nothing is assumed about `A`
except its density; in particular `diam S = diam A` is not assumed. -/
theorem theoremE_skeleton :
    ∃ N : ℕ, ∀ A S : Finset Plane, S ⊆ A → N ≤ S.card →
      π / (2 * Real.sqrt 3) * diam A ^ 2 ≤ (A.card : ℝ) →
      ((A \ S).card : ℝ) ≤ 19 * diam S →
      IsSeparated S →
      ¬ HasUnitTriangle S →
      ¬ Collinear ℝ (S : Set Plane) →
      (∀ x ∈ S, x ∉ hullVertices S → ∀ ν : Plane, ν ≠ 0 →
        ∃ y ∈ S, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
      (contactGraph S).Connected →
      2 * S.card ≤ (unitEdges S).card + (diamPairs S).card + 2 →
      False := by
  obtain ⟨N, hN⟩ := theoremE_deficit
  refine ⟨N, fun A S hSA hcard hA hF h1 h2 h4a h5 h6 h8 => ?_⟩
  have hdiam : diam S ≤ diam A := by
    show Metric.diam (S : Set Plane) ≤ Metric.diam (A : Set Plane)
    exact Metric.diam_mono (Finset.coe_subset.2 hSA) A.finite_toSet.isBounded
  have hD0 : 0 ≤ diam S := Metric.diam_nonneg
  have hsq : diam S ^ 2 ≤ diam A ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hdiam) hD0, sq_nonneg (diam A - diam S)]
  have hc : (0 : ℝ) ≤ π / (2 * Real.sqrt 3) := by positivity
  have hcard' : ((A \ S).card : ℝ) + (S.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hSA
  have hd : π / (2 * Real.sqrt 3) * diam S ^ 2 ≤ (S.card : ℝ) + 19 * diam S := by
    have h := mul_le_mul_of_nonneg_left hsq hc
    linarith
  exact hN 19 le_rfl S hcard h1 h2 hd h4a h5 h6 h8

/-- E-29, the form for a subset with a single counting hypothesis:
`|A \ S| + c * diam A ^ 2 ≤ |A| + 19 * diam S`.  It contains `theoremE_skeleton` and also uses the
surplus `|A| - c * diam A ^ 2` of `A`: the number of points of `A` outside `S` may be as large as
that surplus plus `19 * diam S`. -/
theorem theoremE_skeleton_surplus :
    ∃ N : ℕ, ∀ A S : Finset Plane, S ⊆ A → N ≤ S.card →
      ((A \ S).card : ℝ) + π / (2 * Real.sqrt 3) * diam A ^ 2 ≤ (A.card : ℝ) + 19 * diam S →
      IsSeparated S →
      ¬ HasUnitTriangle S →
      ¬ Collinear ℝ (S : Set Plane) →
      (∀ x ∈ S, x ∉ hullVertices S → ∀ ν : Plane, ν ≠ 0 →
        ∃ y ∈ S, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
      (contactGraph S).Connected →
      2 * S.card ≤ (unitEdges S).card + (diamPairs S).card + 2 →
      False := by
  obtain ⟨N, hN⟩ := theoremE_deficit
  refine ⟨N, fun A S hSA hcard hF h1 h2 h4a h5 h6 h8 => ?_⟩
  have hdiam : diam S ≤ diam A := by
    show Metric.diam (S : Set Plane) ≤ Metric.diam (A : Set Plane)
    exact Metric.diam_mono (Finset.coe_subset.2 hSA) A.finite_toSet.isBounded
  have hD0 : 0 ≤ diam S := Metric.diam_nonneg
  have hsq : diam S ^ 2 ≤ diam A ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hdiam) hD0, sq_nonneg (diam A - diam S)]
  have hc : (0 : ℝ) ≤ π / (2 * Real.sqrt 3) := by positivity
  have hcard' : ((A \ S).card : ℝ) + (S.card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hSA
  have hd : π / (2 * Real.sqrt 3) * diam S ^ 2 ≤ (S.card : ℝ) + 19 * diam S := by
    have h := mul_le_mul_of_nonneg_left hsq hc
    linarith
  exact hN 19 le_rfl S hcard h1 h2 hd h4a h5 h6 h8

end Erdos99

end

end RobustStatement

#print axioms Erdos99.theoremER
#print axioms Erdos99.theoremE_deficit
#print axioms Erdos99.theoremE_seven
#print axioms Erdos99.theoremE_deficit_nine
#print axioms Erdos99.theoremE_skeleton
#print axioms Erdos99.theoremE_skeleton_surplus
