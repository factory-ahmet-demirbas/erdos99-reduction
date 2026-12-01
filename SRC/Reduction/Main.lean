import FormalConjectures.ErdosProblems.«99»
import Mathlib
import SkeletonChain.SkeletonMain
import Reduction.RobustMain
import Reduction.DensityBound

/-!
# Erdős Problem 99: the reduction theorem. (FP19) implies the target

Experiment E-45 of the Erdős 99 workstream, 30 Nov 2026. Report:
the project log E-45. Description of the chain of modules: README.md.

The problem is open. This file proves no part of the open statement (FP19). It proves that
(FP19) implies the target `Erdos99.erdos_99`, and that the two statements are equivalent.

Notation. `A` is a finite set of the plane with `n` points, `D = diam A`, `S = skeleton A` (the
points of `A` at distance 1 from another point of `A`), `c = π / (2 * √3)`. A contact-minimal set
with `n` points is a set `A` with `E99.ContactMinimal.IsContactMinimal n A`.

Definitions (namespace `E99.Reduction`).
* `FP19 : Prop`. For all large `n`, every contact-minimal set `A` with `n` points has
  `|A \ S| + c * D ^ 2 ≤ |A| + 19 * diam S`. The text is the line of the write-up,
  section 1.2, letter for letter. The inequality is the third hypothesis of
  `Erdos99.theoremE_skeleton_surplus` with `skeleton A` in the place of `S`.
* `FP19From N`. The same for every `n ≥ N`.
* `FP : Prop`. For all large `n`, every contact-minimal set has `c * (diam S) ^ 2 ≤ |S|`. The text
  is the line for (FP) of the write-up, section 1.2, letter for letter.
* `RobustEFrom N`. The statement of `Erdos99.theoremE_skeleton_surplus` for the number `N`.

Theorems.
* `target_of_FP19 : FP19 → type_of% @Erdos99.erdos_99`. The reduction theorem
  (the write-up, Theorem 4.4).
* `FP19_iff_target`. (FP19) holds if and only if the target holds. The direction from the target
  has no content: if the target holds, no contact-minimal set with many points exists.
* `lt_of_isContactMinimal_of_robustEFrom`, `exists_forall_lt_of_isContactMinimal`. There is `N`
  such that every contact-minimal set with at least `N` points violates the inequality of
  (FP19). If `RobustEFrom NG` holds, `N = (NG + 44) ^ 2` is such a number.
* `not_isContactMinimal_of_FP19From`, `exists_threshold`. The threshold of Theorem 4.4: if
  `RobustEFrom NG` and `FP19From N19` hold, no contact-minimal set has
  `n ≥ max N19 ((NG + 44) ^ 2)` points.
* `FP19_of_FP`, `target_of_FP`, `FP_iff_target`. (FP) implies (FP19), and so the target
  (the write-up, Theorem 4.1).
* `FP19_iff_card`, `FP19_iff_skeleton_density`. (FP19) with `n` in the place of `|A|`, and in the
  form `c * D ^ 2 ≤ |S| + 19 * D`.

What is used.
* A: `E99.ContactMinimal.no_isContactMinimal_iff` (module `SkeletonChain.ContactMinimal`).
* B: `E99.DensityBound.sqrt_sub_two_le_diam_of_hasMinDist1` (module `Reduction.DensityBound`).
* H: `E99.Skeleton.skeleton_subset`, `skeleton_isSeparated`, `skeleton_noUnitTriangle`,
  `skeleton_not_collinear`, `skeleton_fan`, `skeleton_connected`, `ehyp_diam_skeleton` (module
  `SkeletonChain.SkeletonEHyp`) and `E99.SkeletonMain.skeleton_rowCount` (module
  `SkeletonChain.SkeletonMain`).
* G: `Erdos99.theoremE_skeleton_surplus` (module `Reduction.RobustMain`, experiment E-29).

How it was checked. This file does not compile alone. It needs the ten modules `SkeletonChain.*`
(the files of SRC/SkeletonChain/, unchanged) and the nine modules `Reduction.DensityBound`,
`Reduction.RobustInterface`, `Reduction.Core01` to `Reduction.Core05`, `Reduction.Solution` and
`Reduction.RobustMain`. The modules were compiled one after the other with direct calls of
`lean` 4.33.1 on one computer, and the lines at the end of this file printed the axioms of its
theorems. It was not compiled as one file and not by the checker of the site: the sources of the
chain have about 2.6 MB, and the site accepts one file of at most 512 KiB.
-/

namespace E99.Reduction

open Set Metric EuclideanGeometry Filter
open E99.ContactMinimal E99.Skeleton

/- ### The statements -/

/-- **(FP19).** For all large `n`, every contact-minimal set `A` with `n` points satisfies
`|A \ S| + c * D ^ 2 ≤ |A| + 19 * diam S`, where `S` is the skeleton of `A`, `D = diam A` and
`c = π / (2 * √3)`. This is the open statement of the workstream. -/
def FP19 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², E99.ContactMinimal.IsContactMinimal n A →
    ((A \ E99.Skeleton.skeleton A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2
      ≤ (A.card : ℝ) + 19 * Erdos99.diam (E99.Skeleton.skeleton A)

/-- (FP19) from the number `N` on: the inequality for every contact-minimal set with `n ≥ N`
points. -/
def FP19From (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsContactMinimal n A →
    ((A \ skeleton A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2
      ≤ (A.card : ℝ) + 19 * Erdos99.diam (skeleton A)

/-- **(FP).** For all large `n`, the skeleton `S` of every contact-minimal set with `n` points
satisfies `c * (diam S) ^ 2 ≤ |S|`. This is the stronger form of the open statement. -/
def FP : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², E99.ContactMinimal.IsContactMinimal n A →
    Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (E99.Skeleton.skeleton A) ^ 2
      ≤ ((E99.Skeleton.skeleton A).card : ℝ)

/-- The statement of `Erdos99.theoremE_skeleton_surplus` (experiment E-29) for the number `N`:
there are no finite sets `S ⊆ A` of the plane such that `S` has at least `N` points,
`|A \ S| + c * (diam A) ^ 2 ≤ |A| + 19 * diam S`, and `S` has H1, H2, the first half of H4, H5, H6
and H8 of Theorem E. -/
def RobustEFrom (N : ℕ) : Prop :=
  ∀ A S : Finset Erdos99.Plane, S ⊆ A → N ≤ S.card →
    ((A \ S).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2
      ≤ (A.card : ℝ) + 19 * Erdos99.diam S →
    Erdos99.IsSeparated S →
    ¬ Erdos99.HasUnitTriangle S →
    ¬ Collinear ℝ (S : Set Erdos99.Plane) →
    (∀ x ∈ S, x ∉ Erdos99.hullVertices S → ∀ ν : Erdos99.Plane, ν ≠ 0 →
      ∃ y ∈ S, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) →
    (Erdos99.contactGraph S).Connected →
    2 * S.card ≤ (Erdos99.unitEdges S).card + (Erdos99.diamPairs S).card + 2 →
    False

theorem FP19_iff_exists_FP19From : FP19 ↔ ∃ N : ℕ, FP19From N :=
  Filter.eventually_atTop

/-- G: the theorem of experiment E-29 gives a number `N` with `RobustEFrom N`. -/
theorem exists_robustEFrom : ∃ N : ℕ, RobustEFrom N := by
  obtain ⟨N, hN⟩ := Erdos99.theoremE_skeleton_surplus
  refine ⟨N, fun A S hSA hcard hF h1 h2 h4 h5 h6 h8 => hN A S hSA hcard ?_ h1 h2 h4 h5 h6 h8⟩
  convert hF

/- ### Two numerical facts -/

/-- `C = 2 * √3 / π ≥ 1`. -/
lemma one_le_two_mul_sqrt_three_div_pi : (1 : ℝ) ≤ 2 * √3 / Real.pi := by
  have h3 : (1.7 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi := Real.pi_lt_d2
  rw [le_div_iff₀ Real.pi_pos]
  linarith

/-- `c = π / (2 * √3) ≥ 0.9`. -/
lemma nine_tenths_le_pi_div : (9 / 10 : ℝ) ≤ Real.pi / (2 * √3) := by
  have h3 : √3 < (1.74 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi := Real.pi_gt_d2
  have hs : (0 : ℝ) < √3 := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

/- ### The reduction -/

/-- **Every contact-minimal set with at least `(NG + 44) ^ 2` points violates the inequality of
(FP19)**, if `RobustEFrom NG` holds. Steps 1 and 3 of the proof of Theorem 4.4 of
the write-up: the skeleton has the six hypotheses of G on `S` (here `3 ≤ n` is needed), the
density bound B gives `diam A ≥ √n - 2 ≥ NG + 42`, and if the inequality held, then
`|S| ≥ c * D ^ 2 - 19 * D ≥ D ≥ NG`, so that G would apply to `S ⊆ A`. -/
theorem lt_of_isContactMinimal_of_robustEFrom {NG : ℕ} (hG : RobustEFrom NG) {n : ℕ}
    (hn : (NG + 44) ^ 2 ≤ n) {A : Finset ℝ²} (hA : IsContactMinimal n A) :
    (A.card : ℝ) + 19 * Erdos99.diam (skeleton A) <
      ((A \ skeleton A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2 := by
  by_contra hlt
  have hF := not_lt.1 hlt
  have hn3 : 3 ≤ n := by nlinarith [Nat.zero_le NG]
  have hsub : skeleton A ⊆ A := skeleton_subset A
  have hcard : A.card = n := hA.1.1
  have hmin : Erdos99.HasMinDist1 A := hA.1.2.1
  have hB : √(2 * √3 / Real.pi * (n : ℝ)) - 2 ≤ Erdos99.diam A :=
    E99.DensityBound.sqrt_sub_two_le_diam_of_hasMinDist1 hcard hmin
  have hNG0 : (0 : ℝ) ≤ (NG : ℝ) := Nat.cast_nonneg NG
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnR : ((NG : ℝ) + 44) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hC := one_le_two_mul_sqrt_three_div_pi
  have hsq : (NG : ℝ) + 44 ≤ √(2 * √3 / Real.pi * (n : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hD42 : (NG : ℝ) + 42 ≤ Erdos99.diam A := by linarith
  have hc := nine_tenths_le_pi_div
  have hdiam : Erdos99.diam (skeleton A) ≤ Erdos99.diam A :=
    Metric.diam_mono (Finset.coe_subset.2 hsub) A.finite_toSet.isBounded
  have hcardS : ((A \ skeleton A).card : ℝ) + ((skeleton A).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hS : (NG : ℝ) ≤ ((skeleton A).card : ℝ) := by
    have h1 : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2 - 19 * Erdos99.diam A
        ≤ ((skeleton A).card : ℝ) := by linarith
    have h3 : (9 / 10 : ℝ) * Erdos99.diam A ^ 2
        ≤ Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2 :=
      mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    have h4 : 20 * Erdos99.diam A ≤ (9 / 10 : ℝ) * Erdos99.diam A ^ 2 := by nlinarith
    linarith
  exact hG A (skeleton A) hsub (by exact_mod_cast hS) hF (skeleton_isSeparated hA.1)
    (skeleton_noUnitTriangle hA.1) (skeleton_not_collinear hA hn3) (skeleton_fan hA)
    (skeleton_connected hA) (E99.SkeletonMain.skeleton_rowCount hA hn3)

/-- **There is `N` such that every contact-minimal set with at least `N` points violates the
inequality of (FP19)**: it has `|A| + 19 * diam S < |A \ S| + c * D ^ 2`. -/
theorem exists_forall_lt_of_isContactMinimal :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ², IsContactMinimal n A →
      (A.card : ℝ) + 19 * Erdos99.diam (skeleton A) <
        ((A \ skeleton A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * Erdos99.diam A ^ 2 := by
  obtain ⟨NG, hG⟩ := exists_robustEFrom
  exact ⟨(NG + 44) ^ 2, fun n hn A hA => lt_of_isContactMinimal_of_robustEFrom hG hn hA⟩

/-- The threshold of Theorem 4.4 of the write-up: if `RobustEFrom NG` holds and (FP19)
holds from `N19` on, no contact-minimal set has `n ≥ max N19 ((NG + 44) ^ 2)` points. -/
theorem not_isContactMinimal_of_FP19From {NG : ℕ} (hG : RobustEFrom NG) {N19 : ℕ}
    (h19 : FP19From N19) {n : ℕ} (hn : max N19 ((NG + 44) ^ 2) ≤ n) (A : Finset ℝ²) :
    ¬ IsContactMinimal n A := fun hA =>
  absurd (h19 n (le_trans (le_max_left _ _) hn) A hA)
    (not_le.2 (lt_of_isContactMinimal_of_robustEFrom hG (le_trans (le_max_right _ _) hn) hA))

/-- The same with the number `NG` of experiment E-29 bound by a quantifier: one number `NG`
serves every `N19`. -/
theorem exists_threshold :
    ∃ NG : ℕ, RobustEFrom NG ∧ ∀ N19 : ℕ, FP19From N19 →
      ∀ n : ℕ, max N19 ((NG + 44) ^ 2) ≤ n → ∀ A : Finset ℝ², ¬ IsContactMinimal n A := by
  obtain ⟨NG, hG⟩ := exists_robustEFrom
  exact ⟨NG, hG, fun N19 h19 n hn A => not_isContactMinimal_of_FP19From hG h19 hn A⟩

/-- **The reduction theorem: (FP19) implies the target** (the write-up, Theorem 4.4). -/
theorem target_of_FP19 : FP19 → (type_of% @Erdos99.erdos_99) := by
  intro h
  obtain ⟨N19, h19⟩ := FP19_iff_exists_FP19From.1 h
  obtain ⟨NG, hG⟩ := exists_robustEFrom
  exact no_isContactMinimal_iff.1 (eventually_atTop.2
    ⟨max N19 ((NG + 44) ^ 2), fun n hn A => not_isContactMinimal_of_FP19From hG h19 hn A⟩)

/-- The target implies (FP19). The proof has no content: if the target holds, then for large `n`
there is no contact-minimal set with `n` points, so (FP19) speaks about nothing. -/
theorem FP19_of_target : (type_of% @Erdos99.erdos_99) → FP19 := by
  intro h
  have h' := no_isContactMinimal_iff.2 h
  unfold FP19
  filter_upwards [h'] with n hn A hA
  exact absurd hA (hn A)

/-- **(FP19) is equivalent to the target.** -/
theorem FP19_iff_target : FP19 ↔ (type_of% @Erdos99.erdos_99) :=
  ⟨target_of_FP19, FP19_of_target⟩

/- ### (FP) and other forms of (FP19) -/

/-- (FP) implies (FP19): `diam S = D` for a contact-minimal set, `|A \ S| + |S| = |A|`, and
`19 * diam S ≥ 0`. -/
theorem FP19_of_FP : FP → FP19 := by
  intro h
  unfold FP at h
  unfold FP19
  filter_upwards [h] with n hn A hA
  have h1 := hn A hA
  have hcardS : ((A \ skeleton A).card : ℝ) + ((skeleton A).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (skeleton_subset A)
  have hd : Erdos99.diam (skeleton A) = Erdos99.diam A := ehyp_diam_skeleton hA
  have hD0 : 0 ≤ Erdos99.diam (skeleton A) := Metric.diam_nonneg
  rw [hd] at h1 hD0 ⊢
  linarith

/-- (FP) implies the target (the write-up, Theorem 4.1). -/
theorem target_of_FP : FP → (type_of% @Erdos99.erdos_99) :=
  fun h => target_of_FP19 (FP19_of_FP h)

/-- (FP) is equivalent to the target. The direction from the target has no content. -/
theorem FP_iff_target : FP ↔ (type_of% @Erdos99.erdos_99) := by
  refine ⟨target_of_FP, fun h => ?_⟩
  have h' := no_isContactMinimal_iff.2 h
  unfold FP
  filter_upwards [h'] with n hn A hA
  exact absurd hA (hn A)

/-- (FP19) with `n` in the place of `|A|` and with `Metric.diam` written out. -/
theorem FP19_iff_card :
    FP19 ↔ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsContactMinimal n A →
      ((A \ skeleton A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * diam (A : Set ℝ²) ^ 2
        ≤ (n : ℝ) + 19 * diam ((skeleton A : Finset ℝ²) : Set ℝ²) := by
  unfold FP19
  refine eventually_congr (Eventually.of_forall fun n => forall_congr' fun A => ?_)
  refine imp_congr_right fun hA => ?_
  rw [hA.1.1]
  rfl

/-- (FP19) in the form `c * D ^ 2 ≤ |S| + 19 * D` (the write-up, section 1.2). -/
theorem FP19_iff_skeleton_density :
    FP19 ↔ ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsContactMinimal n A →
      Real.pi / (2 * Real.sqrt 3) * diam (A : Set ℝ²) ^ 2
        ≤ ((skeleton A).card : ℝ) + 19 * diam (A : Set ℝ²) := by
  unfold FP19
  refine eventually_congr (Eventually.of_forall fun n => forall_congr' fun A => ?_)
  refine imp_congr_right fun hA => ?_
  have hcardS : ((A \ skeleton A).card : ℝ) + ((skeleton A).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (skeleton_subset A)
  rw [ehyp_diam_skeleton hA]
  show ((A \ skeleton A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * diam (A : Set ℝ²) ^ 2
      ≤ (A.card : ℝ) + 19 * diam (A : Set ℝ²) ↔ _
  constructor <;> intro h <;> linarith

end E99.Reduction

#print axioms E99.Reduction.target_of_FP19
#print axioms E99.Reduction.FP19_iff_target
#print axioms E99.Reduction.exists_forall_lt_of_isContactMinimal
#print axioms E99.Reduction.exists_threshold
#print axioms E99.Reduction.target_of_FP
#print axioms E99.Reduction.FP_iff_target
#print axioms E99.Reduction.FP19_iff_card
#print axioms E99.Reduction.FP19_iff_skeleton_density
