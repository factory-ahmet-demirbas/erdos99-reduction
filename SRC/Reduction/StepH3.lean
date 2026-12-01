import FormalConjectures.ErdosProblems.«99»
import Mathlib
import OMAReductions.R_Erdos99_erdos_99_R3
import SkeletonChain.SkeletonMain

/-!
# Hypothesis `H3` of the reduction file holds

Experiment E-45 of the Erdős 99 workstream, 30 Nov 2026. Report:
the project log E-45.

The reduction file `OMAReductions/R_Erdos99_erdos_99_R3.lean` states `H3` with Mathlib and the
problem file alone. This module proves `H3` from the theorems of the skeleton chain:
`E99.Skeleton.skeleton_not_collinear`, `skeleton_fan`, `skeleton_connected` (module
`SkeletonChain.SkeletonEHyp`) and `E99.SkeletonMain.skeleton_rowCount` (module
`SkeletonChain.SkeletonMain`).

* `isContactMinimal_iff_written`: the words of the reduction file for a contact-minimal set are
  the definition `E99.ContactMinimal.IsContactMinimal` of experiment E-12. The proof is
  `Iff.rfl`: the two texts are the same after unfolding.
* `skeleton_eq_written`: the same for the skeleton.
* `written_of_interface`: the four properties in the words of the reduction file follow from
  the same four properties in the words of the interface.
* `holds : OMA.R_Erdos99_erdos_99_R3.H3`.

A step file `proofs/Erdos99.erdos_99.R3.H3.lean` of the site would consist of the skeleton chain
as one file, the text of this module from `namespace` to `end`, and the line
`theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3.H3 := E99.Reduction.StepH3.holds`.
-/

namespace E99.Reduction.StepH3

open EuclideanGeometry

/-- A point is a hull vertex of `X` if and only if it lies in `X` and is an extreme point of the
convex hull of `X`. -/
lemma mem_hullVertices_iff {X : Finset ℝ²} {x : ℝ²} :
    x ∈ Erdos99.hullVertices X ↔
      x ∈ X ∧ x ∈ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) := by
  simp only [Erdos99.hullVertices, Finset.mem_filter]

/-- The graph of the reduction file is the unit graph of the interface. -/
lemma fromRel_eq_contactGraph (X : Finset ℝ²) :
    SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1) = Erdos99.contactGraph X := by
  ext x y
  rw [SimpleGraph.fromRel_adj]
  change x ≠ y ∧ (dist (x : ℝ²) y = 1 ∨ dist (y : ℝ²) x = 1) ↔ dist (x : ℝ²) y = 1
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · rw [dist_comm]
      exact h
  · intro h
    refine ⟨fun hxy => ?_, Or.inl h⟩
    rw [hxy, dist_self] at h
    exact zero_ne_one h

/-- The set of unordered unit pairs of the reduction file is `Erdos99.unitEdges`. -/
lemma unitEdges_eq (X : Finset ℝ²) :
    ((X ×ˢ X).filter (fun z => dist z.1 z.2 = 1)).image (fun z => s(z.1, z.2)) =
      Erdos99.unitEdges X := by
  ext e
  simp only [Erdos99.unitEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product]

/-- The set of unordered diametral pairs of the reduction file is `Erdos99.diamPairs`. -/
lemma diamPairs_eq (X : Finset ℝ²) :
    ((X ×ˢ X).filter (fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = Metric.diam (X : Set ℝ²))).image
        (fun z => s(z.1, z.2)) = Erdos99.diamPairs X := by
  ext e
  simp only [Erdos99.diamPairs, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [Finset.mem_filter] at hz ⊢
    exact hz
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rw [Finset.mem_filter] at hz ⊢
    exact hz

/-- The words of the reduction file for "`A` is contact-minimal with `n` points" are the
definition of experiment E-12. -/
theorem isContactMinimal_iff_written (n : ℕ) (A : Finset ℝ²) :
    E99.ContactMinimal.IsContactMinimal n A ↔
      (let T : Finset ℝ² → Prop := fun B => B.card = n ∧ Erdos99.HasMinDist1 B ∧
          IsMinOn (fun C : Finset ℝ² => Metric.diam (C : Set ℝ²))
            {C : Finset ℝ² | C.card = n ∧ Erdos99.HasMinDist1 C} B ∧
          ¬ ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
        let u : Finset ℝ² → ℕ := fun B => ((B ×ˢ B).filter (fun z => dist z.1 z.2 = 1)).card
        let d : Finset ℝ² → ℕ := fun B =>
          ((B ×ˢ B).filter (fun z => dist z.1 z.2 = Metric.diam (B : Set ℝ²))).card
        T A ∧ ∀ B : Finset ℝ², T B → u A ≤ u B ∧ (u B = u A → d A ≤ d B)) :=
  Iff.rfl

/-- The words of the reduction file for the skeleton are the definition of experiment E-27. -/
theorem skeleton_eq_written (A : Finset ℝ²) :
    E99.Skeleton.skeleton A = A.filter (fun p => ∃ q ∈ A, dist p q = 1) :=
  rfl

/-- The last four properties of `H2` and `H3` of the reduction file, in its words, follow from
the fields `notCollinear`, `fan`, `connected` and `rowCount` of the interface. -/
lemma written_of_interface {X : Finset ℝ²}
    (h4 : ¬ Collinear ℝ (X : Set ℝ²))
    (h5 : ∀ x ∈ X, x ∉ Erdos99.hullVertices X → ∀ ν : ℝ², ν ≠ 0 →
      ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν)
    (h6 : (Erdos99.contactGraph X).Connected)
    (h8 : 2 * X.card ≤ (Erdos99.unitEdges X).card + (Erdos99.diamPairs X).card + 2) :
    ¬ Collinear ℝ (X : Set ℝ²) ∧
      (∀ x ∈ X, x ∉ Set.extremePoints ℝ (convexHull ℝ (X : Set ℝ²)) → ∀ ν : ℝ², ν ≠ 0 →
        ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν) ∧
      (SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1)).Connected ∧
      2 * X.card ≤
        (((X ×ˢ X).filter (fun z => dist z.1 z.2 = 1)).image (fun z => s(z.1, z.2))).card +
        (((X ×ˢ X).filter (fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = Metric.diam (X : Set ℝ²))).image
          (fun z => s(z.1, z.2))).card + 2 := by
  refine ⟨h4, fun x hx hxe ν hν =>
    h5 x hx (fun hv => hxe (mem_hullVertices_iff.1 hv).2) ν hν, ?_, ?_⟩
  · rw [fromRel_eq_contactGraph]
    exact h6
  · rw [unitEdges_eq, diamPairs_eq]
    exact h8

/-- **`H3` of the reduction file holds.** -/
theorem holds : OMA.R_Erdos99_erdos_99_R3.H3 := by
  unfold OMA.R_Erdos99_erdos_99_R3.H3
  exact fun n hn A hA =>
    have hA' : E99.ContactMinimal.IsContactMinimal n A := hA
    written_of_interface (X := E99.Skeleton.skeleton A)
      (E99.Skeleton.skeleton_not_collinear hA' hn) (E99.Skeleton.skeleton_fan hA')
      (E99.Skeleton.skeleton_connected hA') (E99.SkeletonMain.skeleton_rowCount hA' hn)

end E99.Reduction.StepH3

#print axioms E99.Reduction.StepH3.isContactMinimal_iff_written
#print axioms E99.Reduction.StepH3.holds
