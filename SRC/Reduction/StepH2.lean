import FormalConjectures.ErdosProblems.«99»
import Mathlib
import OMAReductions.R_Erdos99_erdos_99_R3
import Reduction.RobustMain

/-!
# Hypothesis `H2` of the reduction file holds

Experiment E-45 of the Erdős 99 workstream, 30 Nov 2026. Report:
the project log E-45.

The reduction file `OMAReductions/R_Erdos99_erdos_99_R3.lean` is written for the site
lefttosolve.com. A reduction file of the site may declare nothing but its hypotheses, so `H2` is
stated there with Mathlib and the problem file alone. This module proves `H2` from
`Erdos99.theoremE_deficit` (module `Reduction.RobustMain`, experiment E-29). The two statements
differ only in that `H2` writes out the definitions `IsSeparated`, `HasUnitTriangle`, `diam`,
`hullVertices`, `contactGraph`, `unitEdges` and `diamPairs` of the interface.

* `mem_hullVertices_iff`, `fromRel_eq_contactGraph`, `unitEdges_eq`, `diamPairs_eq`: the
  written-out forms are the definitions of the interface.
* `holds : OMA.R_Erdos99_erdos_99_R3.H2`.

A step file `proofs/Erdos99.erdos_99.R3.H2.lean` of the site would consist of the robust chain
as one file, the text of this module from `namespace` to `end`, and the line
`theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3.H2 := E99.Reduction.StepH2.holds`.
-/

namespace E99.Reduction.StepH2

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

/-- **`H2` of the reduction file holds.** It is `Erdos99.theoremE_deficit` for the deficit 19. -/
theorem holds : OMA.R_Erdos99_erdos_99_R3.H2 := by
  unfold OMA.R_Erdos99_erdos_99_R3.H2
  obtain ⟨N, hN⟩ := Erdos99.theoremE_deficit
  refine ⟨N, fun X hcard h1 h2 h3 h4 h5 h6 h8 => ?_⟩
  have h6' : (SimpleGraph.fromRel (fun x y : X => dist (x : ℝ²) y = 1)).Connected := h6
  rw [fromRel_eq_contactGraph] at h6'
  have h8' : 2 * X.card ≤
      (((X ×ˢ X).filter (fun z => dist z.1 z.2 = 1)).image (fun z => s(z.1, z.2))).card +
      (((X ×ˢ X).filter (fun z => z.1 ≠ z.2 ∧ dist z.1 z.2 = Metric.diam (X : Set ℝ²))).image
        (fun z => s(z.1, z.2))).card + 2 := h8
  rw [unitEdges_eq, diamPairs_eq] at h8'
  exact hN 19 le_rfl X hcard h1 h2 h3 h4
    (fun x hx hxv ν hν =>
      h5 x hx (fun hext => hxv (mem_hullVertices_iff.2 ⟨hx, hext⟩)) ν hν)
    h6' h8'

end E99.Reduction.StepH2

#print axioms E99.Reduction.StepH2.holds
