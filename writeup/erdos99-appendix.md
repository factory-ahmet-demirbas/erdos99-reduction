# Erdős Problem 99: second file of the write-up (sections 2, 3, 7 and 9, and the table of the sources)

Second file of the write-up of the Erdős 99 workstream. **Version 3 (the final version of the workstream), 1 Dec 2026. State of the sources: 30 Nov 2026, 22:15 UTC (see the head of the first file).**

The first file is `writeup/erdos99.md`. It has the abstract, the key to the internal labels (E-NN, the orchestrator, the site, the cut-off), the statement and the notation (section 0), the status and the grades (section 1), the reduction theorem (section 4), what remains (section 5), the references (section 6) and the change log (section 8). References to those sections point to the first file.

**The problem stays open. Nothing in this file proves or refutes the target.** What is proved in Lean is that the target is equivalent to the statement (FP19) of section 1.2. This file states the Lean-checked steps of that proof in words (section 2), describes the written proofs behind three of them (section 3), records the places where two sources of the workstream disagree (section 7), lists the sources with their hashes (section 8, continued) and has, as an appendix, the first-order rigidity of the skeleton, which the reduction no longer uses (section 9).

## 2. Part I: the Lean-checked steps

Every statement of this part is the content of the Lean declarations named under it. Each subsection gives the file, the check, the statements in words, the idea of the proof, and the places where the Lean statement differs from the statement in words. The proof ideas follow the Lean proofs as their authors describe them in the reports and READMEs named; they are meant to be readable without Lean and are not a second proof. Unless a subsection says otherwise, Lean names are in the namespace named at its head.

**The three bodies of Lean files on which the reduction of section 4.4 rests.** (a) Section 2.1 (E-12): the target holds if and only if for all large $n$ no contact-minimal set with $n$ points exists. (b) Section 2.6 (E-27 with E-39), built on sections 2.1 and 2.4: for a contact-minimal set with $n \ge 3$ points the skeleton has every hypothesis of Theorem E except the density, with no hypothesis on rigidity or on stresses. (c) Sections 2.7 and 2.8 (E-26 and E-29): Theorem E, and its form with a deficit of $19\,D$ points in the density. The reduction uses one statement more, the lower bound for the diameter of section 2.3 (E-18). Sections 2.2 and 2.5 hold tools for work on the open statement; of the proofs of section 4 only the second proof of Theorem 4.1 (section 4.2) uses them.

Check dates are UTC, 29 Nov 2026, unless another date is given. The site liaison also assembled the six files `ToolboxFullTemplate.lean`, `UpperBound.lean`, `ContactMinimal.lean`, `StrictStress.lean`, `DensityBound.lean`, `EulerFormula.lean` into one file of 7,405 lines and 377,624 bytes with 322 declarations; `oma_local_check.py lemmas` passed on it at 08:21 (`lean/README.md`).

### 2.1 Contact-minimal sets and the reduction to them (E-12)

File `lean/ContactMinimal.lean`, namespace `E99.ContactMinimal`, 25 declarations. Grade 3, two computers (author 04:50, liaison 05:04). Report `logs/E-12.md`, README `lean/README-contact-minimal.md`.

**Definitions.**

```lean
noncomputable def unitPairs (A : Finset ℝ²) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card

noncomputable def diamPairs (A : Finset ℝ²) : ℕ :=
  ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set ℝ²))).card

def TriangleFreeMinimizer (n : ℕ) (A : Finset ℝ²) : Prop :=
  A.card = n ∧ Erdos99.HasMinDist1 A ∧
    IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A ∧
    ¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1

def IsContactMinimal (n : ℕ) (A : Finset ℝ²) : Prop :=
  TriangleFreeMinimizer n A ∧ ∀ B : Finset ℝ², TriangleFreeMinimizer n B →
    unitPairs A ≤ unitPairs B ∧ (unitPairs B = unitPairs A → diamPairs A ≤ diamPairs B)
```

In words: `unitPairs A` is the number of ordered pairs $(p, q)$ of points of $A$ at distance 1, which is $2m$. `diamPairs A` is the number of ordered pairs at distance $\operatorname{diam} A$, which is $2k$ when the diameter is positive. A *triangle-free minimizer with $n$ points* is a minimizer with $n$ points (section 0.4) without a unit triangle. A set is *contact-minimal with $n$ points* if it is a triangle-free minimizer with $n$ points and the pair $(m, k)$ is least in the lexicographic order among all triangle-free minimizers with $n$ points: first the fewest unit pairs, then the fewest diametral pairs (`isContactMinimal_iff_lex`).

**Theorem 2.1.1 (existence).** Let $n$ be a natural number. If a triangle-free minimizer with $n$ points exists, then a contact-minimal set with $n$ points exists. Lean: `exists_isContactMinimal`.

*Idea of the proof.* The pairs $(2m, 2k)$ are pairs of natural numbers, and the lexicographic order on such pairs is a well-order. So the set of pairs that occur has a least element.

**Theorem 2.1.2 (reduction).** The target holds if and only if there is $N$ such that for every $n \ge N$ no contact-minimal set with $n$ points exists. Lean: `no_isContactMinimal_iff`, of the form

```lean
theorem no_isContactMinimal_iff :
    (∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², ¬ IsContactMinimal n A) ↔
      type_of% @Erdos99.erdos_99
```

where `type_of% @Erdos99.erdos_99` is the proposition of the target itself, taken from the problem file.

*Idea of the proof.* The target says that for all large $n$ every minimizer with $n$ points has a unit triangle, that is, no triangle-free minimizer with $n$ points exists. By Theorem 2.1.1 a triangle-free minimizer with $n$ points exists if and only if a contact-minimal set with $n$ points exists.

So a proof of the target may start from a contact-minimal set $A$ with $n$ points, for an arbitrarily large $n$, and has to reach a contradiction. From here on the properties of such a set are collected.

**Theorem 2.1.3 (scaling).** Let $A$ be a minimizer, and let $B$ be a 1-separated set with as many points as $A$ and $\operatorname{diam} B \le \operatorname{diam} A$. Then $B$ has minimum distance 1 and $\operatorname{diam} B = \operatorname{diam} A$. Lean: `minimizer_of_sep_of_diam_le`.

*Idea of the proof.* Let $\mu \ge 1$ be the least distance between two points of $B$. The set $B/\mu$ has minimum distance 1, so $\operatorname{diam} A \le \operatorname{diam}(B)/\mu \le \operatorname{diam}(A)/\mu$. Since $\operatorname{diam} A \ge 1 > 0$ this gives $\mu \le 1$, hence $\mu = 1$, and then $B$ itself is admissible, so $\operatorname{diam} A \le \operatorname{diam} B$.

**Theorem 2.1.4 (a map that creates no contact keeps every contact).** Let $A$ be contact-minimal with diameter $D$, and let $g$ be a map from $A$ to the plane with
(i) $\lvert g(p) - g(q)\rvert \ge 1$ for all $p \ne q$ in $A$;
(ii) $\lvert g(p) - g(q)\rvert = 1$ only if $\lvert p - q\rvert = 1$;
(iii) $\lvert g(p) - g(q)\rvert \le D$ for all $p, q$ in $A$;
(iv) $\lvert g(p) - g(q)\rvert = D$ only if $\lvert p - q\rvert = D$.
Then $\lvert g(p) - g(q)\rvert = 1$ for every unit pair $\{p, q\}$ of $A$, and $\lvert g(p) - g(q)\rvert = D$ for every diametral pair. Lean: `IsContactMinimal.contacts_preserved`; the underlying statement for triangle-free minimizers is `TriangleFreeMinimizer.image`.

*Idea of the proof.* By (i) the map is injective, so $g(A)$ has $n$ points and is 1-separated, and by (iii) its diameter is at most $D$. By Theorem 2.1.3 it is a minimizer of diameter $D$. By (ii) every unit pair of $g(A)$ is the image of a unit pair of $A$. So a unit triangle of $g(A)$ would come from a unit triangle of $A$, and $g(A)$ is a triangle-free minimizer with at most $m$ unit pairs. As $A$ has the fewest, the number is $m$, so every unit pair is kept. By (iv) the same argument applies to the diametral pairs.

**Theorem 2.1.5 (perturbation).** Let $A$ be contact-minimal and let $v$ be a velocity field on $A$ such that
- $\langle p - q,\, v_p - v_q\rangle \ge 0$ for every unit pair $\{p, q\}$, and
- for every diametral pair $\{p, q\}$ either $v_p = v_q$ or $\langle p - q,\, v_p - v_q\rangle < 0$.

Then $v_p = v_q$ for every unit pair and for every diametral pair. Lean: `perturbation_strong`. The special case in which $v_p = v_q$ is assumed for every diametral pair is the statement called (★) in `findings.md`: `perturbation`. For the conclusion on unit pairs alone it is enough that $A$ has the fewest unit pairs among the triangle-free minimizers: `perturbation_of_unit_min`.

*Idea of the proof.* Apply Theorem 2.1.4 to $g(p) = p + t\,v_p$ with a small $t > 0$. One has $\lvert g(p) - g(q)\rvert^2 = \lvert p - q\rvert^2 + 2t\,\langle p - q, v_p - v_q\rangle + t^2\,\lvert v_p - v_q\rvert^2$. For a unit pair this is at least 1, and it is equal to 1 only if $v_p = v_q$. For a diametral pair it is $D^2$ if $v_p = v_q$ and less than $D^2$ for small $t$ otherwise. All other distances lie strictly between 1 and $D$ and stay there for small $t$. The set is finite, so one $t$ serves all pairs (`exists_motion`). Hence (i) to (iv) hold, every contact is kept, and by the two cases of equality this means $v_p = v_q$ on every unit pair and every diametral pair.

**Theorem 2.1.6 (first consequences).** Let $A$ be contact-minimal.

(a) Let $T$ be a set of points such that every diametral pair of $A$ has both points in $T$ or none, and suppose that some unit pair of $A$ has exactly one point in $T$. Then for every vector $w \ne 0$ there is a unit pair $\{p, q\}$ with $p \in T$, $q \notin T$ and $\langle p - q, w\rangle < 0$. Lean: `exists_crossing_unit_pair`.

(b) Let $p \in A$ be a point that lies in no diametral pair and has a unit neighbour. Then for every $w \ne 0$ some unit neighbour $q$ of $p$ has $\langle q - p, w\rangle > 0$. In words: no closed half-plane bounded by a line through $p$ contains all unit neighbours of $p$. Lean: `unit_neighbours_not_in_half_plane`.

(c) Such a point $p$ has at least three unit neighbours. Lean: `three_unit_neighbours`, `three_le_card_unit_neighbours`.

(d) Let $p \in A$ and $w \ne 0$ with $\langle q - p, w\rangle \le 0$ for all $q \in A$. Then $p$ is an endpoint of a diametral pair or $p$ has no unit neighbour. This applies to every $p$ that is not in the convex hull of $A \setminus \{p\}$. Lean: `diametral_or_free_of_supporting_line`, `diametral_or_free_of_hull_vertex`.

*Idea of the proof.* (a) Let $v = w$ on $T$ and $v = 0$ elsewhere. Then $v_p = v_q$ on every diametral pair and on every unit pair that does not cross the border of $T$. If $\langle p - q, w\rangle \ge 0$ held for all crossing unit pairs, Theorem 2.1.5 would give $v_p = v_q$ on a crossing pair, that is $w = 0$. (b) is (a) for $T = \{p\}$. (c) Take a unit neighbour $q_1$ and a vector $w \ne 0$ orthogonal to $q_1 - p$; by (b) for $w$ and for $-w$ there are unit neighbours on both sides of the line through $p$ and $q_1$. (d) follows from (b); in the second case a line separating $p$ from the convex hull of the other points gives $w$.

**Lean and the statement in words.** The Lean file counts ordered pairs. A unit triangle is written as three distances equal to 1, which is `Erdos99.FormsEquilateralTriangle` unfolded. A velocity field is a function on the whole plane. The site liaison compared the statements of this file with their description and found no difference (`lean/second-check/README.md`).

### 2.2 The upper bound for the least diameter (E-13)

File `lean/UpperBound.lean`, namespace `E99.UpperBound`, 14 declarations, no definitions. Grade 3, two computers (author 04:36 to 04:38, liaison 05:01). Report `logs/E-13.md`, README `lean/README-upperbound.md`.

**Theorem 2.2.1.** Let $n \ge 2$ and let $A$ be a minimizer with $n$ points. Then
$$D^2 \le \frac{2\sqrt3}{\pi}\,(n - 1), \qquad\text{that is,}\qquad c\,D^2 + 1 \le n .$$
Lean: `diam_sq_le_of_isMinOn`, `density_le_card_of_isMinOn`, `diam_le_sqrt_of_isMinOn`. The Lean statements have only the hypotheses `2 ≤ n` and the minimality `IsMinOn …`; they do not need `A.card = n` or `HasMinDist1 A`.

**Theorem 2.2.2.** Let $n \ge 2$. For every real $t > (2\sqrt3/\pi)(n-1)$ there is a set with $n$ points, minimum distance 1 and squared diameter less than $t$. There is a set with $n$ points, minimum distance 1 and squared diameter at most $(2\sqrt3/\pi)\,n$. Lean: `exists_hasMinDist1_diam_sq_lt`, `exists_hasMinDist1_diam_sq_le`.

**Theorem 2.2.3 (Blichfeldt's principle for the triangular lattice).** A measurable set of the plane of area greater than $(n-1)\sqrt3/2$ contains $n$ points with pairwise distances at least 1. Lean: `exists_separated_subset`; for a general lattice, `exists_card_lattice_points_in_translate`.

*Idea of the proofs.* Let $\Lambda$ be the lattice spanned by $(1, 0)$ and $(1/2, \sqrt3/2)$. Its fundamental parallelogram $P$ has area $\sqrt3/2$, and two distinct points of $\Lambda$ are at distance at least 1, because $\lvert u\,(1,0) + v\,(1/2,\sqrt3/2)\rvert^2 = u^2 + uv + v^2 = \tfrac14\big((2u+v)^2 + 3v^2\big) \ge 1$ for integers $(u, v) \ne (0, 0)$. For a measurable set $s$ the integral over $x \in P$ of the number of points of $x + \Lambda$ in $s$ is the area of $s$, because the translates of $P$ by $\Lambda$ tile the plane. If every translate of $\Lambda$ had at most $n - 1$ points in $s$, the area of $s$ would be at most $(n-1)\sqrt3/2$. This is Theorem 2.2.3. Now take for $s$ the open disk of radius $\sqrt t/2$: its area $\pi t/4$ is greater than $(n-1)\sqrt3/2$ exactly if $t > (2\sqrt3/\pi)(n-1)$, and its $n$ points have diameter less than $\sqrt t$. Dividing the set by its least distance, which is at least 1, makes the minimum distance exactly 1 and does not increase the diameter. This is Theorem 2.2.2. A minimizer has diameter at most that of every such set, so $D^2 < t$ for all these $t$, which is Theorem 2.2.1.

**Credit.** The argument is a port of the lemma `minDiam_sq_le` of N. Stewart's Lean development (`Erdos99Proof/Core01.lean`, lines 6287 to 6447; repository and commit in section 6) to the definitions of the target. New in E-13 are the step to minimum distance exactly 1, the bound with $n - 1$ in place of $n$, and the form for a general lattice basis and a measurable set. One auxiliary lemma (`exists_dist_eq_diam`) is copied from the public file R2 of @sanchan (section 6.3).

### 2.3 The density bound and Euler's formula (E-18)

Files `lean/DensityBound.lean` (namespace `E99.DensityBound`, 49 declarations) and `lean/EulerFormula.lean` (namespace `E99.EulerFormula`, 164 declarations). Grade 3, two computers (author 05:17 to 05:19 and 05:51 to 05:53, liaison 07:46). Report `logs/E-18.md`, README `lean/README-density-euler.md`.

**Theorem 2.3.1 (density bound).** Let $A$ be a 1-separated set with $n$ points and diameter $D$. Then
$$n \le c\,(D + 2)^2 .$$
Hence a set with $n$ points and minimum distance 1 has $\sqrt{(2\sqrt3/\pi)\,n} - 2 \le D$. No minimality is assumed. Lean: `card_le_density_mul_sq`, `sqrt_sub_two_le_diam_of_hasMinDist1`; expanded forms `card_le_density`, `card_le_density_of_two_le`.

*Idea of the proof.* Give every point $p$ of $A$ its cell: the points of the plane at distance less than $1/\sqrt3$ from $p$ that are nearer to $p$ than to every other point of $A$. Different cells are disjoint, and each cell has area at least $\sqrt3/2$, the area of the regular hexagon with inradius $1/2$. All cells lie in the union of the closed unit disks around the points of $A$, a compact set of diameter at most $D + 2$, whose area is at most $\pi (D+2)^2/4$ by the isodiametric inequality (Bieberbach 1915). So $n\,\sqrt3/2 \le \pi (D+2)^2/4$.

Together with Theorem 2.2.1 this gives, for a minimizer with $n$ points, $\sqrt{(2\sqrt3/\pi)\,n} - 2 \le D \le \sqrt{(2\sqrt3/\pi)(n-1)}$. In particular $D \to \infty$ as $n \to \infty$, and $n = c\,D^2 + O(D)$.

**Credit.** The Lean proofs of the cells, of the isodiametric inequality and of the density bound are N. Stewart's (`Erdos99Proof/Core02.lean`, lines 6281 to 7047, and six declarations of `Core01.lean`). In print the bound is older: Bezdek and Fodor (1999, introduction) derive $D(n) \ge \sqrt{2\sqrt3\,n/\pi} - 1$ from a theorem of L. Fejes Tóth and Bieberbach's inequality (quoted from `research/packing-density/bezdek-fodor-1999.md`; not Lean-checked in this form). E-18 changed two lines of one proof, removed two unused declarations and added the section `Target` (six theorems) that states the result for the definitions of the target.

**The unit graph of a finite set $X$** (definitions of `EulerFormula.lean`). The *unit edges* are the unordered unit pairs of $X$ (`unitEdges X`). The *drawing* is the union of $X$ and of the closed segments between the points of the unit pairs (`unitDrawing X`). A *face* is a connected component of the complement of the drawing (`unitFaces X`); the unbounded component is a face. The *boundary edges* of a face $f$ are the unit pairs whose open segment meets the closure of $f$ (`unitBdryEdges X f`), and $\lvert\partial f\rvert$ is their number. The unit graph is *connected* if $X$ is not empty and any two points of $X$ are joined by a chain of unit pairs (`UnitConnected X`).

**Theorem 2.3.2 (Euler's formula).** Let $X$ be 1-separated with $m$ unit pairs.
(a) If the unit graph of $X$ is connected, then $X$ has finitely many faces and $\lvert X\rvert + (\text{number of faces}) = m + 2$. Lean: `euler_unitGraph`.
(b) If $X$ is not empty, then $m + 2 \le (\text{number of faces}) + \lvert X\rvert$. Lean: `euler_ineq_unitGraph`.

**Theorem 2.3.3 (faces of a triangle-free set).** Let $X$ be 1-separated, triangle-free and not empty, with $m$ unit pairs. Then $X$ has finitely many faces, and:
(a) For every finite family of faces, $\sum_f \lvert\partial f\rvert \le 2m$. This needs no triangle-freeness. Lean: `sum_card_unitBdryEdges_le`.
(b) If $X$ has at least two faces, every face has $\lvert\partial f\rvert \ge 4$. Lean: `four_le_card_unitBdryEdges`.
(c) If $X$ has at least two faces and $\lvert\partial f\rvert = 4$, the boundary edges of $f$ are the four sides $\{a,b\}, \{b,c\}, \{c,d\}, \{d,a\}$ of a cycle of four distinct points of $X$, that is, of a rhombus with sides 1. Lean: `unitBdryEdges_eq_cycle_of_card_eq_four`.
(d) If $X$ has at least two faces, then, the sum being over all faces,
$$\sum_f \big(\lvert\partial f\rvert - 4\big) + 2m + 8 \le 4\,\lvert X\rvert .$$
Lean: `unitFaces_excess_of_triangleFree`.
(e) $m + 2 \le 2\lvert X\rvert$, and if $\lvert X\rvert \ge 3$ then $m + 4 \le 2\lvert X\rvert$. Lean: `unitEdges_counts_of_triangleFree`, `unitEdges_add_four_le_of_triangleFree`.

The sum in (d) is called the *face excess* of $X$. If $X$ has at least two faces, it is 0 exactly if every face, the unbounded one included, has exactly four boundary edges.

*Idea of the proofs.* In a 1-separated set a point of the set on a unit segment is an end of it, and a common point of two different unit segments is a common end (`isPlaneGraph_unitPairs`); so the drawing is a plane graph. Euler's formula is proved by induction on the number of points: remove a point that is not a cut vertex; an edge to a point of degree 1 does not change the faces, and every further edge at the removed point adds exactly one face (this is shown with winding numbers). The inequality (b) is proved by induction on the edges, starting from a forest, which has one face and fewer edges than points. For 2.3.3: if there are two faces, the boundary of a face is not a forest, so it contains a closed chain of unit pairs; without unit triangles such a chain has at least 4 edges, and exactly 4 only if it is a cycle of four points. Every edge is a boundary edge of at most two faces, which gives (a). Then $\sum_f(\lvert\partial f\rvert - 4) \le 2m - 4\,(\text{number of faces})$, and by 2.3.2(b) the number of faces is at least $m + 2 - \lvert X\rvert$; this is (d). With one face the graph is a forest and $m + 1 \le \lvert X\rvert$.

**Lean and the statement in words.** Faces are defined by topology, not by combinatorics. An edge that has the same face on both sides counts once in $\lvert\partial f\rvert$. The difference $\lvert\partial f\rvert - 4$ is the subtraction of natural numbers, which is 0 if $\lvert\partial f\rvert < 4$; by (b) this happens only if there is one face. In `unitFaces_excess_of_triangleFree` the faces are given as a finite set `F` with `(F : Set (Set ℝ²)) = unitFaces A`, and (d) is stated under the hypothesis `2 ≤ F.card`. The hypothesis "triangle-free" is written with `Erdos99.FormsEquilateralTriangle`, as in the target.

**Credit.** The plane graph, the faces and Euler's formula are N. Stewart's (`Erdos99Proof/Core01.lean`, lines 5 to 15, 2475 to 3845 and 4163 to 5265, and a few definitions). No step of his proofs was changed; three unused lemmas were removed. The section `Target` (39 declarations), with the faces of the target's sets and Theorem 2.3.3, is new in E-18.

### 2.4 The strict stress in class form and the counts that follow (E-19)

File `lean/StrictStress.lean`, namespace `E99.StrictStress`, 45 declarations; it compiles after `ContactMinimal.lean`. Grade 3, two computers (author 06:15 to 06:17, sixth version; liaison 07:48 on the two files joined, 70 declarations). Report `logs/E-19.md`, README `lean/README-strict-stress.md`.

**Theorem 2.4.1 (two lemmas of linear algebra).** Let $V$ be a real vector space and $a_e$, $e \in s$, finitely many linear functions on $V$.
(a) *Stiemke's lemma.* If every $v \in V$ with $a_e(v) \ge 0$ for all $e$ has $a_e(v) = 0$ for all $e$, then there are numbers $\mu_e > 0$ with $\sum_e \mu_e\,a_e = 0$. Lean: `stiemke_pointwise`; also `farkas`, `stiemke`.
(b) *Count.* Let $g$ be a linear map from $V$ to a space $V'$ of finite dimension that is injective on the common kernel of the $a_e$, and suppose that $\sum_e \mu_e\,a_e = 0$ with some $\mu_e \ne 0$. Then $\dim V + 1 \le \dim V' + \lvert s\rvert$. Lean: `finrank_add_one_le_of_relation`.

**Theorem 2.4.2 (strict stress, class form).** Let $A$ be contact-minimal. There are numbers $\mu_{pq} = \mu_{qp}$, one for every unit pair, all positive, such that
$$\sum_{(p,q)} \mu_{pq}\,\langle p - q,\, v_p - v_q\rangle = 0$$
for every velocity field $v$ with $v_p = v_q$ on every diametral pair; the sum is over the ordered unit pairs. Lean: `exists_isStrictStress` (the property is the definition `IsStrictStress A μ`). In terms of forces (`strict_stress`): for every subset $T$ of $A$ that contains with each point all its diametral partners, the forces $\mu_{pq}\,(p - q)$ of all unit pairs with $p \in T$ sum to zero. In particular the forces at a point that lies in no diametral pair sum to zero.

*Idea of the proof.* Let $V$ be the space of velocity fields that are constant on every diametral pair, and $a_e(v) = \langle p - q, v_p - v_q\rangle$ for a unit pair $e = \{p, q\}$. Statement (★) (Theorem 2.1.5) says that $a_e(v) \ge 0$ for all $e$ implies $v_p = v_q$ on all unit pairs, hence $a_e(v) = 0$ for all $e$. Stiemke's lemma gives the positive numbers.

**What this stress is not.** It is the *class form*. It has no weights on the diametral pairs, and it gives no equilibrium at a single point that lies in a diametral pair, only for whole classes of points joined by diametral pairs. The *pointwise* strict stress has positive weights on every unit pair and on every diametral pair and is in equilibrium at every point (`logs/E-05.md`, Theorem 2). It is stronger, and the class form does not give it. This distinction was found by the referee E-20 and is recorded in `findings.md`. The pointwise form is Lean-checked for a contact-minimal set with $n \ge 3$ points: Theorem 2.6.7 (`lean/PointwiseStress.lean`) derives it from the second-order extension property, and Theorem 2.6.8(iii) (`lean/SkeletonMain.lean`) states it with no further hypothesis.

**Theorem 2.4.3 (counts).** Let $A$ be contact-minimal with $n$ points, $m$ unit pairs and $k$ diametral pairs.
(a) Let $T \subseteq A$ contain a unit pair and, with each of its points, all unit neighbours and all diametral partners of that point. Let $m_T$ be the number of unit pairs in $T$, $\gamma_T$ the number of classes of $T$ under the relation generated by the diametral pairs, and $\kappa_T$ the number of classes under the relation generated by the unit pairs and the diametral pairs. Then $2\gamma_T + 1 \le m_T + 2\kappa_T$. Lean: `unit_pair_count_of_closed`.
(b) $2n + 1 \le m + 2k + 2\kappa_A$. Lean: `unit_pair_count_card`.
(c) $2n + 1 \le m + 4k + 2f$, where $f$ is the number of free points. Lean: `unit_pair_count_free`, `card_contactComponent_le_add`.
(d) $2\lvert S\rvert + 1 \le m + 4k$. Lean: `unit_pair_count_skeleton`.

*Idea of the proof.* (a) Let $V$ be the space of velocity fields on $T$ that are constant on the diametral classes; its dimension is $2\gamma_T$. The functions $a_e$ of the $m_T$ unit pairs are defined on it. A field in the common kernel of the $a_e$ is constant on every unit pair by (★), hence constant on each of the $\kappa_T$ components, so the values at one point of each component give an injective map into a space of dimension $2\kappa_T$. The strict stress is a relation between the $a_e$ with nonzero coefficients. Theorem 2.4.1(b) gives the count. (b) to (d) follow because a diametral pair joins at most two classes, so $\gamma \ge (\text{number of points}) - k$, and because every component that is not a single point contains a diametral pair (Theorem 2.4.4), so there are at most $k$ such components.

**Theorem 2.4.4 (unit pairs and diametral pairs hang together).** Let $A$ be contact-minimal.
(a) A subset of $A$ that contains a unit pair and with each of its points all unit neighbours of that point contains an endpoint of a diametral pair. Lean: `exists_diam_pair_of_unit_closed`.
(b) Every endpoint of a diametral pair has a unit neighbour. Lean: `exists_unit_neighbour_of_diam_pair`. So the skeleton is also the set of points that lie in a unit pair or in a diametral pair, and the free points are the points that lie in neither.
(c) From every point of the skeleton a chain of unit pairs leads to an endpoint of a diametral pair. Lean: `exists_unit_chain_to_diam_pair`.

*Idea of the proof.* (a) If the subset $T$ contained no endpoint of a diametral pair, the field $v_p = p$ on $T$ and $v = 0$ elsewhere (a dilation of $T$) would be constant on diametral pairs and would have $\langle p - q, v_p - v_q\rangle = 1$ on the unit pairs in $T$ and $0$ on the others, against (★). (b) If an endpoint $p$ of a diametral pair $\{p, q\}$ had no unit neighbour, move $p$ alone towards $q$: $v_p = q - p$, $v = 0$ elsewhere. Every diametral pair at $p$ gets shorter to first order, because two diametral partners $q, q'$ of $p$ have $\langle q' - p, q - p\rangle \ge D^2/2 > 0$, and no unit pair is touched. Theorem 2.1.5 would give $v_p = v_q$, that is $q = p$.

**Lean and the statement in words.** The Lean statements count ordered pairs and say "there are $m$ and $d$ with `unitPairs A = 2 * m` and `diamPairs A = 2 * d`". In (c) the Lean statement counts the points with neither a unit neighbour nor a diametral partner; by 2.4.4(b) these are the free points. The classes are quotient types (`DiamClassIn`, `ContactComponentIn`) and are counted with `Nat.card`. The report `logs/E-04.md` notes that parts of these statements need only the fewest unit pairs; the Lean statements assume a contact-minimal set throughout.

### 2.5 Counting lemmas for free points (E-28)

Files `lean/FreePointCounts.lean` (namespace `E99.FreePointCounts`, 99 declarations), `lean/FreePointCountsBridge.lean` (namespace `E99.FreePointCountsBridge`, 19 declarations) and `lean/FreePointCountsRowCount.lean` (namespace `E99.FreePointCountsRowCount`, 17 declarations; in the shared folder since 12:09). README: `lean/README-free-point-counts.md`, rewritten on 30 Nov 2026 (19:34); it now covers all three files. The report `logs/E-28.md` (177,319 bytes) and the archive `logs/E-28-files.zip` (958,967 bytes) are in the shared folder since 19:58 UTC on 30 Nov 2026. The orchestrator kept the result at 20:16 UTC with validity 3 on one computer: 135 declarations in three files, no `sorry`, the three standard axioms; the first file passed the mode `lemmas` of the helper on its join of six files, and the other two passed `audit` on joins that are larger than one file of the site; there is no second computer and no check by the site (`experiments/E-28.json`; section 7, item 2).

**Grade 3 for every declaration, on one computer** (the author's). The README says that no check ran on a second computer or on the site. None of the three files compiles alone; each was checked in a join with the files it uses.

- *The first file* uses the five files of sections 2.1 to 2.4. `oma_local_check.py lemmas` passed on the join of the six files (8,238 lines, 424,718 bytes) at 09:50 to 09:52, with 396 declarations.
- *The second file* joins these counts with the skeleton file of section 2.6. Its join of ten files is larger than 512 KiB, so `lemmas` refuses it and the check is `audit`: the same compile and the same inspection of every declaration for `sorry` and for axioms, without the static rules of the site, among them the size limit. `audit` passed twice: at 10:15 to 10:17 with the `SkeletonEHyp.lean` of 09:45 (615,753 bytes, 579 declarations), and at 10:52 to 10:54 with the `SkeletonEHyp.lean` of 10:48, which is the file in the folder now (656,928 bytes, 606 declarations). `lemmas` passed on the first of these two joins with comments and blank lines removed (520,002 bytes; 10:25 to 10:27).
- *The third file* uses the row count of Theorem 2.6.8 and gives Theorem 2.5.7. Its join of sixteen files (the ten files of Theorem 2.6.8, `UpperBound.lean`, `DensityBound.lean`, `EulerFormula.lean`, the first two files and the file itself; 22,303 lines, 1,125,920 bytes) is more than twice what `lemmas` takes. `audit` passed on it at 12:03 to 12:07 with 1,086 declarations, and at 12:08 to 12:12 on the join of all seventeen files of `lean/` that can be joined (1,195,776 bytes, 1,111 declarations). A last run at 12:45 to 12:50 compiled that join again together with the examples of the README.

The proof of Theorem E (section 2.7) is in no join with these files.

**Definitions.** `skeleton A` is the set of points of $A$ with a unit neighbour in $A$, and `freePoints A` is the set of the other points of $A$. `IsUnitMinimal n A` says that $A$ is a triangle-free minimizer with $n$ points that has the fewest unit pairs among them. Every contact-minimal set is unit-minimal (`IsUnitMinimal.of_isContactMinimal`). The relocation statements below are proved for unit-minimal sets.

**Theorem 2.5.1 (window).** Every minimizer with $n$ points has
$$1 \le n - c\,D^2 \le 4c\,D + 4c .$$
Lean: `window`; for a triangle-free minimizer, `window_of_triangleFreeMinimizer`. Moreover, for every finite set $A$ with $n$ points, $c\,D^2 \le \lvert S\rvert$ holds if and only if $f \le n - c\,D^2$ (`density_skeleton_iff`). These are the two forms of (FP).

*Idea of the proof.* The left inequality is Theorem 2.2.1 and the right one is Theorem 2.3.1, since $c\,(D+2)^2 = c\,D^2 + 4c\,D + 4c$. Neither side is a new result of E-28: in Lean the left inequality is `UpperBound.density_le_card_of_isMinOn` (E-13) and the right one is `DensityBound.card_le_density` (E-18), and `window` joins the two (`lean/README-free-point-counts.md`).

**Remark (the upper side of the window from the literature; not Lean-checked and not refereed, grade 0).** This remark is section C of the literature check of version 1 of this document (`writeup/literature-check.md`; also `research/boundary-terms/README.md`, B3). It is its author's combination of printed theorems. No referee has read it, and no statement of this document uses it. *Statement.* Every set of $n \ge 2$ points with mutual distances at least 1 and diameter $D$ has $n \le c\,D^2 + (\pi/2)\,D + 1$. So every minimizer has $1 \le n - c\,D^2 \le (\pi/2)\,D + 1$. The left side is Theorem 2.2.1 (Lean). The right side is not Lean-checked; it would lower the Lean bound $4c\,D + 4c = 3.6276\,D + 3.6276$ of Theorem 2.5.1 to $1.5708\,D + 1$.

*Written argument (three lines; grade 0 until refereed).* Let $H$ be the convex hull of the set, $A(H)$ its area and $M(H)$ its perimeter, which is twice the length if $H$ is a segment. (1) Oler's inequality: $n \le (2/\sqrt3)\,A(H) + M(H)/2 + 1$. (2) $A(H) \le \pi D^2/4$ by the isodiametric inequality, and $M(H) \le \pi D$, because the perimeter of a convex set is the integral of its width over the directions in $[0, \pi)$ and no width exceeds $D$. (3) $(2/\sqrt3)\cdot(\pi/4) = c$, so $n \le c\,D^2 + (\pi/2)\,D + 1$.

*Sources named by the literature check* (section 6.4). (1) Oler 1961a, Theorem 1; for a hull with interior it is Oler's corollary for Jordan polygons (Oler 1961b) with the boundary of $H$ as the polygon; with a complete elementary proof that covers segments and points: Folkman and Graham 1969, Corollary. (2) Bieberbach 1915 and Rosenthal and Szász 1916, both not read in the workstream. With Wegner's inequality in place of (1) the coefficient $\pi/2$ becomes 1.5586 (`research/packing-density/wegner-1986-boroczky-ruzsa-2007.md`). The same bound is the lower half of Theorem B of `research/asymptotics/bounds.md`.

**Theorem 2.5.2 (hop and relocation).** Let $A$ be a minimizer with $n$ points and diameter $D$, let $p \in A$, and let $x$ be a point of the plane with $1 \le \lvert x - q\rvert \le D$ for every $q \in A \setminus \{p\}$. Write $A' = (A \setminus \{p\}) \cup \{x\}$.
(a) $A'$ is a minimizer with $n$ points and diameter $D$. Lean: `hop_minimizer`; the general form for any set of $n$ points with all distances in $[1, D]$ is `minimizer_of_sep_of_dist_le`.
(b) If $A$ is contact-minimal and $A'$ has no unit triangle, then $A'$ has at least as many unit pairs as $A$, and if it has equally many, it has at least as many diametral pairs. Lean: `relocation`; for a unit-minimal $A$ and the unit pairs alone, `relocation_of_isUnitMinimal`.
(c) If $A$ is unit-minimal and $x$ forms no unit triangle with two points of $A \setminus \{p\}$, then $x$ has at least as many unit neighbours in $A \setminus \{p\}$ as $p$ has in $A$. Lean: `relocation_card_unit_neighbours`.

*Idea of the proof.* (a) is Theorem 2.1.3 applied to $A'$. (b) and (c): $A'$ is then a triangle-free minimizer with $n$ points, so it cannot have fewer contacts than $A$; the unit pairs of $A$ and $A'$ differ only in the pairs at $p$ and at $x$.

**Theorem 2.5.3 (no contact-free position).** Let $A$ be unit-minimal with diameter $D$.
(a) Let $p \in A$ have a unit neighbour. Then there is no point $x$ with $1 < \lvert x - q\rvert \le D$ for all $q \in A \setminus \{p\}$. Equivalently, every point $x$ with $\lvert x - q\rvert \le D$ for all $q \in A \setminus \{p\}$ is within distance 1 of some point of $A \setminus \{p\}$; this holds in particular for every $x$ in the convex hull of $A$. Lean: `not_exists_contact_free_position`, `exists_dist_le_one_of_unit_neighbour`, `exists_dist_le_one_of_mem_convexHull`.
(b) Every point $x$ with $1 \le \lvert x - q\rvert \le D$ for all $q \in A$ is at distance exactly 1 from some point of $A$. Lean: `exists_unit_neighbour_of_vacancy`.
(c) Let $W \subseteq A$ and let $G$ be a finite set with $\lvert W \cup G\rvert = n$ such that every point of $G$ is at distance greater than 1 and at most $D$ from every other point of $W \cup G$. Then no point of $A \setminus W$ has a unit neighbour in $A$. Lean: `no_unit_neighbour_of_strict_repacking`.
(d) Let $P$ be a nonempty set of skeleton points and $G$ a finite set, disjoint from $S \setminus P$, such that every point of $G$ is at distance greater than 1 and at most $D$ from every other point of $(S \setminus P) \cup G$. Then $\lvert G\rvert < f + \lvert P\rvert$. Lean: `card_lt_of_strict_packing`.

In words: a skeleton point cannot be taken out and put back where it touches nothing; and the free points together with any nonempty set $P$ of skeleton points cannot be replaced by as many points that touch nothing. Statement (d) is the Lean form of the principle that the room left by the skeleton holds fewer than $f + \lvert P\rvert$ strictly separated points.

*The range of these statements.* Each of them speaks only about positions within distance $D$ of all the other points. A position that is farther than $D$ from some other point is not excluded; in the words of `logs/E-28.md`, "a place farther away is not excluded, and need not be", since it would raise the diameter. The written form, L4 of `logs/E-16.md`, has the same limit in its definition of the strict free capacity. The report of E-28 asked for this limit in the line of `findings.md` on the lemma, and the version of 21:33 UTC has it (section 7, item 22).

*Idea of the proof.* In each case the new set is 1-separated with $n$ points and diameter at most $D$, hence a minimizer by Theorem 2.1.3. Its unit pairs are unit pairs of $A$, so it is triangle-free, and it has fewer unit pairs than $A$ as soon as a point with a unit neighbour was removed. This contradicts the choice of $A$.

**Theorem 2.5.4 (number of diametral pairs).** A set with minimum distance 1 and diameter $D$ has at most $\pi D$ diametral pairs: $k \le \pi D$. No minimality is assumed. Lean: `card_diam_pairs_le`; for ordered pairs `diamPairs_le_of_hasMinDist1`; in the vocabulary of Theorem E, for every 1-separated set, `E99.FreePointCountsBridge.card_diamPairs_le_of_isSeparated`. Hence a minimizer with $n$ points has $k^2 \le 2\sqrt3\,\pi\,(n-1)$ (`sq_card_diam_pairs_le`).

*Idea of the proof.* Every ordered diametral pair $(p, q)$ gives the vector $p - q$ of length $D$. For two different ordered diametral pairs $(p, q)$ and $(p', q')$,
$$\lvert (p - q) - (p' - q')\rvert^2 = 2D^2 - \lvert p - q'\rvert^2 - \lvert q - p'\rvert^2 + \lvert p - p'\rvert^2 + \lvert q - q'\rvert^2 \ge 1,$$
because $\lvert p - q'\rvert$ and $\lvert q - p'\rvert$ are at most $D$ and one of $\lvert p - p'\rvert$, $\lvert q - q'\rvert$ is at least 1. So the $2k$ vectors are points of the circle of radius $D$ with pairwise distances at least 1. Sorted by their angle, consecutive points differ in angle by at least $1/D$, so $2k \le 2\pi D$.

**Theorem 2.5.5 (face excess of the skeleton).** Let $A$ be contact-minimal with $n \ge 3$ points. The faces are the faces of the unit graph of the skeleton $S$ (section 2.3), the unbounded face included. Let $\kappa$ be the number of components of the graph on $S$ whose edges are the unit pairs and the diametral pairs.
(a) $2\lvert S\rvert + 1 \le m + 2k + 2\kappa$ and $\kappa \le k$. Lean: `skeleton_count_components`, `card_contactComponentIn_skeleton_le`.
(b) $\sum_f (\lvert\partial f\rvert - 4) + 10 \le 4k + 4\kappa \le 8k \le 8\pi D$. Every face has $\lvert\partial f\rvert + 6 \le 8k$, and the number of faces with more than four boundary edges is at most $8k - 10$. Lean: `face_excess_skeleton_of_three_le`, `face_excess_skeleton_le_diam`, `sq_face_excess_skeleton_le`, `card_faces_not_rhombi_le`.
(c) With the connectedness of the skeleton (H6, section 2.6): $\kappa = 1$, $2\lvert S\rvert \le m + 2k + 1$ and $\sum_f (\lvert\partial f\rvert - 4) + 6 \le 4k \le 4\pi D$. Lean: `E99.FreePointCountsBridge.card_contactComponentIn_skeleton`, `face_excess_skeleton_connected`, `face_excess_and_cages_le_diam`. (In `FreePointCounts.lean` itself the same statements have the connectedness as a hypothesis: `face_excess_skeleton_of_connected`.)
(d) **Under the hypothesis** that the skeleton has the row count H8, $2\lvert S\rvert \le m + k + 2$: $\sum_f (\lvert\partial f\rvert - 4) + 4 \le 2k \le 2\pi D$. Lean: `face_excess_skeleton_of_row_count`, `E99.FreePointCountsBridge.face_excess_skeleton_of_rowCount`, and from `IsFirstOrderRigid A` or from `Erdos99.EHyp (skeleton A)`: `E99.FreePointCountsBridge.face_excess_and_cages_of_rigid`, `face_excess_and_cages_of_ehyp`. The row count is not derived in these two files. It is Theorem 2.6.8(i), for $n \ge 3$, and Theorem 2.5.7(i) states (d) without the hypothesis.

*Idea of the proof.* (a) is Theorem 2.4.3(a) for $T = S$, with $\gamma_S \ge \lvert S\rvert - k$. For (b), Theorem 2.3.3(d) for the set $S$, which is 1-separated and triangle-free and has the same unit pairs as $A$, gives $\sum_f(\lvert\partial f\rvert - 4) + 2m + 8 \le 4\lvert S\rvert$, and (a) gives $4\lvert S\rvert \le 2m + 4k + 4\kappa - 2$. The case of one face is treated separately. (c) and (d) are the same computation with the better bound for $4\lvert S\rvert$.

**Theorem 2.5.6 (faces that hold free points).**
(a) Let $X$ be a finite set of the plane, $f$ a bounded face of its unit graph and $x$ a point of $f$ at distance greater than 1 from every point of $X$. Then $\lvert\partial f\rvert \ge 7$. No separation is assumed. Lean: `seven_le_card_unitBdryEdges`, `seven_le_card_unitBdryEdges_of_far_ends`.
(b) Let $A$ have minimum distance 1. A bounded face of the unit graph of the skeleton that contains a free point of $A$ has at least 7 boundary edges. Lean: `seven_le_card_unitBdryEdges_of_freePoint`.
(c) Let $A$ have minimum distance 1 and let $C$ be a set of bounded faces of the unit graph of the skeleton, each of which contains a free point. Then $3\lvert C\rvert \le \sum_f(\lvert\partial f\rvert - 4)$. Hence, if $A$ is contact-minimal with $n \ge 3$ points, $3\lvert C\rvert + 10 \le 4k + 4\kappa \le 8k \le 8\pi D$; with H6, $3\lvert C\rvert + 6 \le 4k \le 4\pi D$; under the hypothesis H8, $3\lvert C\rvert + 4 \le 2k \le 2\pi D$ (without the hypothesis: Theorem 2.5.7(i)). Lean: `three_mul_card_cages_le`, `card_cages_le`, `card_cages_le_diam`; `E99.FreePointCountsBridge.card_cages_le_connected`, `face_excess_and_cages_le_diam`, `card_cages_le_of_rowCount`.

*Idea of the proof.* (a) Every ray from $x$ leaves the bounded face through a boundary edge. A unit segment whose two ends are at distance greater than 1 from $x$ is seen from $x$ under an angle of less than 60°. So the directions of the rays that leave through one edge form a closed set of directions of angular width less than 60°, and six such sets together with finitely many directions do not cover the circle. (b) A free point is at distance greater than 1 from every point of the skeleton. (c) Each face of $C$ contributes at least 3 to the face excess.

**Theorem 2.5.7 (the counts with the row count; H1 to H8 for the skeleton as a bound for the free points).** File `lean/FreePointCountsRowCount.lean`, namespace `E99.FreePointCountsRowCount`. *Grade 3 by `oma_local_check.py audit` on joins of sixteen and of seventeen files, on one computer (`lean/README-free-point-counts.md`; see the head of this section); statement (iv) is an implication with Theorem E as its hypothesis.* Let $A$ be contact-minimal with $n$ points, diameter $D$, skeleton $S$ and $f$ free points; $m$ and $k$ are the numbers of unit pairs and of diametral pairs of $A$.

(i) *The counts of Theorems 2.5.5(d) and 2.5.6(c) without a hypothesis.* Let $n \ge 3$. Then $2\lvert S\rvert \le m + k + 2 \le m + \pi D + 2$. The faces of the unit graph of $S$, the unbounded face included, have $\sum_f(\lvert\partial f\rvert - 4) + 4 \le 2k \le 2\pi D$. A set $C$ of bounded faces of that graph, each of which contains a free point of $A$, has $3\lvert C\rvert + 4 \le 2k \le 2\pi D$. Lean: `two_mul_card_skeleton_le`, `two_mul_card_skeleton_le_diam`, `face_excess_skeleton`, `card_cages_le`, `face_excess_and_cages_le_diam`. (In Lean $\lvert\partial f\rvert - 4$ is the subtraction of natural numbers, which is 0 for a face with fewer than four boundary edges.)

(ii) *The inequality of (FP) for $A$ is H1 to H8 for the skeleton.* Let $n \ge 3$. Then $S$ has H1 to H8 if and only if $f \le n - c\,D^2$. Lean, letter for letter:

```lean
theorem skeleton_ehyp_iff_card_freePoints_le {n : ℕ} {A : Finset ℝ²}
    (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    Erdos99.EHyp (Skeleton.skeleton A) ↔
      ((Skeleton.freePoints A).card : ℝ) ≤
        (n : ℝ) - π / (2 * √3) * diam (A : Set ℝ²) ^ 2
```

Two consequences: if $f \le 1$, then $S$ has H1 to H8 (`skeleton_ehyp_of_card_freePoints_le_one`); and if $S$ has H1 to H8, then $f \le 4c\,D + 4c$ (`card_freePoints_le_of_skeleton_ehyp`).

(iii) *The same with a loss.* For every $n$ and every real number $\varepsilon$: the inequality $(1 - \varepsilon)\,c\,(\operatorname{diam} S)^2 \le \lvert S\rvert$ holds if and only if $f \le n - c\,D^2 + \varepsilon\,c\,D^2$ (`weak_density_skeleton_iff`). It holds if $f \le 1 + \varepsilon\,c\,D^2$ (`weak_density_skeleton_of_card_freePoints_le`). If it holds, then $f \le \varepsilon\,c\,D^2 + 4c\,D + 4c$ (`card_freePoints_le_of_weak_density_skeleton`). *For a loss $K\,D$, the form of (FP19), no declaration is published.* The README has it as an example that was compiled in the last run: for a contact-minimal set $A$ and every real number $K$, the inequality $c\,(\operatorname{diam} S)^2 \le \lvert S\rvert + K\,\operatorname{diam} S$ holds if and only if $f + c\,D^2 \le n + K\,D$. The proof is $\operatorname{diam} S = D$ and $\lvert S\rvert + f = n$. So for a contact-minimal set the inequality of (FP19) says that the skeleton has the density H3 up to a deficit of $19\,D$ points.

(iv) *What the statement of Theorem E gives for the free points.* **Suppose** that there is $N_0$ such that no finite set of the plane with at least $N_0$ points has H1 to H8. This is the proposition `Erdos99.TheoremE` of section 2.7, and it is a hypothesis here. Then there is $N$ such that every contact-minimal set with $n \ge N$ points has $f > n - c\,D^2$, and therefore $f \ge 2$. Lean, letter for letter:

```lean
theorem lt_card_freePoints_of_theoremE (hE : Erdos99.TheoremE) :
    ∃ N : ℕ, ∀ (n : ℕ) (A : Finset ℝ²), IsContactMinimal n A → N ≤ n →
      (n : ℝ) - π / (2 * √3) * diam (A : Set ℝ²) ^ 2 <
        ((Skeleton.freePoints A).card : ℝ)

theorem two_le_card_freePoints_of_theoremE (hE : Erdos99.TheoremE) :
    ∃ N : ℕ, ∀ (n : ℕ) (A : Finset ℝ²), IsContactMinimal n A → N ≤ n →
      2 ≤ (Skeleton.freePoints A).card
```

The proof takes $N = 2N_0 + 8$. For one set and without a hypothesis on Theorem E: if $n \ge 3$ and $S$ does not have H1 to H8, then $f > n - c\,D^2$ (`lt_card_freePoints_of_not_skeleton_ehyp`).

In the Lean text `IsContactMinimal` is `E99.ContactMinimal.IsContactMinimal`, `Skeleton.skeleton` and `Skeleton.freePoints` are the definitions of `lean/SkeletonEHyp.lean`, and `diam` is the diameter of Mathlib (`Metric.diam`).

*Idea of the proof.* (i) is Theorem 2.5.5(d) and Theorem 2.5.6(c) with the row count supplied by Theorem 2.6.8(i). The skeleton carries every unit pair and every diametral pair of $A$, so the two counts of $S$ are those of $A$; and $k \le \pi D$ is Theorem 2.5.4. (ii) is Theorem 2.6.8(ii), rewritten with $\operatorname{diam} S = D$ and $\lvert S\rvert + f = n$. Its two consequences use the two ends of the window (Theorem 2.5.1). (iii) is the same rewriting. (iv) Let $n \ge 2N_0 + 8$. If $\lvert S\rvert \ge N_0$, then $S$ does not have H1 to H8, and (ii) gives $f > n - c\,D^2$. If $\lvert S\rvert < N_0$, then $f > n - N_0$, and it is enough to see that $N_0 < c\,D^2$. The upper end of the window is $n \le c\,D^2 + 4c\,D + 4c$. With $4c\,D \le c^2 D^2 + 4$ and $c < 1$ it gives $n < 2c\,D^2 + 8$, and then $2N_0 + 8 \le n$ gives $N_0 < c\,D^2$. The statement $f \ge 2$ follows with the lower end of the window, $1 \le n - c\,D^2$.

**Theorem E is a hypothesis of (iv), not a part of this file.** Its proof (`Erdos99.theoremE`, section 2.7) is a chain of files that is not in the join of sixteen files. So the conclusion of (iv) without the hypothesis is not a compiled statement. The header of the file puts (iv) in these words: Theorem E and (FP) cannot both hold for a contact-minimal set with many points. The README contains three examples on this, compiled in the last run; they add no declaration to any file, and the README says that they are not a published reduction theorem. The first: if the proposition `Erdos99.TheoremE` holds and (FP) holds for all large contact-minimal sets, then the target holds (the target is written `type_of% @Erdos99.erdos_99`). The second: the same with "at most one free point" in the place of (FP). The third: the converse of the second, which needs no Theorem E. Section 4.2 says what follows for the reduction theorem.

**What these counts say about (FP), and what they do not say.** The free points of a contact-minimal set with $n \ge 3$ points lie in the unbounded face of the skeleton's unit graph or in bounded faces with at least 7 boundary edges, and there are at most $(2\pi D - 4)/3$ such bounded faces (Theorem 2.5.7(i); at most $(4\pi D - 6)/3$ by Theorem 2.5.6(c) with H6 alone). The Lean files contain no bound for the number of free points inside one face, and none for the unbounded face. That is where (FP) is open (section 5).

**Lean and the statement in words.** The Lean statements give the faces as a finite set `F` with `(F : Set (Set ℝ²)) = EulerFormula.unitFaces (skeleton A)`. In `FreePointCounts.lean` the number of diametral pairs appears as "there is `d` with `diamPairs A = 2 * d`"; in the bridge file it is `(Erdos99.diamPairs A).card`. `lean/FreePointCounts.lean` and `lean/SkeletonEHyp.lean` each define `skeleton` and `freePoints`; the bridge file shows that the definitions agree (`skeleton_eq`, `freePoints_eq`), that the unit pairs of `EulerFormula.lean` and of `Interface.lean` agree (`unitEdges_eq`), and that the ordered count of `ContactMinimal.lean` is twice the unordered count of `Interface.lean` for a set of positive diameter (`diamPairs_eq_two_mul_card`). The labels L2.1 and L4.1 to L4.5 in the file refer to `logs/E-16.md`, and "Theorem S" to `logs/E-06.md`; those reports are written proofs, the Lean statements here are checked on their own. The third file states its theorems with `(Erdos99.diamPairs A).card` and with `skeleton` and `freePoints` of `lean/SkeletonEHyp.lean`.

### 2.6 The skeleton has the hypotheses of Theorem E, except H3 (E-27, E-39)

Seven files. `lean/SkeletonEHyp.lean` (namespace `E99.Skeleton`) and `lean/SkeletonRelease.lean` (namespace `E99.Release`, 72 declarations) give Theorems 2.6.1 to 2.6.5; `SkeletonEHyp.lean` compiles after `lean/TheoremE/Interface.lean`, `ContactMinimal.lean`, `StrictStress.lean` and `SkeletonRelease.lean`. `lean/SkeletonSecondOrderA.lean` and `lean/SkeletonSecondOrderB.lean` (namespace `E99.SecondOrder`) hold two theorems of N. Stewart, and `lean/SkeletonGlue.lean` (namespace `E99.SkeletonGlue`) applies them to a contact-minimal set (Theorem 2.6.6). `lean/PointwiseStress.lean` (namespace `E99.PointwiseStress`) is the work of E-39 and gives Theorem 2.6.7; its README is `lean/README-pointwise-stress.md`. `lean/SkeletonMain.lean` (namespace `E99.SkeletonMain`) combines the files and gives Theorem 2.6.8, which is the result of this section. All files except `PointwiseStress.lean` are the work of E-27; their README is `lean/README-skeleton.md` (final status of 30 Nov 2026, 19:35 UTC; the files and every check are of 29 Nov). The reports are `logs/E-27.md` (final, 30 Nov 2026, 19:41 UTC) and `logs/E-39.md` (29 Nov 2026, 12:07 UTC). The record `experiments/E-27.json` has the decision of the orchestrator of 30 Nov 2026, 19:42 UTC: kept, validity 3 on one computer.

**The check of `SkeletonEHyp.lean`.** `lean/README-skeleton.md` records it for version 7 of `SkeletonEHyp.lean`, which is in the shared folder since 10:48: 2,354 lines, 124,284 bytes, 97 declarations, sha256 beginning `bb2da7d59bebfeb8`. `oma_local_check.py lemmas` passed on the join of the five files (5,985 lines, 306,673 bytes, 263 declarations, no `sorry`) at 10:44 to 10:47, on **one computer** (the author's). This gives grade 3 for each of the 97 declarations. An earlier version with 70 declarations had passed the same check at 09:42 to 09:45; it had Theorems 2.6.1 to 2.6.4 below and not Theorem 2.6.5. All Lean text of this file that is quoted in this section was read from version 7. The checks of the other files are stated with Theorems 2.6.6 to 2.6.8.

The hypotheses H1 to H8 are the nine fields of the structure `Erdos99.EHyp X` of `lean/TheoremE/Interface.lean`, quoted in section 2.7. Here $X$ is the skeleton $S$ of a contact-minimal set $A$ with $n$ points, $D$ is the diameter of $A$, and $m$, $k$ are the numbers of unit and diametral pairs.

**Theorem 2.6.1 (the skeleton and its contacts).** Let $A$ be contact-minimal. Then $S$ is the set of points of $A$ that lie in a unit pair or in a diametral pair (`skeleton_eq_filter_contact`); $\operatorname{diam} S = D$ (`diam_skeleton`, `ehyp_diam_skeleton`); $S$ has the same unit pairs and the same diametral pairs as $A$ (`unitEdges_skeleton`, `diamPairs_edges_skeleton`); and the hull vertices of $S$ are exactly the endpoints of the diametral pairs of $A$ (`mem_hullVertices_skeleton_iff`).

**Theorem 2.6.2 (H1, H2, H4, H5, H6, H7).** Let $A$ be contact-minimal with $n$ points.

| Hypothesis | Statement for the skeleton $S$ | Lean | Needs |
|---|---|---|---|
| H1 | $S$ is 1-separated. | `skeleton_isSeparated` | a triangle-free minimizer |
| H2 | $S$ has no unit triangle. | `skeleton_noUnitTriangle` | a triangle-free minimizer |
| H4, first half | $S$ is not contained in a line. | `skeleton_not_collinear` | $n \ge 3$ |
| H4, second half | Every point of $S$ on the boundary of the convex hull of $S$ is at distance $D$ from some point of $S$. | `skeleton_boundary` | |
| H5 | If $x \in S$ is not a hull vertex of $S$, then for every $\nu \ne 0$ some unit neighbour $y$ of $x$ has $\langle y - x, \nu\rangle > 0$. | `skeleton_fan` | |
| H6 | The unit graph of $S$ is connected. | `skeleton_connected` | |
| H7 | If $b < \lvert S\rvert$, then $2(\lvert S\rvert - b) + 1 + m_{hh} \le m$, where $b$ is the number of hull vertices of $S$ and $m_{hh}$ the number of unit pairs between two hull vertices. | `skeleton_pinnedCount` | |

For $n = 2$ the first half of H4 is false: the set is one unit pair. The written sources assume $n \ge 4$ (`logs/E-05.md`, section 2); the Lean statements need $n \ge 3$ only where the table says so.

*Idea of the proofs* (after `lean/README-skeleton.md`).
- H1 and H2 pass from $A$ to its subset $S$.
- H4, second half: a point $x$ of $S$ on the boundary of the hull lies on a supporting line of $S$. If $x$ were in no diametral pair, Theorem 2.1.6(b) would give a unit neighbour strictly beyond the line, and that neighbour is in $S$. So $x$ has a diametral partner, which is in $S$.
- H5: the endpoints of diametral pairs are hull vertices, so a point of $S$ that is not a hull vertex is in no diametral pair, and Theorem 2.1.6(b) applies.
- H4, first half: on a line every point of $S$ would be an endpoint of a diametral pair, by the argument for the second half with a normal vector of the line. A unit pair $\{p, q\}$ and a diametral partner $y$ of $p$ are three distinct points because $D > 1$ for $n \ge 3$; one of them lies strictly between the other two, and then its distance to its own partner is less than $D$.
- H6: suppose the unit graph of $S$ is not connected. A lemma of Stewart's development (the *release direction*, `exists_release`, carried to the plane from `SkeletonRelease.lean`) gives a proper nonempty subset $T$ of $S$ that contains all unit neighbours of its points, and a direction $c \ne 0$ with $\langle p - q, c\rangle < 0$ for all hull vertices $p \in T$, $q \in S \setminus T$. The velocity field $c$ on $T$ and $0$ elsewhere satisfies the hypotheses of Theorem 2.1.5, so no diametral pair joins $T$ and $S \setminus T$. Both sets contain all unit neighbours of their points, so each contains a diametral pair (Theorem 2.4.4(a)), and the four endpoints are hull vertices. Two diametral pairs cannot be separated by $c$ in this way (`no_separated_diameters`; in the written proof this is the fact that two diametral segments intersect).
- H7: consider the velocity fields on the points of $S$ that are not hull vertices, extended by 0, and as rows the unit pairs with an endpoint that is not a hull vertex. A field for which all rows are $\ge 0$ is zero (`pinned_locking`: by Theorem 2.1.5 it is constant along unit pairs, the unit graph of $S$ is connected, and the field is 0 at an endpoint of a diametral pair). Stiemke's lemma gives a positive relation between the rows and Theorem 2.4.1(b) gives the count.

**Theorem 2.6.3 (H8 from first-order rigidity).** Let $A$ be contact-minimal and first-order rigid in the sense of (R), section 9.1 (`IsFirstOrderRigid A`). Then the skeleton has the row count H8:
$$2\,\lvert S\rvert \le m + k + 2 .$$
Lean: `skeleton_rowCount_of_rigid`. The hypothesis `IsFirstOrderRigid A` follows if every velocity field $v$ with $\langle p - q, v_p - v_q\rangle = 0$ on all unit and diametral pairs has the form $v_x = W x + w$ on $S$ with a skew-symmetric linear map $W$ and a vector $w$; this is the form of `logs/E-05.md`, Theorem 4(d). Lean: `isFirstOrderRigid_of_trivial`.

*Idea of the proof.* Take the velocity fields on $S$, a space of dimension $2\lvert S\rvert$, and as rows the functions $a_e$ of the $m$ unit pairs and the functions $-a_e$ of the $k$ diametral pairs. No field makes all rows positive: by Theorem 2.1.5 it would be constant on every unit pair, and the row of that pair would be 0. By Gordan's alternative (`gordan`) some combination of the rows with coefficients $\ge 0$ of sum 1 is zero. Fix a unit pair $\{p_0, q_0\}$ and map a field to its value at $p_0$ and one coordinate of its value at $q_0$, three numbers in all. A field in the kernel of all rows and of this map vanishes at $p_0$ and $q_0$, hence on $S$ by the rigidity hypothesis. Theorem 2.4.1(b) gives $2\lvert S\rvert + 1 \le 3 + m + k$. The proof needs no stress as an extra hypothesis.

**Theorem 2.6.4 (all hypotheses but one).** Lean, letter for letter:

```lean
theorem skeleton_ehyp {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hrow : 2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2) :
    Erdos99.EHyp (skeleton A)

theorem skeleton_ehyp_of_rigid {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hrigid : IsFirstOrderRigid A) : Erdos99.EHyp (skeleton A)
```

In words: let $A$ be contact-minimal with $n \ge 3$ points. If $c\,D^2 \le \lvert S\rvert$ (this is H3 for $S$, the statement of (FP) for $A$) and $A$ is first-order rigid (the statement of (R) for $A$), then $S$ has all of H1 to H8. **Neither hypothesis is derived in this file.** The first is open. For the second, no Lean file derives `IsFirstOrderRigid A`; Theorems 2.6.5 to 2.6.8 reach the row count without it.

**Theorem 2.6.5 (H8 from a pointwise stress).** *Grade 3 as an implication (the check above, one computer). None of the three hypotheses is derived in `SkeletonEHyp.lean`; Theorems 2.6.6 to 2.6.8 derive them for $n \ge 3$.* Let $A$ be contact-minimal with diameter $D$. Suppose the following three statements hold for $A$.

- (a) `HasPointwiseStress A`: there are functions $\lambda, \mu$ of two points of the plane with values $\ge 0$, symmetric, with $\lambda(x, y) = 0$ unless $\lvert x - y\rvert = 1$ and $\mu(x, y) = 0$ unless $\lvert x - y\rvert = D$, with $\lambda(x, y) > 0$ for every unit pair and $\mu(x, y) > 0$ for every diametral pair $\{x, y\}$ of $A$, such that for every $x \in A$
$$\sum_{y \in A} \lambda(x, y)\,(x - y) = \sum_{y \in A} \mu(x, y)\,(x - y).$$
- (b) `StressSign A`: for all $\lambda, \mu$ as in (a), without the two strict inequalities, and for every $z : \mathbb R^2 \to \mathbb R^2$,
$$\sum_{x, y \in A} \mu(x, y)\,\lvert z_x - z_y\rvert^2 \le \sum_{x, y \in A} \lambda(x, y)\,\lvert z_x - z_y\rvert^2 .$$
- (c) `SecondOrderExtension A`: for every $v : \mathbb R^2 \to \mathbb R^2$ with $\langle x - y, v_x - v_y\rangle \ge 0$ on the unit pairs and $\le 0$ on the diametral pairs of $A$ there are $M$ and $\delta > 0$ such that for every $t \in (0, \delta)$ some $z : \mathbb R^2 \to \mathbb R^2$ has $\lvert z_x - t\,v_x\rvert \le M t^2$ for all $x \in A$, $\lvert (x + z_x) - (y + z_y)\rvert \ge 1$ for every unit pair and $\lvert (x + z_x) - (y + z_y)\rvert \le D$ for every diametral pair $\{x, y\}$ of $A$.

Then $2\lvert S\rvert \le m + k + 2$. Lean: `skeleton_rowCount_of_stress`. If moreover $n \ge 3$ and $c\,D^2 \le \lvert S\rvert$, then $S$ has H1 to H8: `skeleton_ehyp_of_stress`. Of the two strict inequalities of (a) the proof uses only $\lambda > 0$ on the unit pairs (`skeleton_rowCount_of_stress_aux`).

*Idea of the proof* (read from the Lean text). Put $\omega = \lambda - \mu$ and $Q(z, w) = \sum_{x, y \in A}\omega(x, y)\,\langle z_x - z_y,\, w_x - w_y\rangle$. By (b), $Q(z, z) \ge 0$ for every $z$.

1. (`stressForm_self_eq_zero`) Let $z$ be a small displacement that keeps the unit pairs at distance $\ge 1$ and the diametral pairs at distance $\le D$. By the locking principle (below) it keeps the length of each of these pairs, so $2\langle x - y, z_x - z_y\rangle + \lvert z_x - z_y\rvert^2 = 0$ on each. Multiply by $\omega$ and add: the first terms cancel because $\omega$ is in equilibrium (`sum_stress_inner_eq_zero`), and $Q(z, z) = 0$ remains.
2. (`stressForm_flex_eq_zero`) Let $v$ be a flex (`IsFlex A v`, section 9.1). By (c) there are displacements $z = t\,v + O(t^2)$ as in step 1 for all small $t > 0$, so $Q(v, v) = 0$. A form that is $\ge 0$ and vanishes at $v$ has $v$ in its radical: $Q(v, w) = 0$ for every $w$.
3. Take $w = J u$, where $J$ is the rotation by a right angle and $u$ is any field. On a unit or diametral pair $\{p, q\}$ the vector $v_p - v_q$ is orthogonal to $p - q$, and so $\langle v_p - v_q,\, J(u_p - u_q)\rangle = -\tau_{pq}(v)\,\langle p - q,\, u_p - u_q\rangle / \lvert p - q\rvert^2$ with $\tau_{pq}(v) = \langle p - q,\, J(v_p - v_q)\rangle$. So step 2 turns every flex $v$ into a linear relation between the $m + k$ rows $a_{pq}(u) = \langle p - q, u_p - u_q\rangle$, with the coefficient $-\lambda_{pq}\,\tau_{pq}(v)$ on a unit pair and $\mu_{pq}\,\tau_{pq}(v)/D^2$ on a diametral pair.
4. If all these coefficients vanish, then $\tau_{pq}(v) = 0$ on every unit pair because $\lambda_{pq} > 0$; together with $\langle p - q, v_p - v_q\rangle = 0$ this gives $v_p = v_q$. The unit graph of $S$ is connected (H6), so $v$ is constant on $S$. Hence a flex with all coefficients zero that vanishes at one point of $S$ is zero on $S$.
5. (`finrank_le_of_stress_map`) So the flexes that vanish at a fixed point of $S$ are mapped injectively into the space of relations between the rows, and a count of dimensions gives $2\lvert S\rvert \le 2 + (m + k)$.

In the terms of section 9.1 the theorem shows $s \ge \varphi + 1$. It does not show $\varphi = 0$, and it uses neither Izmestiev's theorem nor the hypothesis `IsFirstOrderRigid A`.

**Further statements of the file.**
- *Locking* (`locking`, `locking_addendum`; Theorem 1 of `logs/E-05.md`). Let $A$ be contact-minimal and let $\delta > 0$ be such that every distance in $A$ other than 1 is at least $1 + \delta$ and every distance other than $D$ is at most $D - \delta$. For a map $g$ that moves every point of $A$ by less than $\delta/4$: the image is 1-separated with all distances at most $D$ if and only if $g$ keeps the length of every unit pair and of every diametral pair. In that case the image is again contact-minimal with the same unit pairs and diametral pairs.
- *No straight points* (`not_straight`; Lemma 5 of `logs/E-05.md`). Let $A$ be contact-minimal with $n \ge 3$ points and $p \in S$. Then the directions from $p$ to its unit neighbours and the directions from its diametral partners to $p$ do not all lie on one line.

**Credit.** Every declaration of `lean/SkeletonRelease.lean` is N. Stewart's: the 72 declarations on which his theorem `exists_release_C` (`Erdos99Proof/Core03.lean`, line 1194) depends, copied from `Core01.lean`, `Core02.lean` and `Core03.lean` with the namespaces renamed and no statement or proof changed (`lean/README-skeleton.md`). The file was checked alone at 09:29 to 09:31. The proofs of H6 and H7 follow C5 and C7 of `logs/E-02.md`.

**Stewart's two theorems as files of the workstream** (since 10:44; grade 3, one computer). `lean/SkeletonSecondOrderA.lean` (4,303 lines) and `lean/SkeletonSecondOrderB.lean` (4,156 lines), namespace `E99.SecondOrder`. Every declaration is N. Stewart's: 395 declarations copied from his files `Core01.lean` (134) and `Core02.lean` (261) at commit `d2bab08`. They are the 391 declarations on which the proof of his theorem `secondOrder_extension` (`Core02.lean`, line 6001) depends, among them `stress_sign` (`Core02.lean`, line 5616), and four lemmas proved by `rfl`. They were copied with the namespace renamed, the visibility keywords removed and the text divided into two files; the headers say "No statement and no proof was changed." The check, as `lean/README-skeleton.md` records it: the two files joined, with 8,467 lines and 412,154 bytes, passed `oma_local_check.py lemmas` alone at 10:26 to 10:31, with 426 constants and no `sorry`, on the author's computer. Two runs before it had failed; the README attributes both failures to faults of the cut and not of Stewart's text. The two files need only Mathlib. The README reports that a text search finds in them none of the names of the finite-multiplicity hypothesis of Stewart's development (`numOptimalClasses`, `IsOptimal`, `minDiam` and four others). In Stewart's vocabulary `E99.SecondOrder.stress_sign` is statement (b) and `E99.SecondOrder.secondOrder_extension` is statement (c) of Theorem 2.6.5, for every finite set that is 1-separated and not contained in a line. The file `lean/SkeletonGlue.lean` applies the two theorems to a contact-minimal set (Theorem 2.6.6). The report `logs/E-39.md` (section 6) read the two statements against Stewart's source and confirms that they assume of the set only that it is 1-separated and not contained in a line: no minimality, no absence of unit triangles and no finite-multiplicity hypothesis. It adds two remarks. The separation is necessary for `stress_sign`: for the six corners of a regular hexagon with circumradius $1/\sqrt3$, which are not 1-separated, the inequality fails (a computation with a saved script and a hand computation; grade 1). And according to the report the inequality also holds for a set on a line (a hand computation, grade 0); it concludes that the bound $n \ge 3$ of Theorem 2.6.6(ii) is a condition of the proof and not of the statement.

**Theorem 2.6.6 (the stress sign and the second-order extension; H8 from a stress alone).** File `lean/SkeletonGlue.lean`, namespace `E99.SkeletonGlue`, 13 declarations. *Grade 3, by the two compiles of Theorem 2.6.8 on one computer (see "The check" below).*

(i) Let $A$ be a finite set of the plane that is 1-separated and not contained in a line. Then (b) and (c) of Theorem 2.6.5 hold for $A$. Lean: `stressSign_of_separated`, `secondOrderExtension_of_separated`.

(ii) Let $A$ be contact-minimal with $n \ge 3$ points. Then (b) and (c) hold for $A$. Lean, letter for letter:

```lean
theorem stressSign {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    StressSign A

theorem secondOrderExtension {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    SecondOrderExtension A
```

(iii) Let $A$ be contact-minimal with $n \ge 3$ points, and suppose that $A$ has weights $\lambda, \mu$ with all properties of (a) except the positivity of $\mu$ on the diametral pairs (`HasUnitPositiveStress A`). Then $2\lvert S\rvert \le m + k + 2$. Lean: `skeleton_rowCount_of_unitPositiveStress`; from (a) itself, `skeleton_rowCount_of_pointwiseStress`. If moreover $c\,D^2 \le \lvert S\rvert$, then $S$ has H1 to H8: `skeleton_ehyp_of_unitPositiveStress`, `skeleton_ehyp_of_pointwiseStress`. **The stress is a hypothesis of (iii); this file does not derive it.**

*Idea of the proof.* (i) is Stewart's two theorems: the definitions `StressSign` and `SecondOrderExtension` are the conclusions of his theorems with his hypotheses on $\lambda$, $\mu$ and $v$ as premises, and his diameter is the diameter used here (`diam_eq`, proved by `rfl`). (ii) A contact-minimal set is 1-separated by its definition (`separated`), and with $n \ge 3$ it is not contained in a line because its skeleton is not (`not_collinear`, from the first half of H4 in Theorem 2.6.2). (iii) is Theorem 2.6.5 with (b) and (c) supplied by (ii); it calls `E99.Skeleton.skeleton_rowCount_of_stress_aux`, which does not ask for $\mu > 0$.

*The check* (`lean/README-skeleton.md`). The file needs the five files of the check of `SkeletonEHyp.lean` and Stewart's two files. It was compiled as the eighth module of the chain of ten modules that is described after Theorem 2.6.8, and again as a part of the joined file of the second check described there; the first eight modules were compiled at 10:51 to 11:16 on 29 Nov 2026. A first audit, over these eight modules at 11:16 to 11:22, visited 702 declarations and found no `sorry`, no declared axiom and no axiom used other than `propext`, `Classical.choice`, `Quot.sound`. The audit over all ten modules at 11:33 to 11:36 repeated this. A first compile of the file had failed with 13 errors of one kind, a missing `open` line; one line was changed. All of this ran on **one computer**, and it is **not a check by `oma_local_check.py lemmas` or by the site's checker**. The file in the shared folder has 8,532 bytes and a sha256 beginning `14b05dc9c71fbee8`, as the README records.

**Theorem 2.6.7 (first-order locking and the pointwise strict stress).** File `lean/PointwiseStress.lean`, namespace `E99.PointwiseStress`, 19 declarations (the 4 statements below and 15 helpers). *Grade 3 as an implication: (c) is a hypothesis of every statement of the file, and (b) of the last two.* Let $A$ be contact-minimal with diameter $D$, and suppose that (c) of Theorem 2.6.5 holds for $A$ (`SecondOrderExtension A`).

(i) *First-order locking.* If a field $v$ has $\langle x - y, v_x - v_y\rangle \ge 0$ on every unit pair and $\le 0$ on every diametral pair of $A$, then all these products are zero (`IsFlex A v`). Lean: `isFlex_of_admissible`.

(ii) *The pointwise strict stress.* (a) of Theorem 2.6.5 holds for $A$, with both strict inequalities. No bound on $n$ is needed. Lean, letter for letter:

```lean
theorem hasPointwiseStress {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hext : SecondOrderExtension A) : HasPointwiseStress A
```

(iii) If moreover (b) holds for $A$, then $2\lvert S\rvert \le m + k + 2$. If in addition $n \ge 3$ and $c\,D^2 \le \lvert S\rvert$, then $S$ has H1 to H8. Lean, letter for letter:

```lean
theorem skeleton_rowCount_of_sign {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hsign : StressSign A) (hext : SecondOrderExtension A) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2

theorem skeleton_ehyp_of_sign {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ))
    (hsign : StressSign A) (hext : SecondOrderExtension A) :
    Erdos99.EHyp (skeleton A)
```

**(b) and (c) are hypotheses here; this file does not derive them.** Statements (i) and (ii) are the two forms of Theorem 2 of `logs/E-05.md`, and (ii) is C9 of `logs/E-02.md` (sections 3.1 and 3.2).

*Idea of the proof* (after `lean/README-pointwise-stress.md` and the Lean text).

- (i) By (c) there are, for all small $t > 0$, displacements $z$ with $\lvert z_x - t\,v_x\rvert \le M t^2$ that keep the unit pairs at distance $\ge 1$ and the diametral pairs at distance $\le D$. For small $t$ they move every point by less than a quarter of a gap of $A$, so by the locking principle (`E99.Skeleton.locking`, stated above under "Further statements of the file") they keep the length of every unit pair and of every diametral pair. For such a pair $\{p, q\}$ this says $2\langle p - q, z_p - z_q\rangle + \lvert z_p - z_q\rvert^2 = 0$. With the bound on $z - t\,v$ this gives $\lvert\langle p - q, v_p - v_q\rangle\rvert \le C\,t$ for all small $t$, so the product is zero.
- (ii) Take as rows the functions $v \mapsto \langle x - y, v_x - v_y\rangle$ for the unit pairs and $v \mapsto -\langle x - y, v_x - v_y\rangle$ for the diametral pairs. By (i) a field for which all rows are $\ge 0$ has all rows zero. This is the hypothesis of Stiemke's lemma (Theorem 2.4.1(a), `E99.StrictStress.stiemke_pointwise`), which gives a relation between the rows with all coefficients positive. The coefficients are made symmetric. The relation then says that the forces of the weights on the unit pairs and the forces of the weights on the diametral pairs do the same work on every field. Applied to the field whose value at each point is the difference of the two forces at that point, it shows that this difference is zero at every point of $A$.
- (iii) is Theorem 2.6.5 with (a) supplied by (ii).

*The check* (`lean/README-pointwise-stress.md`, version of 12:07; `logs/E-39.md`, section 5). The file needs the five files of the check of `SkeletonEHyp.lean` and does not need Stewart's files. `oma_local_check.py lemmas` passed on the join of the six files (329,027 bytes, 282 declarations, no `sorry`, three standard axioms, 163 seconds) at 11:20 on 29 Nov 2026, on the computer of E-39. The README lists the sizes and the sha256 of the six files; for `SkeletonEHyp.lean` they are those of version 7. The file in the shared folder has 22,350 bytes and a sha256 beginning `4532c6f52250`, as the README records. The same file was compiled a second time, on the computer of E-27, as the ninth module of the chain of Theorem 2.6.8 (11:30 to 11:32) and as a part of the joined file of its second check. The report notes that the second-check procedure of the workstream, a run on another computer by the second-check agent, was not applied to the `lemmas` run.

**Theorem 2.6.8 (H8 with no further hypothesis; the skeleton has H1 to H8 if and only if it has H3).** File `lean/SkeletonMain.lean`, namespace `E99.SkeletonMain`, 5 declarations (E-27; in the shared folder since 11:37 on 29 Nov 2026). *Grade 3, by two compiles of the ten files that it needs, on one computer (see "The check" below). The ten files together are over the size limit of the site's checker.* Let $A$ be contact-minimal with $n \ge 3$ points, with diameter $D$ and skeleton $S$.

(i) *The row count.* $2\lvert S\rvert \le m + k + 2$. This is H8 for $S$. Lean, letter for letter:

```lean
theorem skeleton_rowCount {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A) (hn : 3 ≤ n) :
    2 * (skeleton A).card ≤
      (Erdos99.unitEdges (skeleton A)).card + (Erdos99.diamPairs (skeleton A)).card + 2
```

(ii) *All hypotheses of Theorem E, given H3.* If $c\,(\operatorname{diam} S)^2 \le \lvert S\rvert$, then $S$ has H1 to H8. The converse holds because H3 is one of the eight. So $S$ has H1 to H8 if and only if $c\,(\operatorname{diam} S)^2 \le \lvert S\rvert$. Lean, letter for letter:

```lean
theorem skeleton_ehyp_of_density {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n)
    (hdensity : Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤
      ((skeleton A).card : ℝ)) : Erdos99.EHyp (skeleton A)

theorem skeleton_ehyp_iff_density {n : ℕ} {A : Finset ℝ²} (hA : IsContactMinimal n A)
    (hn : 3 ≤ n) :
    Erdos99.EHyp (skeleton A) ↔
      Real.pi / (2 * Real.sqrt 3) * Erdos99.diam (skeleton A) ^ 2 ≤ ((skeleton A).card : ℝ)
```

(iii) *The pointwise strict stress.* (a) of Theorem 2.6.5 holds for $A$. Lean: `hasPointwiseStress_of_isContactMinimal`.

(iv) *First-order locking.* If a field $v$ has $\langle x - y, v_x - v_y\rangle \ge 0$ on every unit pair and $\le 0$ on every diametral pair of $A$, then all these products are zero (`IsFlex A v`). Lean: `firstOrder_locking`.

In the Lean text `IsContactMinimal` is `E99.ContactMinimal.IsContactMinimal` and `skeleton` is `E99.Skeleton.skeleton`. `Erdos99.diam (skeleton A)` is $\operatorname{diam} S$, which is equal to $D$ by Theorem 2.6.1. The hypothesis `hdensity` is the inequality of (FP) for the one set $A$ (section 1.2). Statement (iii) is C9 of `logs/E-02.md` and Theorem 2 of `logs/E-05.md`; statement (iv) is C8 of `logs/E-02.md` (sections 3.1 and 3.2).

*Idea of the proof.* Each statement is one line that combines the theorems before it. (iv) is Theorem 2.6.7(i) and (iii) is Theorem 2.6.7(ii), each with its hypothesis (c) supplied by Theorem 2.6.6(ii). (i) is Theorem 2.6.6(iii) with the stress supplied by (iii). (ii) is Theorem 2.6.4 (`E99.Skeleton.skeleton_ehyp`) with its hypothesis `hrow` supplied by (i); the converse reads off the field `density`. So the row count is reached in four steps: Stewart's second-order extension for the set $A$, which is (c); from it first-order locking, which is (iv); from that the stress, by Stiemke's lemma, which is (iii); and then the count of Theorem 2.6.5, which also uses Stewart's stress sign (b).

*The hypothesis $n \ge 3$.* It is needed for the first half of H4 and therefore for (b) and (c): `lean/README-skeleton.md` notes that one unit pair is a contact-minimal set with $n = 2$, is its own skeleton, and lies on a line. The written sources assume $n \ge 4$ (`logs/E-05.md`, section 2).

*The check* (`lean/README-skeleton.md`; `logs/E-27.md`, section 5; `lean/SkeletonChain.zip`). The file needs the nine files before it: the five files of the check of `SkeletonEHyp.lean`, Stewart's two files, `SkeletonGlue.lean` and `PointwiseStress.lean`. The ten files have 755,075 bytes together, more than the 524,288 bytes (512 KiB) that `oma_local_check.py` and the site's checker take as one file. There were two checks. *First,* the ten files were compiled as a chain of ten modules with direct calls of `lean` (Lean 4.33.1), one process at a time, on 29 Nov 2026: `Interface`, `ContactMinimal`, `StrictStress`, `SkeletonRelease`, `SkeletonEHyp`, `SkeletonSecondOrderA` and `SkeletonSecondOrderB` from 10:51 to 11:11, `SkeletonGlue` from 11:14 to 11:16, `PointwiseStress` and `SkeletonMain` from 11:30 to 11:33. Each ended with exit code 0 and no error. Each module is the published file with import lines added; the script that adds them (`mkchain.py`) checks that removing them gives the published file back, byte for byte. An audit over the ten modules at 11:33 to 11:36 visited 726 declarations (20, 25, 45, 76, 97, 245, 181, 13, 19 and 5 in the ten modules) and found no `sorry`, no declared axiom and no axiom used other than `propext`, `Classical.choice`, `Quot.sound`. It printed these three axioms for each of the five statements of this theorem. The counts agree with the `lemmas` runs on parts of the chain (263, 426 and 282 declarations). A second tool followed the constants of the proof term of `skeleton_rowCount`: it reaches 610 of the 726 declarations, among them 407 of the 426 of Stewart's two files and 72 of the 76 that the audit counts in `SkeletonRelease.lean`. *Second,* the ten files were joined into one file (15,110 lines, 755,107 bytes) with `oma_local_check.py assemble`, and `oma_local_check.py audit` passed on it at 11:38 to 11:42: the compile ended with exit code 0 after 264 seconds, with 726 declarations, no `sorry` and only the three axioms. According to the README the mode `audit` is the compile and the axiom audit of `lemmas` without the static rules of the site; of those rules the joined file breaks one, the size. All of this ran on **one computer**, that of E-27, and it is **not a check by `oma_local_check.py lemmas` or by the site's checker**. The compile of the chain, without the audit, was repeated on two more computers from `lean/SkeletonChain.zip`: by E-37 on 29 Nov 2026 at 12:31 to 12:51 (`logs/E-37.md`) and by E-45 on 29 Nov 2026 at 12:58 to 13:16 (`logs/E-45.md`, a partial report of 30 Nov 2026; the times are in `logs/build.log` of `lean/Reduction/Reduction-chain.zip`). Both report exit code 0, no error and no `sorry` warning for each of the ten modules; neither reports an audit of the axioms. These ten modules are the first ten of the 20 modules of the chain of E-45 that ends with Theorem 4.4 (section 4.4). They are also the first that E-64 builds on a further computer: its partial log of 21:57 UTC on 30 Nov 2026 has modules 1 to 5 built with exit code 0 and no error. Section 1.3 lists the recorded runs of these files. `findings.md` counts the result as checked on one computer, and the second check by the site liaison is outstanding. The README gives the grade as "3, by the chain compile and by the one-file compile; the size rule of the site is not met". The file in the shared folder has 5,453 bytes and a sha256 beginning `686b3d7d4c80cde5`, as the README records. For this document the copies of the ten files in `lean/SkeletonChain.zip` were compared with the published files (the sha256 agree), and the lines of the logs quoted in section 1.3 were read in the zip; nothing was compiled again.

With Theorem 2.6.8 neither the hypothesis `IsFirstOrderRigid A` of Theorem 2.6.4 nor a hypothesis on stresses is needed for H8. The earlier forms remain as the steps of its proof: Theorem 2.6.4, Theorem 2.6.5, Theorem 2.6.6(iii) and Theorem 2.6.7(iii).

### 2.7 Theorem E for an abstract finite set (E-26)

Files in `lean/TheoremE/`: `Interface.lean` (the vocabulary and the statement), `Main.lean` (the theorem), and the chain of eight files `Interface`, `Core01` to `Core05`, `Solution`, `Main` in `lean/TheoremE/TheoremE-chain.zip`. A second chain, for the theorem with seven hypotheses, is in `lean/TheoremE7/` (Theorem 2.7.2 below). READMEs `lean/TheoremE/README.md` and `lean/TheoremE7/README.md` (both status of 10:50); report `logs/E-26.md`.

**Grade 3, with two reservations.** The eight files were compiled one after the other with direct calls of `lean` (Lean 4.33.1, Mathlib v4.33.1, formal-conjectures `9097e2f`), each with exit code 0 and no `sorry`, and `#print axioms Erdos99.theoremE` shows `propext, Classical.choice, Quot.sound`. A second pass visited all 3,630 constants of the chain and found no other axiom. First, all of this ran on **one computer** (the author's); the chain was built twice there, the second time from the zip in an empty folder. Second, it is **not a check by the site's checker**: the chain has 1,760,392 bytes, 3.36 times the limit of 524,288 bytes for one file, and the files import each other.

**The hypotheses.** For a finite set $X$ of the plane write $n = \lvert X\rvert$, $D = \operatorname{diam} X$, $m$ for the number of unit pairs, $t$ for the number of diametral pairs (unordered pairs of distinct points at distance $D$; this is $k$ in the rest of this document) and $b$ for the number of hull vertices. The structure of `Interface.lean`, letter for letter without its comments:

```lean
structure EHyp (X : Finset Plane) : Prop where
  separated : IsSeparated X
  noUnitTriangle : ¬ HasUnitTriangle X
  density : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ)
  notCollinear : ¬ Collinear ℝ (X : Set Plane)
  boundary : ∀ x ∈ X, x ∈ frontier (convexHull ℝ (X : Set Plane)) → ∃ y ∈ X, dist x y = diam X
  fan : ∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
    ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν
  connected : (contactGraph X).Connected
  pinnedCount : (hullVertices X).card < X.card →
    2 * (X.card - (hullVertices X).card) + 1 +
      ((unitEdges X).filter (fun e => ∀ x ∈ e, x ∈ hullVertices X)).card ≤ (unitEdges X).card
  rowCount : 2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2

def TheoremE : Prop :=
  ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHyp X
```

| Name | Field | In words |
|---|---|---|
| H1 | `separated` | Distinct points of $X$ are at distance at least 1. |
| H2 | `noUnitTriangle` | No three points of $X$ are pairwise at distance 1. |
| H3 | `density` | $c\,D^2 \le n$. |
| H4 | `notCollinear`, `boundary` | $X$ is not contained in a line, and every point of $X$ on the boundary of the convex hull of $X$ is at distance $D$ from some point of $X$. |
| H5 | `fan` | If $x \in X$ is not a hull vertex, no closed half-plane bounded by a line through $x$ contains all unit neighbours of $x$. |
| H6 | `connected` | The unit graph of $X$ is connected. |
| H7 | `pinnedCount` | If $b < n$, then $2(n - b) + 1 + m_{hh} \le m$, with $m_{hh}$ the number of unit pairs between two hull vertices. |
| H8 | `rowCount` | $2n \le m + t + 2$. |

**Theorem 2.7.1 (Theorem E).** There is $N$ such that no finite set of the plane with at least $N$ points has H1 to H8. Lean: `Erdos99.theoremE : Erdos99.TheoremE` (`lean/TheoremE/Main.lean`). The number $N$ is not explicit.

The theorem says nothing about minimizers. It is used through section 2.6: if the skeleton of a contact-minimal set had H1 to H8 and at least $N$ points, this would be a contradiction.

*Idea of the proof.* The proof is the endgame of N. Stewart's finite-multiplicity theorem, with minimality and finite multiplicity replaced by H1 to H8. `logs/E-03.md` is a written version, and section 3.3 gives its outline with the counts. In brief: by H1 two different unit segments between points of $X$ meet at most in a common end, and by H1 and H2 four points joined in a cycle by unit pairs form a rhombus with angles strictly between 60° and 120° that is a face of the unit graph. Euler's formula, the row count H8 and the bounds $t \le b \le \pi D$ show that there are at least $n - 1 - 2\pi D$ rhombi, hence at least $c\,D^2 - 2\pi D - 1$ by H3 (these are the constants of the written version; the Lean lemma `rhombi_card_ge` has $n - 6\pi D$). Rhombi are organised in *tracks*, chains of rhombi that pass through opposite sides. Every rhombus lies on two tracks, two tracks share at most one rhombus, and no three tracks cross pairwise; so by Mantel's theorem a family of $r$ tracks has at most $r^2/4$ rhombi in which two of its tracks cross. The rhombi on short tracks are few. The hard part is a bound for the number $R$ of long tracks: apart from $P$ *selected* tracks, which start at the boundary and carry at most $\min(DP/2,\ c\,D^2/4)$ rhombi up to lower order, one has $R - P \le \tfrac35(\pi D - P) + o(D)$. Together, with $x = P/D$ and in the limit, $c \le \tfrac{9}{100}(\pi - x)^2 + \min(x/2,\ c/4)$, where $0 \le x \le \pi$ because $0 \le R - P$. On this range the right side is at most $9\pi^2/100 = 0.8883$, and $c = 0.9069$. So no such set exists for large $n$.

**Theorem 2.7.2 (Theorem E with seven hypotheses).** There is $N$ such that no finite set of the plane with at least $N$ points has H1, H2, H3, the first half of H4 (not contained in a line), H5, H6 and H8. Lean: `Erdos99.theoremE7 : Erdos99.TheoremE7` (`lean/TheoremE7/Main.lean`). Here `Erdos99.TheoremE7` is `∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHyp7 X`, and `Erdos99.EHyp7 X` (`lean/TheoremE7/Interface7.lean`) is the structure `EHyp X` above without the fields `boundary` and `pinnedCount`; the other seven fields have the same names and the same statements. Every set with `EHyp` has `EHyp7` (`Erdos99.EHyp.toEHyp7`), so Theorem 2.7.1 follows from Theorem 2.7.2 (`Erdos99.theoremE_of_theoremE7`). The number $N$ is not explicit.

Grade 3 with the same two reservations: a chain of nine files with 1,764,110 bytes, compiled from the zip in an empty folder at 09:59 to 10:22 on one computer (the author's), with the same three axioms; not a check by the site's checker. A Lean script visited all 3,647 constants of the chain and found that none refers to the two fields left out.

*Why the two fields are not needed* (`lean/TheoremE7/README.md`). The field `boundary` was used once, to show that a point of $X$ on the boundary of the hull is a hull vertex. That follows from `notCollinear` and `fan`: such a point has a supporting line, and `fan` gives a point that is not a hull vertex a unit neighbour strictly beyond every line through it. The field `pinnedCount` was used once, in the lower bound for the number of rhombi, and only in the form $2n + 1 \le m + 2b$. The row count with $t \le b$ gives $2n \le m + b + 2$, and this yields the same lower bound $n - 6\pi D$ for the number of rhombi. Both facts were first claimed by the referee of `logs/E-03.md` (experiment E-22; `logs/E-22.md`, section 2.4, in the shared folder since 12:22). The referee report `logs/E-21.md` states them as well, with a caution: for a single set the field `boundary` does not follow from `fan`, and H7 does not follow from H8; only the two uses that the proof makes of them do. The report of E-22 says the same of its result: it did not derive the two hypotheses from the other seven, and it does not know whether they follow from them for a given set.

The reduction of section 4 needs only the seven hypotheses. The two chains declare the same names and cannot both be imported into one file; `TheoremE7.Main` alone gives both theorems.

**The hypotheses are consistent** (`SquareExample.lean` in both folders; grade 3, one computer; not part of the proof). The four corners of a unit square have H1 to H8: `Erdos99.ehyp_unitSquare` (`lean/TheoremE/SquareExample.lean`, line 225), the declaration that names the square, and `Erdos99.exists_ehyp : ∃ X : Finset Plane, X.card = 4 ∧ EHyp X`. So every $N$ for which the statement of Theorem E holds is at least 5 (`Erdos99.five_le_of_forall_not_ehyp`). The same holds for the seven hypotheses (`Erdos99.exists_ehyp7`, `Erdos99.five_le_of_forall_not_ehyp7`). Numerical evidence (grade 1, not Lean-checked) points to a much larger bound: `logs/E-36.md` reports a set with 101 points for which all of H1 to H8 hold in floating-point arithmetic (section 5.3).

**Lean and the statement in words** (`lean/TheoremE/README.md`). H4 uses the topological boundary `frontier (convexHull ℝ X)`, and the partner $y$ is not required to differ from $x$; under H1 and with at least two points it does. H5 is stated with a normal vector. H6 is Mathlib's `SimpleGraph.Connected`, which includes that $X$ is not empty. H7 keeps the hypothesis $b < n$, so the subtraction of natural numbers is exact. H8 counts unordered pairs of distinct points. The definitions stand under `open Classical`. The comparison of the nine fields with H1 to H8 of `logs/E-03.md` is the reading of the author of E-26 (`logs/E-26.md`, section 3.3). The referee of `logs/E-02.md` made the same comparison, and compared the fields with the claims of E-02, and found no difference (`logs/E-21.md`). The referee of `logs/E-03.md` compared each field of `EHyp` and of `EHyp7` with H1 to H8 and with the lemma of Stewart that delivers it, found no difference, and agrees with the reading of E-26 at each of its six points (`logs/E-22.md`, section 2.1).

**Credit.** The proof is N. Stewart's Lean development of his endgame: repository `Naveen18888/Erdos-99-Partial`, commit `d2bab08b0fbd5537310ec2e859107bbc042dd64d`, Apache License 2.0, saved copy `research/prior-attempts/files/Naveen18888-Erdos-99-Partial-d2bab08.zip`, in the form that E-01 converted to the site's Lean version. According to `lean/TheoremE/README.md`, E-26 changed three things and nothing else:

1. Three definitions at the head of `Core01.lean` are new: `minDiam`, `IsOptimal` and `numOptimalClasses`. In these files they do not mean what their names say. `IsOptimal n X` says that $X$ has $n$ points, is 1-separated, has H1 to H8 and has the same diameter as one fixed set with $n$ points and H1 to H8; `numOptimalClasses n` is 0. So `erdos99_finite_multiplicity` in these files is a statement about sets with H1 to H8 and is not Stewart's theorem, although its text is the same. **No statement of these files may be quoted as a statement about minimizers.**
2. Nine lemmas that used minimality or finite multiplicity have new proofs from the fields of `EHyp`, with unchanged statements: `IsOptimal.diam_eq`, `tendsto_minDiam` (from H1), `minDiam_sq_le` (H3), `eventually_not_collinear` and `exists_diam_partner_of_frontier` (H4), `pinned_count_of` (H7), `contactGraph_connected_of_optimal` (H6), `locking_count` (H8), `cUnitEdges_fan` (H5).
3. Everything outside the dependency closure of the final theorem was removed: 812 of Stewart's 2,680 declarations. The remaining 1,868 are copied line by line.

For the chain with seven hypotheses `lean/TheoremE7/README.md` lists the further changes. The lemmas `exists_diam_partner_of_frontier`, `pinned_count_of` and `pinned_count` are gone. Three lemmas were added: `affineSpan_eq_top_of_not_collinear` and `exists_support_vector` with Stewart's text, and `mem_hullVertices_of_frontier_of_fan`, which is new. The lemmas `rhombi_card_ge` and `boundary_hullVertex_eventually` have new proofs and unchanged statements. The three definitions of item 1 have `EHyp7` in the place of `EHyp`.

### 2.8 Theorem E with a deficit in the density, and its join with the skeleton (E-29)

Files: the archive `lean/TheoremE7Robust.zip` (880,544 bytes, sha256 `340d7fd4eeb0…`), in the shared folder since 19:53 UTC on 30 Nov 2026, with the README `lean/README-theoremE7-robust.md`. Its folder `RobustE/` has ten files with 1,788,570 bytes: `InterfaceK`, `Core01` to `Core05`, `Solution`, `Main`, `MainSix` and `MainSkeleton` ("variant 3" of the README). Its folder `standalone/RobustE/` has the chain of eight files that was the only published form before ("variant 2", also in `logs/E-29-files.zip`). Report: `logs/E-29.md`. Its version 2, marked final, is of 22:07 UTC on 30 Nov 2026 and describes all three variants; this section was written from version 1 (11:45 on 29 Nov 2026), from the README and from the Lean files, and was compared with section 1 of version 2 only. The record `experiments/E-29.json` has no result and no decision of the orchestrator. `findings.md` (status of 22:08 UTC on 30 Nov 2026, section 4.1) lists the result as "published as `lean/TheoremE7Robust.zip`, 21 modules compiled jointly with the three standard axioms; the record is not final".

**Grade 3 according to the README, as a chain of modules on one computer.** Variant 3 was compiled as a chain of 21 modules with direct calls of `lean` (Lean 4.33.1, formal-conjectures `9097e2f`) on the computer of E-29: the ten files of `RobustE/`, the ten modules of the skeleton chain made from `lean/SkeletonChain.zip` (section 2.6), and `lean/UpperBound.lean` (section 2.2). The first run was on 29 Nov 2026, 12:28 to 13:18 UTC. `MainSix` was first compiled on 30 Nov 2026, and `Main`, `MainSix` and `MainSkeleton` were compiled again on 30 Nov 2026, 19:45 to 19:49 UTC, after a change in a comment of `Main.lean`. Every module ended with exit code 0, no error and no `sorry`. `#print axioms` shows `propext, Classical.choice, Quot.sound` for each of the 14 theorems of `Main.lean`, `MainSix.lean` and `MainSkeleton.lean`. The reservations:

1. **One computer for the ten files as published.** No second compile of variant 3 itself is recorded. E-45 made the same construction with its own script and compiled it on its own computer on 30 Nov 2026, inside its chain of 20 modules. The comparison of the texts in section 4.4 shows that this was a second compile, on another computer, of the text that proves Theorem 2.8.1(i) to (iii). The files `MainSix` and `MainSkeleton` of E-29 are not in that chain; what they add was compiled on the computer of E-29 only.
2. **Not the checker of the site, and not `oma_local_check.py`.** The files import each other, and the eight files that hold the proof of Theorem 2.8.1(i) to (iii) have 1,771,955 bytes, which is 3.38 times the 524,288 bytes that the site takes as one file. The axioms were printed for the 14 named theorems; there was no audit of every declaration as in section 2.6.
3. **No decision.** The record of the experiment has no result, and `findings.md` is older than the archive. `wave3-plan.md` counts the theorem with the deficit as Lean-checked "as chains of modules on one computer (not as one file, not by the site checker)".

Variant 2 was compiled before, on the same computer: the eight files in one pass at 10:59 to 11:19 UTC on 29 Nov 2026 (`logs/E-29.md`; the record is `standalone/build.out` in the archive), and according to the README a second time on that day. `Core02` to `Core05` and `Solution` are byte for byte the same in both variants; `Core01` differs in the import line and in five occurrences of the name of the structure. The referee of the written Theorem E (E-22) writes that the compile of variant 2 agrees with the referee's own analysis at each point that could be compared, and that the referee did not check the files (`logs/E-22.md`).

*The source text can be reproduced.* The eight files of variant 2 are made from the published archive `lean/TheoremE/TheoremE-chain.zip` (section 2.7) by the script `make_robust.py` of `logs/E-29-files.zip`. The script makes exact replacements of text and stops if a text to be replaced does not occur exactly the expected number of times. On 30 Nov 2026 the agent of E-55 made variant 2 again from the published archive and found the sha256 of the report for all eight files (`logs/E-55.md`). The archive of variant 3 has a script `setup_src.sh` that makes the eleven modules that are not in the archive from `lean/SkeletonChain.zip` and `lean/UpperBound.lean`, and compares the sha256 of all 21 module files with a list. These are comparisons of source text. They are not compiles.

*Compared for this document* (30 Nov 2026; nothing was compiled): the archive was unpacked. The ten files of `RobustE/` have the sizes and the sha256 of the table of the README. The Lean texts quoted below were read in `RobustE/InterfaceK.lean`, `RobustE/Main.lean` and `RobustE/MainSkeleton.lean`. `logs/build.log` in the archive has, for each of the 21 modules, a line with `exit=0`, `errors=0` and `sorry=0`; the last lines for `RobustE.Main`, `RobustE.MainSix` and `RobustE.MainSkeleton` are of 19:45 to 19:49. `logs/RobustE.MainSkeleton.out` has the five lines of `#print axioms` for the statements of Theorem 2.8.2, each with the three standard axioms. The module `SkeletonChain.Interface` has, in the list of the archive, the sha256 `dea1cd66f0f2…` of the published `lean/TheoremE/Interface.lean`.

**The interface.** Variant 3 imports the interface file of section 2.7, `lean/TheoremE/Interface.lean`, without a change. So in variant 3 the names `Erdos99.EHyp` and `Erdos99.TheoremE` mean what they mean in sections 2.6 and 2.7. A small file `RobustE/InterfaceK.lean` adds three declarations. Letter for letter without the comments:

```lean
def deficitK : ℝ := 19

structure EHypK (X : Finset Plane) : Prop where
  separated : IsSeparated X
  noUnitTriangle : ¬ HasUnitTriangle X
  density : π / (2 * Real.sqrt 3) * diam X ^ 2 ≤ (X.card : ℝ) + deficitK * diam X
  notCollinear : ¬ Collinear ℝ (X : Set Plane)
  fan : ∀ x ∈ X, x ∉ hullVertices X → ∀ ν : Plane, ν ≠ 0 →
    ∃ y ∈ X, dist x y = 1 ∧ 0 < inner ℝ (y - x) ν
  connected : (contactGraph X).Connected
  rowCount : 2 * X.card ≤ (unitEdges X).card + (diamPairs X).card + 2

def TheoremEK : Prop :=
  ∃ N : ℕ, ∀ X : Finset Plane, N ≤ X.card → ¬ EHypK X
```

`EHypK` is the structure `EHyp` of section 2.7 with the field `density` weakened and without the fields `boundary` (the second half of H4) and `pinnedCount` (H7). The other six fields have the names and the text of the fields of `EHyp`: they are H1, H2, the first half of H4, H5, H6 and H8. So `EHypK` is `EHyp7` of Theorem 2.7.2 with the weakened density.

*The names of variant 2 are different.* In variant 2, and so in `logs/E-29.md` and in `logs/E-29-files.zip`, the chain has its own file `Interface.lean`, in which the structure above is called `EHyp` and its statement `TheoremE`. That file differs from `lean/TheoremE/Interface.lean` in four places (the definition `deficitK` is added, the field `density` has the deficit, the fields `boundary` and `pinnedCount` are removed) and in the comment before the structure. Variant 2 cannot be imported together with the files of sections 2.6 and 2.7, because Lean refuses to import two modules that declare the same name. Variant 3 removes this obstacle for the files of section 2.6. It still cannot be imported together with the two chains of section 2.7, because its files `Core01` to `Solution` keep the names of the declarations of those chains. It does not need them: its `Main.lean` proves the statement `Erdos99.TheoremE` of section 2.7 again (below).

**Theorem 2.8.1 (Theorem E with a deficit; E-29).** Write $n = \lvert X\rvert$ and $D = \operatorname{diam} X$.

(i) There is $N$ such that for every real number $K \le 19$ no finite set $X$ of the plane with at least $N$ points has H1, H2, the first half of H4, H5, H6, H8 and $c\,D^2 \le n + K\,D$. Lean: `Erdos99.theoremE_deficit`. For $K = 19$ and in the form of the structure: `Erdos99.theoremEK : Erdos99.TheoremEK`.

(ii) There is $N$ such that there are no finite sets $S \subseteq A$ of the plane for which $S$ has at least $N$ points, $\lvert A \setminus S\rvert + c\,\operatorname{diam}(A)^2 \le \lvert A\rvert + 19\,\operatorname{diam}(S)$, and $S$ has H1, H2, the first half of H4, H5, H6 and H8. Lean: `Erdos99.theoremE_skeleton_surplus`.

(iii) The statement (ii) with its inequality replaced by the two inequalities $c\,\operatorname{diam}(A)^2 \le \lvert A\rvert$ and $\lvert A \setminus S\rvert \le 19\,\operatorname{diam}(S)$. Lean: `Erdos99.theoremE_skeleton`. The sum of the two inequalities is the inequality of (ii), so (ii) contains (iii).

(iv) The statement (i) without the first half of H4: there is $N$ such that for every real number $K \le 19$ no finite set $X$ of the plane with at least $N$ points has H1, H2, H5, H6, H8 and $c\,D^2 \le n + K\,D$. Lean: `Erdos99.theoremE_deficit_six` (`RobustE/MainSix.lean`).

The Lean texts of (i) and (ii), letter for letter without the proofs (`RobustE/Main.lean`, namespace `Erdos99`):

```lean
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
      False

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
      False
```

`Main.lean` has three more theorems. `theoremE_seven` is (i) for $K = 0$; this is the statement of Theorem 2.7.2 with its seven hypotheses written out, obtained a second time in another chain. `theoremE : TheoremE` is the statement of Theorem 2.7.1, word for word, proved again as a special case; the README notes that the chain of section 2.7 is therefore not needed next to this one. `theoremE_deficit_nine` is (i) with the second half of H4 and H7 as two more hypotheses, which the proof does not use.

**Remarks on the statements.**

1. *One $N$ for every $K \le 19$.* $K$ is a real number and may be negative. The number $N$ is not explicit: the proof uses compactness, as the proof of Theorem E does (`logs/E-29.md`, section 2). In (iv) the number is the larger of 30 and the number of (i).
2. *Nothing is assumed about $A$* in (ii) and (iii) except $S \subseteq A$ and the inequalities named. $A$ need not have minimum distance 1, $\operatorname{diam} S = \operatorname{diam} A$ is not assumed, and the points of $A \setminus S$ need not be free points.
3. *Lean and the statement in words.* `diam` is the diameter of Mathlib (`Metric.diam`), which is 0 for a set with at most one point. The numbers of points are natural numbers, taken as real numbers in the inequalities. H5, H6 and H8 are in the forms described in section 2.7.
4. *The number 19 is not a threshold of the mathematics.* It is what the constants of this Lean proof allow (see the table below). The report remarks that a larger fixed number needs only larger constants in the roundness lemmas; that remark was not compiled and has grade 0.

*Idea of the proof.* (ii) and (iii) follow from (i) in a few lines of `Main.lean`: $S \subseteq A$ gives $\operatorname{diam} S \le \operatorname{diam} A$, so
$$c\,\operatorname{diam}(S)^2 \;\le\; c\,\operatorname{diam}(A)^2 \;\le\; \lvert A\rvert - \lvert A \setminus S\rvert + 19\,\operatorname{diam}(S) \;=\; \lvert S\rvert + 19\,\operatorname{diam}(S),$$
which is the inequality of (i) for $X = S$ and $K = 19$. (i) follows from its case $K = 19$, because $D \ge 0$ gives $K\,D \le 19\,D$. For (iv): a 1-separated set on a line has $D \ge n - 1$ (`Erdos99.card_le_diam_add_one_of_collinear`), and then $c\,D^2 \le n + 19\,D$ fails for $n \ge 30$; so a set with the hypotheses of (iv) and at least 30 points is not contained in a line, and (i) applies.

The case $K = 19$ is the proof of Theorem E (section 2.7) with a patch. The report (its section 3) lists every place where the density enters. The field `density` is read in one lemma (`minDiam_sq_le`) and reaches the rest of the proof through five lemmas. The report notes that the compiler confirms the list: after the field was changed, exactly the proofs of the table failed and had to be adapted.

| Lemmas of the chain | What changes | What it needs from the deficit |
|---|---|---|
| `minDiam_sq_le`, `cDensity_mul_le` | restated with the term `deficitK * D` | nothing |
| `rhombi_card_lower` (the lower bound for the number of rhombi, with a parameter $\varepsilon$) | the threshold for $D$ becomes $(\lvert C\rvert + 19)/\varepsilon + 1$ | a deficit that is $o(D^2)$ |
| `rhombus_defect_sum`, `exceptionalFaces_area_le`, `cap_area_le` (the three budget lemmas: the total angular defect of the rhombi, the total area of the faces that are not rhombi, the total area of the caps) | the constant $C$ of each bound $C\,D$ becomes $C + 19$, times the fixed factor of the lemma | a deficit that is $O(D)$ |
| `round_core`, `round_center_rate` (the hull is nearly a disk) | the rate is $40\,D^{-1/3}$ in the place of $22\,D^{-1/3}$, the threshold $80^3$ in the place of $44^3$ | $(\pi + \tfrac{\sqrt3}{2}K)\cdot 1024\,\pi \le 40^3$, which holds for $K \le 19.34$ |
| `exists_support_ge_sharp` | one more error term in the lattice bound | $\tfrac{\sqrt3}{2}\,K\,D \le \eta\,D^2$ |
| `hull_direction_spread_rate`, `eventually_roundData_rate` | $\eta = 40\,D^{-1/3}$; $\delta = 100\,D^{-2/9}$ as before | as above |

*Why 19* (the report). The two rates are linked by $\eta \le \delta\sqrt\delta/25$, which is an equality for the constants 40 and 100. The constant 100 occurs in about 30 later lines of the chain and was kept. Then 40 is the largest constant possible for $\eta$, and $K \le 19.34$ is what 40 allows.

*The two fields left out.* Variants 2 and 3 also remove the fields `pinnedCount` (H7) and `boundary` (the second half of H4), with the two replacements described for Theorem 2.7.2: the lower bound for the number of rhombi (`rhombi_card_ge`) is proved from H8, and the lemma `boundary_hullVertex_eventually` from H5. The report says that these replacements were found independently of E-26. Variant 1 keeps all nine fields and changes only the density. By the count of the report, variant 1 changes 20 declarations of the chain of section 2.7 and variant 2 changes 24.

**Theorem 2.8.2 (the skeleton of a contact-minimal set; the target as a bound on the free points; E-29).** File `RobustE/MainSkeleton.lean` of the archive (9,516 bytes), namespace `E99.RobustSkeleton`. It imports `RobustE.Main`, the last module of the skeleton chain and `lean/UpperBound.lean`. Notation: $A$ has $n$ points, diameter $D$, skeleton $S$ and $f$ free points.

(i) There is $N$ such that no contact-minimal set $A$ with $n \ge 3$ points whose skeleton has at least $N$ points satisfies $f + c\,D^2 \le n + 19\,D$. Lean: `no_contactMinimal_of_surplus`.

(ii) With the same $N$: every contact-minimal set with $n \ge 3$ points whose skeleton has at least $N$ points has $f > 19\,D + 1$. Lean: `free_points_gt_of_contactMinimal`.

(iii) There is $N_0$ such that every contact-minimal set with $n \ge N_0$ points has $f > 19\,D + 1$. Lean: `eventually_free_points_gt`.

(iv) Suppose that for all large $n$ the following holds: if a contact-minimal set with $n$ points exists, then there is a contact-minimal set with $n$ points that has at most $19\,D' + 1$ free points, where $D'$ is its diameter. Then the target holds. Lean: `erdos_99_of_free_points_le`.

(v) **The target holds if and only if for all large $n$ every contact-minimal set with $n$ points has at most $19\,D + 1$ free points.** Lean: `erdos_99_iff_free_points_le`.

The Lean texts of (i), (iii) and (v), letter for letter without the proofs (`ℝ²`, `IsContactMinimal`, `skeleton` and `freePoints` are those of sections 2.1 and 2.6; `diam` is `Metric.diam`):

```lean
theorem no_contactMinimal_of_surplus :
    ∃ N : ℕ, ∀ (n : ℕ) (A : Finset ℝ²), IsContactMinimal n A → 3 ≤ n →
      N ≤ (skeleton A).card →
      ((freePoints A).card : ℝ) + Real.pi / (2 * Real.sqrt 3) * diam (A : Set ℝ²) ^ 2 ≤
        (n : ℝ) + 19 * diam (A : Set ℝ²) → False

theorem eventually_free_points_gt :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ A : Finset ℝ², IsContactMinimal n A →
      19 * diam (A : Set ℝ²) + 1 < ((freePoints A).card : ℝ)

theorem erdos_99_iff_free_points_le :
    type_of% @Erdos99.erdos_99 ↔
      ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsContactMinimal n A →
        ((freePoints A).card : ℝ) ≤ 19 * diam (A : Set ℝ²) + 1
```

*Idea of the proofs.* (i) is Theorem 2.8.1(i) for $X = S$ and $K = 19$. The set $S$ has H1, H2, the first half of H4, H5, H6 and H8 by Theorems 2.6.2 and 2.6.8(i) (`skeleton_isSeparated`, `skeleton_noUnitTriangle`, `skeleton_not_collinear`, `skeleton_fan`, `skeleton_connected`, `E99.SkeletonMain.skeleton_rowCount`; two of them need $n \ge 3$). By Theorem 2.6.1 the skeleton has the diameter $D$ of $A$ (`ehyp_diam_skeleton`), and $\lvert S\rvert + f = n$, so $f + c\,D^2 \le n + 19\,D$ is the inequality $c\,\operatorname{diam}(S)^2 \le \lvert S\rvert + 19\,\operatorname{diam}(S)$. (ii) If $f \le 19\,D + 1$, then the inequality of (i) holds, because a minimizer with $n \ge 2$ points has $c\,D^2 + 1 \le n$ (Theorem 2.2.1, `density_le_card_of_isMinOn`). (iii) Take $N_0 = 2N + 485$ and suppose $f \le 19\,D + 1$. By (ii) the skeleton has at most $N$ points, so $n \le N + 19\,D + 1$. With $c\,D^2 + 1 \le n$ and $c \ge 3/4$ this is impossible for $n \ge 2N + 485$. (iv) and (v) follow from (iii) with Theorem 2.1.2 (`no_isContactMinimal_iff`). In (v), if the target holds there is no contact-minimal set with $n$ points for large $n$, and the bound holds for lack of sets.

**Remarks on Theorem 2.8.2.**

1. *This is a Lean run that holds all three bodies of section 1.3.* The module `RobustE.MainSkeleton` imports a proof of Theorem E with the deficit (body (c)), the ten modules of the skeleton chain (body (b), which begins with `lean/ContactMinimal.lean`, body (a)) and `lean/UpperBound.lean`. The compile shows also that no name is declared twice in the modules it imports. So (v) is a reduction of the target to one statement about contact-minimal sets in which every step is in Lean, with the reservations stated at the head of this section.
2. *The relation to (FP19).* For one contact-minimal set, $f \le 19\,D + 1$ is stronger than the inequality of (FP19): with $c\,D^2 + 1 \le n$ it gives $f + c\,D^2 \le n + 19\,D$, and $\operatorname{diam}(S) = D$. So the right-hand side of (v) implies (FP19), and (iv) and (v) say less than Theorem 4.4. In the words of the README: "these two statements are weaker than '(FP19) implies the target'". The two bounds on $f$ differ by $n - c\,D^2 - 1$, which lies between 0 and $4c\,D + 4c - 1$ by the window (Theorem 2.5.1). What Theorem 4.4 needs beyond (i) is a lower bound for the number of points of the skeleton; this is step 3 of its proof (section 4.4).
3. *(iii) speaks about sets that do not exist if the target is true.* It says that a contact-minimal set with many points, if there is one, has more than $19\,D + 1$ free points. It does not say that such sets exist.
4. *$19\,D$ and $19\,\operatorname{diam}(S)$.* (i) has the diameter of $A$ where Theorem 2.8.1(ii) and (FP19) have the diameter of $S$. For a contact-minimal set the two are equal (Theorem 2.6.1).
5. *The constants.* The $N$ of (i) and (ii) is the $N$ of Theorem 2.8.1(i) and is not explicit. $N_0 = 2N + 485$.

**What was not obtained: a deficit that is a fixed share of the points.** The experiment was to show Theorem E with H3 weakened to $n \ge (1 - \varepsilon)\,c\,D^2$ for an explicit $\varepsilon > 0$. This is not established (`logs/E-29.md`, sections 1 and 4). A deficit of $19\,D$ points is the share $19/(c\,D)$ of $c\,D^2$, which tends to 0. The report gives four reasons why this proof does not survive a deficit of $\varepsilon\,D^2$ points. They are readings of the Lean source by the author and by helper sessions; they were not compiled and have grade 0.

1. The three budget lemmas would give bounds $C\,D + \tfrac{\sqrt3}{2}\,\varepsilon\,D^2$, and the later steps divide these budgets by fixed thresholds and need counts that are $o(D)$.
2. The two roundness errors would not tend to 0: $\eta_0 \approx 14.07\,\varepsilon^{1/3}$ and $\delta_0 = 49.83\,\varepsilon^{2/9}$.
3. The stability step runs $\lceil 104\pi/\eta\rceil + 1$ rounds, and each round takes a square root of the current error. So even with 1 and 2 repaired, the $\varepsilon$ of this proof would be doubly exponentially small.
4. Two inputs of the charging step come from compactness, so their constants are not explicit.

An upper limit for every version of this proof: the last step fails when the number of rhombi drops below $(9\pi^2/100)\,D^2$, so $\varepsilon < (c - 9\pi^2/100)/c = 2.055\,\%$; with the slacks of the Lean proof the room is $1.45\,\%$. Whether Theorem E holds with some fixed $\varepsilon > 0$ is open. For $\varepsilon = 1$ it is false: the report notes that odd rings have H1, H2 and H4 to H8 with $n/(c\,D^2) \to 0$. The referee of the written Theorem E reached the same picture by another way: the last step tolerates a deficit of about 2 % of the points, and the middle part needs the density to precision $O(D)$ (`logs/E-22.md`; section 3.3).

**A second generation, by E-45.** E-45 made the construction of variant 3 with its own script: a file `RobustInterface.lean` with `deficitK` and with the structure and the statement under the names `EHypR` and `TheoremER`, on the unchanged interface of section 2.7. Its partial report (`logs/E-45.md`, 30 Nov 2026, 19:40 UTC) was written when these files were generated and not compiled. According to `logs/build.log` of the archive `lean/Reduction/Reduction-chain.zip` they were compiled after that, on 30 Nov 2026 from 19:43 to 20:10 UTC, as the modules `Reduction.RobustInterface`, `Reduction.Core01` to `Core05`, `Reduction.Solution` and `Reduction.RobustMain`, each with exit code 0, no error and no `sorry` warning (for that count see the correction in section 4.4, "What was compiled"). `RobustMain.lean` has the theorems `theoremER`, `theoremE_deficit`, `theoremE_seven`, `theoremE_deficit_nine`, `theoremE_skeleton` and `theoremE_skeleton_surplus`. The Lean theorem "(FP19) implies the target" was compiled at 20:14 to 20:16 UTC (section 4.4). The README of E-29 is older than these compiles.

**One sentence of the report is out of date.** `logs/E-29.md` (section 2) says that for the skeleton of a minimizer H8 is not known and needs first-order rigidity. H8 for the skeleton is Theorem 2.6.8(i), without rigidity; its file is in the shared folder since 11:37 on 29 Nov 2026, and Theorem 2.8.2 of the same experiment uses it (section 7, item 14).

## 3. Part II: the written proofs behind the row count, the connectivity and Theorem E

The assignment for the first version of this document named three subjects for this part: the rigidity of the skeleton with the row count H8, the connectivity H6, and Theorem E. All the statements that the reduction needs from them are Lean theorems now: the connectivity of the skeleton (H6, Theorem 2.6.2), the row count H8 (Theorem 2.6.8, since 11:33 UTC on 29 Nov 2026) and Theorem E (Theorems 2.7.1, 2.7.2 and 2.8.1). So the reduction of section 4 does not need this part. It describes the written reports behind these statements as proofs that can be read without Lean, with the grades that the referees and the orchestrator gave them. The first-order rigidity (R), which was the way to the row count before, is in the appendix (section 9).

### 3.1 The rigidity of the skeleton: moved to the appendix (section 9)

Version 1 of this document had here the written proof of the first-order rigidity (R) of the skeleton (`logs/E-05.md`), from which the row count H8 was to come. The row count is now a Lean theorem that uses no rigidity (Theorem 2.6.8(i)), and (R) is no longer on the route. The statement, its two written proofs and their grades are in section 9.

### 3.2 The skeleton has the hypotheses of Theorem E (`logs/E-02.md`, sections 5 and 6)

**Grade 2 for most statements, by a decision of the orchestrator.** The referee report `logs/E-21.md` (finished 10:51 UTC on 29 Nov 2026; the referee is not the author) found no error. According to the record `experiments/E-02.json` the orchestrator raised the following to grade 2, in the form given in section 7 of `logs/E-21.md` (five edits of wording, no statement changed): the locking lemma L, C0 to C7, C6a to C6c, C10, parts (i-b) and (i-c) of C12 and the table of section 6.3 of the report. The statements C8, C9 and C11, the rigidity criterion of the report and parts (i-a) and (ii) of C12 have grade 2 *conditional on* Stewart's Lean statements `secondOrder_extension` and `stress_sign`. Both statements are Lean-checked in files of the workstream (step 4d of section 1.4), and `lean/SkeletonGlue.lean` applies them to a contact-minimal set. One further claim of the report, that Stewart's proof uses only the isolation of the given minimizer, stays at grade 1. The record adds that most of these statements are also Lean-checked (by E-12, E-19 and E-27); the table below says which.

*Setting of the report.* A contact-minimal set $A$ with $n \ge 4$ points and its skeleton. The report states a locking lemma L and statements C0 to C12, with written proofs.

*Result of the referee.* No error was found in sections 5 and 6 of E-02. Five edits are asked for, each a sentence to be added; none changes a claim. For the skeleton of a contact-minimal set with $n \ge 4$ points the referee confirms: H1, H2, both halves of H4, H5, H6 and H7 hold; H3 holds exactly if (FP) holds for $A$; H8 holds exactly if $s \ge \varphi + 1$ in the notation of section 9.1. The referee compared the nine fields of `Erdos99.EHyp` with H1 to H8 of `logs/E-03.md` and with the claims of E-02 and found no difference.

*What is Lean-checked meanwhile, and what is not.*

| E-02 | Statement | Lean (section 2.6) |
|---|---|---|
| C5 | The unit graph of the skeleton is connected (H6). | `E99.Skeleton.skeleton_connected` |
| C6a | A velocity field that vanishes outside the points of $S$ that are not hull vertices and has all rows $\ge 0$ is zero. | `pinned_locking` |
| C7 | The pinned count (H7). | `skeleton_pinnedCount` |
| C8 | A velocity field with products $\ge 0$ on the unit pairs and $\le 0$ on the diametral pairs has all these products zero. | `E99.SkeletonMain.firstOrder_locking`, for $n \ge 3$ (Theorem 2.6.8(iv)); `lean/README-skeleton.md` names C8 as its source. |
| C9 | The pointwise strict stress. | `E99.SkeletonMain.hasPointwiseStress_of_isContactMinimal`, for $n \ge 3$ (Theorem 2.6.8(iii)). |
| C10 | $2\lvert S\rvert = m + k + 3 + \varphi - s$, with $\varphi \ge 0$ and $s \ge 1$. | The identity is not in Lean. The consequence $2\lvert S\rvert \le m + k + 2$ is, for $n \ge 3$ and with no further hypothesis: `E99.SkeletonMain.skeleton_rowCount` (Theorem 2.6.8(i)). Earlier forms keep a hypothesis: if $A$ is first-order rigid, `skeleton_rowCount_of_rigid`; under (a), (b), (c) of Theorem 2.6.5, `skeleton_rowCount_of_stress`; under (b) and (c), `E99.PointwiseStress.skeleton_rowCount_of_sign`. |

*C10 exactly, as the referee states it.* Let $R$ be the linear map that sends a velocity field $v$ on the skeleton to the numbers $\langle p - q, v_p - v_q\rangle$, one for every unit pair and every diametral pair. Let $\varphi = \dim\ker R - 3$, and let $s$ be the dimension of the space of all equilibrium stresses on these pairs, with no condition on the signs. Then $\varphi \ge 0$, $s \ge 1$ and
$$2\,(n - f) = m + k + 3 + \varphi - s .$$

*Which statements depend on Stewart's theorems `secondOrder_extension` and `stress_sign`.* According to the referee: C8, C9, C11, the rigidity criterion of the report, C12(i-a) and C12(ii). The statements C0 to C7 do not. For C10 the referee notes that $s \ge 1$ needs only one nonzero stress, and that this follows from C0 by Gordan's alternative; the Lean proof of Theorem 2.6.3 gets it in the same way.

*A clash of names.* The report E-02 calls its rigidity criterion (the two conditions (R1) and (R2) of its C11) "(R)". In this document (R) is the statement of section 9.1.
### 3.3 Theorem E in mathematical form (`logs/E-03.md`)

The statement is Lean-checked (section 2.7), and the Lean proof is the proof. `logs/E-03.md` (version 6) is a written account of the same proof. By its own description it gives complete proofs for the combinatorial frame (its sections 3.1 to 3.3 and 3.7); for the middle part (its sections 3.4 to 3.6) it gives the exact statements and the algebra, and it restates the geometric inputs from Stewart's Lean files and manuscript without deriving them again. So the text is not self-contained.

**Grade of the written account: 2 for the fourteen groups of statements that the referee lists.** The referee report `logs/E-22.md` is in the shared folder since 12:22 UTC on 29 Nov 2026; the paragraph "The referee report" at the end of this section says what it found. The orchestrator raised the 14 statements of its section 11 to grade 2 (`experiments/E-03.json`; the list is in section 1.4). The referee found no error in the statement or in the proof. The record names what is to be corrected in the text of E-03: one row of its table of constants (the Lean proof allots $2.65 \cdot 10^{-7}\,D$ to each of six quantities), one count (37 users of `IsOptimal.diam_eq`, not 34), and the 15 edits of section 9 of the referee report. Not raised: the inputs that E-03 restates from Stewart without deriving them, which are Lean statements inside the chain of E-26 only, and a statement (BL1) of E-03, which stays open. The two hypotheses that Theorem 2.7.2 drops, H7 and the second half of H4, are not needed by the proof; this has grade 3 through `Erdos99.theoremE7`. They are not shown to follow from the other hypotheses. Nothing in the reduction depends on the grade of the written account: Theorem E is used in its Lean form.

The outline below follows E-03. $X$ is a finite set with H1 to H8, with $n$ points, diameter $D$, $m$ unit pairs, $t$ diametral pairs (this is $k$ in the rest of this document; E-03 and the Lean file write $t$) and $b$ hull vertices. For every 1-separated set with at least two points $b \le \pi D$, and for every finite set $t \le b$. The second bound is the theorem that a finite set of the plane has at most as many diametral pairs as points, applied to the hull vertices, among which both ends of every diametral pair lie. It is Theorem 3 of Erdős (1946), who attributes it to Hopf and Pannwitz (1934); see section 6.4. Both bounds are Lean-checked in the chain of Theorem E: `hullVertices_card_le_pi_mul_diam` and `diamPairs_card_le_hullVertices` (`TheoremE/Core01.lean`, lines 1676 and 312, in `lean/TheoremE/TheoremE-chain.zip`; the names and the lines are those read by the literature check `writeup/literature-check.md`, B1). This outline writes $g$, $\tau$, $\delta$ and $r_2$ where E-03 writes $f$, $s$, $\Delta$ and $c_2$, because those letters have other meanings in this document.

**Step 1: the unit graph is plane, and rhombi (H1, H2).** Let $\{a, b\} \ne \{c, d\}$ be unit pairs of $X$. By H1, no point of $X$ other than $a$ and $b$ lies on the segment $[a, b]$; if the two pairs have a common point, the two segments meet in that point only; and if they have no common point, the two segments are disjoint. This is the form that the referee E-22 gives (its T0′). E-03 states only that two unit segments do not cross, with the argument that for crossing segments $ab$ and $cd$ one has $\lvert ac\rvert + \lvert bd\rvert < 2$. The referee notes that this inequality is not strict for two segments on one line, and that the cases of a common end and of a point of $X$ on a segment are needed as well. Its argument for two pairs without a common point: a common point $z$ of the two segments would be at distance $\tfrac12$ from all four points, hence the midpoint of both $[a, b]$ and $[a, c]$, which gives $b = c$. Four distinct points joined in a cycle by unit pairs form a rhombus. Its diagonals are $2\sin(\theta/2)$ and $2\cos(\theta/2)$ for an angle $\theta$ of the rhombus; they are at least 1 by H1 and different from 1 by H2. So the angles lie strictly between 60° and 120°, and the closed rhombus contains no further point of $X$. Hence the cycles of length four are faces of the unit graph. Let $q$ be their number.

**Step 2: tracks (H1, H2).** Two unit pairs are *opposite* if they are opposite sides of a rhombus, and a *track* is a class of the equivalence relation that this generates. All edges of a track are parallel. A track is a chain of rhombi that advances by more than $\sqrt3/2$ per rhombus in a fixed direction; so it does not close up, it has two end edges, and it has fewer than $2D/\sqrt3$ rhombi. Every rhombus lies on exactly two tracks. Two tracks have at most one rhombus in common. No three tracks cross pairwise, because their directions would be three lines with pairwise angles greater than 60°. So the graph whose vertices are the tracks and whose edges are the rhombi is simple and has no triangle, and by Mantel's theorem, for every set of $r$ tracks, at most $r^2/4$ rhombi have both their tracks in the set.

**Step 3: Euler's formula and the row count (H4, H5, H6, H8).** Under H1, H2, H4, H5 and H6 every bounded face is a convex polygon with unit sides and at least four sides, and the outer boundary passes through the hull vertices in order (E-03 restates this from Stewart's Lemma 2.2; the referee E-22 calls it the *structure statement* and notes that the Lean lemmas give at least three sides, and that H2 excludes three). Let $g$ be the number of bounded faces with at least five sides, $\sigma$ the sum of (number of sides $- 4$) over these faces, and $L$ the number of edge sides on the outer face. Counting faces and edge sides gives
$$q + g = m - n + 1, \qquad 2m = 4q + 4g + \sigma + L, \qquad\text{hence}\qquad q = n - 1 - g - \tfrac12\,(L + \sigma).$$
Put $\delta = 2b - L - \sigma$. The identities give $\delta = 2\,(m + b + 2 - 2n)$, and the row count H8 with $t \le b$ gives $\delta \ge 2\,(b - t) \ge 0$. **This is the only place where the row count is used.** The referee E-22 confirms this for H8 itself and adds that the consequence $\delta \ge 0$ is used again inside the middle part of the proof, in six declarations of the Lean proof. With $\delta \ge 0$ one gets $g + \tfrac12(L + \sigma) \le 2b$, and so, by H3,
$$q \;\ge\; n - 1 - 2\pi D \;\ge\; c\,D^2 - 2\pi D - 1 .$$
Every track ends at two *ports*; a port is a side of a face with at least five sides or of the outer face. So the number $\tau$ of tracks satisfies $2\tau = L + \sigma + 4g = 2b - \delta + 4g$, and $\tau \le 3\pi D$. Finally $g + r_2 \le b \le \pi D$, where $r_2$ is the number of hull sides along which the outer boundary has exactly two edges.

**Step 4: long tracks.** Fix $\varepsilon > 0$. A track is *short* if it has fewer than $\varepsilon D$ rhombi and *long* otherwise. Let $R$ be the number of long tracks. The rhombi that lie on a short track number at most $\tau \cdot \varepsilon D$, a constant times $\varepsilon D^2$. The main estimate says that there is a set of $P$ long tracks, the *selected* tracks of step 5, with
$$R - P \;\le\; \tfrac35\,(\pi D - P) + \varepsilon D \qquad\text{for all large } n .$$
It comes from two counts. The first counts, for every face with at least five sides and every hull side, how many of its ports lie on short tracks; this gives an exact formula for $2R$. The second is a *charging count* over these faces (Stewart's Lemma 2.7 and Proposition 2.1; E-03 lists its six geometric inputs and does not derive them). Together they say that, apart from the selected tracks, a face has on average at most $6/5$ long ports, which is $3/5$ of a long track per face, and there are at most $g + r_2 \le \pi D$ faces and two-edge hull sides. This is where the constant $3/5$ comes from.

**Step 5: selected tracks (H1, H3).** By H1 and H3 the set is round: for every $\eta > 0$ and all large $n$ there is a centre $O$ such that every point of $X$ is within $(\tfrac12 + \eta)D$ of $O$ and, in every direction, some point of $X$ is within $\eta D$ of the circle of radius $D/2$ about $O$. A track is *selected* if it starts within $\eta D$ of that circle and its direction of travel does not point inward by more than $\eta$. The rhombi that lie on one of $P$ selected tracks number at most $(\tfrac12 + 20\eta)\,D\,P$ and at most $(c/4 + 40\eta)\,D^2$: such a track has fewer than about $D/2$ rhombi, and all of them lie in the annulus between the radii $(\sqrt3/4)D$ and $D/2$, whose area is $(\pi/16)D^2$, while every rhombus has area greater than $\sqrt3/2$.

**Step 6: the final inequality.** Sort the $q$ rhombi by their two tracks: one of them is short; or both are long and one is selected; or both are long and not selected. By step 2 the third kind has at most $(R - P)^2/4$ rhombi. With all small terms collected in $\varepsilon$, for all large $n$,
$$(c - \varepsilon)\,D^2 \;\le\; q \;\le\; \frac{(R - P)^2}{4} + \min\Big(\frac{D P}{2},\ \frac{c\,D^2}{4}\Big) + 2\varepsilon D^2, \qquad R - P \le \tfrac35\,(\pi D - P) + \tfrac{13}{5}\,\varepsilon D, \qquad 0 \le P \le R .$$
Put $x = P/D$. For $\varepsilon \to 0$ this reads $c \le G(x)$ with
$$G(x) = \tfrac{9}{100}\,(\pi - x)^2 + \min\big(x/2,\ c/4\big).$$
On $[0, c/2]$ the function $G$ is convex, so its largest value there is at an end: $G(0) = 9\pi^2/100 = 0.8882644$ and $G(c/2) = 0.8771$. For $x \ge c/2$ it decreases. So $G \le 9\pi^2/100 < c = 0.9068997$, a contradiction. **The margin is $c - 9\pi^2/100 = 0.0186353$**, which is 2.05 % of $c$. The Lean proof takes $\varepsilon = 1/1000$: then the left side is $c - 3\varepsilon = 0.9039$ and the right side at $x = 0$ is $0.8907$.

**What the margin tolerates** (E-03, section 6). For the last step alone: a deficit of fewer than $0.0186\,D^2$ rhombi, which is 2.05 % of $n$; or fewer than $0.0197\,D$ long tracks too many; or a row count that fails by fewer than $0.0164\,D$ pairs. E-03 stresses that these are thresholds for the last step only. The derivation of the bound for $R - P$ uses the density to precision $O(D)$, so the proof as it stands absorbs only defects of order $o(D)$. A robust form is the subject of E-29; its Lean theorem has a deficit of $K\,D$ points in H3 for every $K \le 19$ (section 2.8). The referee E-22 recomputed these numbers and confirms them "as thresholds of the bookkeeping", with two remarks. First, the threshold for the row count prices only the use of $\delta \ge 0$ in step 3, and not its uses inside the middle part. Second, the dependence on H3 has an exact form (its R4, a written proof of a few lines, grade 0). With $a_\star = \sqrt3/2$, a deficit of $N$ points in H3 adds exactly $a_\star N$ to the bound of the Lean proof for the area of the exceptional faces (the bounded faces with at least five sides) and to its bound for a cap, and $1024\,a_\star N$ to its bound for the rhombus defect. Caps and the rhombus defect are notions of Stewart's proof that this outline does not use. The report notes that the constants in the report of E-29 agree with this; the referee did not check the files of E-29.

**Where E-03 and the Lean proof differ.** The constants: the Lean lemma `rhombi_card_ge` has $q \ge n - 6\pi D$ where step 3 has $n - 1 - 2\pi D$, and the Lean lemma `tracks_card_le` has at most $12\pi D$ tracks where step 3 has $3\pi D$. The hypothesis H7: E-03 keeps it in the list because the Lean proof with nine fields used it, and remarks that it follows from H8 in the one place where it is used; the chain with seven hypotheses confirms this (Theorem 2.7.2). The error terms: according to the referee E-22 the Lean proof bounds the error of the track count through six quantities of at most $2.65 \cdot 10^{-7}\,D$ each, where E-03 speaks of eleven quantities of at most $10^{-5}\,D$ each; no other number of E-03 depends on this. In both, the number $N$ of the theorem is not explicit. The referee read the lower bounds for $D$ that are explicit in Stewart's source and reports that the $N$ which this proof gives is at least $3.7 \cdot 10^{73}$ (from a condition $D \ge 6.3 \cdot 10^{36}$ in the lemma on roundness; read from the source, with nothing compiled).

**The referee report `logs/E-22.md`** (in the shared folder since 12:22 UTC on 29 Nov 2026; the referee is not the author of E-03 and compiled no Lean). The hypothesis examined is "Theorem E of E-03 is correct as stated, with the constants of its ledger and the robustness thresholds of its section 6", and the verdict is "supported".

- *The statement.* Each of H1 to H8, the matching field of `Erdos99.EHyp`, and the conclusion of the lemma of Stewart that delivers it are the same statement. The seven fields of `Erdos99.EHyp7` have the text of the fields of `EHyp` with the same names. The referee agrees with the six points at which `logs/E-26.md` reads the Lean wording as more specific than E-03 (section 2.7, "Lean and the statement in words").
- *Found correct as written:* the statements on rhombi and tracks of steps 1 and 2 with Mantel's bound; the counts of step 3, given the structure statement; the exact formula for the number of long tracks and the algebra that joins it with the charging count (step 4); the algebra inside the charging count, given its six geometric inputs; the final inequality and its margins (step 6); the thresholds of E-03, section 6; and the statement that the count does not close with H7 in the place of H8.
- *Found correct after an edit that the report gives:* fifteen places, eight corrections and seven additions. In the words of the report: "None of them changes Theorem E, a margin or a threshold of E-03 section 6." Those that touch this outline are the first statement of step 1; the bounds $b \le \pi D$ and $n \le c\,D^2 + 8c\,D$, which need $n \ge 2$; and the size of the error terms named above.
- *Not raised by the report:* the statements that E-03 restates without deriving them. These are the structure statement of step 3, the charging count of step 4 with its six inputs, a degree bound, the stability bounds, the roundness of step 5 and the bound for the rhombi on selected tracks. The referee compared each with its Lean statement and did not derive them either. In the words of the report, "as statements about every set with H1 to H8, in the words of E-03, they have no written proof in the workstream"; their Lean forms are compiled inside the chain of E-26.
- *How Stewart's proof depends on its hypotheses* (grade 1; read from the dependency data that E-01 saved and from the source). Every use of finite multiplicity, and of the minimality half of the definition of an optimal set, passes through five declarations, whose statements are the second half of H4, H5, H6, H7 and H8. Minimality also enters through the least diameter as a number: in H3, in "$D$ tends to infinity", in "$X$ is not contained in a line", and in one step that treats $D$ as a function of $n$. H3 enters through one lemma.
- *Numbers* (grade 1). The referee recomputed all constants, margins and thresholds of E-03 with a script of its own; they reproduce, except the size of the error terms named above. The hypotheses and the steps were evaluated on 124 saved sets: 3,397 evaluations of statements that do not use H3, with no failure.
- *Statements of the referee's own.* R1 to R3, that the proof needs neither H7 nor the second half of H4, are Lean-checked as Theorem 2.7.2. R4 (above), R5 and R6 are written proofs of grade 0.

The report lists fourteen groups of statements of E-03 that "the orchestrator can raise" to grade 2 (its section 11). The orchestrator raised them, with the corrections named at the head of this section.

## 7. Discrepancies between sources

This section records where two sources of the workstream disagree, and where a source is older than the files it describes. For each item it says which source this document follows. The orchestrator has been told of the items that bear on a claim. Items 1 to 18 were written for version 1 (state of 29 Nov 2026, 12:53 UTC) and are kept as a record: the times in them are times of 29 Nov 2026, and "this document" in them means version 1. Items 1, 2, 7, 13, 14, 16 and 17 have been overtaken since then: the row count for the skeleton and Theorem 4.4 are Lean theorems, the records of E-27 and E-28 have decisions, and `findings.md` states the open statement as (FP19). Item 18 was wrong in version 1 and is corrected here. Items 19 to 27 are new in version 2 (state of 30 Nov 2026, 22:15 UTC), and item 28 records the literature check of 22:26 UTC.

1. **`findings.md` and the Lean files on steps 3 and 4.** `findings.md` (state of 10:05; "Status" and section 4) lists H1, H2, H4 and H5 as Lean-checked for the skeleton, says that H6 and H8 are still to do, and counts two open gaps: (FP), and the rigidity of the skeleton, from which H8 was to come. `lean/README-skeleton.md` (status of 11:46) records H6 and H7 as Lean-checked as well, and H8 as Lean-checked for every contact-minimal set with $n \ge 3$ points, with no hypothesis on rigidity (Theorem 2.6.8). This document follows the README and the Lean files. The sources differ on the count of open gaps as well. `findings.md` has 2. `wave3-plan.md` (dated 12:35) has 1, the statement (FP19). The records `experiments/E-44.json` to `E-57.json`, which belong to that plan, carry 2 as the baseline of the count, and the records of the referees E-22 (12:23) and E-20 (12:37) say "Open gaps stay 2". This document follows `wave3-plan.md`, the latest statement of the orchestrator (section 1.1). The referee E-20 lists the sentences of `findings.md` and of other records that the Lean files have overtaken (`logs/E-20.md`, section 8.3). For the same reason the assignment of this document lists the row count, the connectivity H6 and Theorem E under Part II, and the document has them in Part I; Part II keeps the written proofs.
2. **The records of the checks of `lean/FreePointCountsBridge.lean` and `lean/FreePointCountsRowCount.lean`.** The header of the file says that `oma_local_check.py audit` passed on the join of ten files and that the sha256 values of the files are in `lean/README-free-point-counts.md` and in `logs/E-28.md`. The README (09:54) does not mention the file, and `logs/E-28.md` was not in the shared folder. The file reached the folder at 10:25, before the present version of `lean/SkeletonEHyp.lean` (10:48), which it uses. The same holds for `lean/FreePointCountsRowCount.lean`, which is in the folder since 12:09: its header reports `audit` on a join of sixteen files, names the same two places for the sha256 values, and gives no time and no computer. This document follows the two headers and states the reservation in sections 1.4, 2.5 and 4.2.
3. **On what the grade 3 of the large sets of files rests.** `lean/README.md` counts a file as Lean-checked if `oma_local_check.py lemmas`, `audit` or `final` passed on it, and also if a compile by hand ends with exit code 0 and shows only the three standard axioms for every theorem that is claimed. The ten files for the skeleton (755,075 bytes) have grade 3 by both clauses; the mode that passed on the joined file is `audit`, which leaves out the static rules of the site. The two Theorem E chains (1.76 MB each) have it by the second clause only, and so have the chains of E-29, each on one computer. None of these is a file that the checker of the site takes. The READMEs of sections 2.5 and 2.6 name the reports `logs/E-28.md`, `logs/E-27.md` and `logs/E-39.md`; the third is in the shared folder since 12:07, the first two were not. This document follows the READMEs and, for `lean/PointwiseStress.lean`, also the report.
4. **The size of $n$, letters and names.** The written reports E-02 and E-05 assume $n \ge 4$; the Lean theorems for the skeleton assume `3 ≤ n`. The reduction takes $N \ge 4$, so nothing depends on the difference. The reports use some letters differently from each other and from this document. E-05 and E-02 name the weights on unit pairs and on diametral pairs with opposite letters and take the quadratic form of the stress with opposite signs; the referee report E-43 writes $\lambda$ on the diametral pairs and $\mu$ on the unit pairs. E-03 writes $f$, $s$, $\Delta$ and $c_2$ for four counts of its proof, and $t$ for the number of diametral pairs. `lean/README-strict-stress.md` and `logs/E-19.md` write `s` for $\lvert S\rvert$. E-34 writes $\varphi$ for the number of bounded faces with at least 5 sides and $\delta$ for a number that belongs to one face. The name (R) has three meanings: in E-02 it is the rigidity criterion of its C11; in E-34 it is the count $m + k = 2\lvert S\rvert - 3 + s$; in this document it is the statement of section 1.3. This document uses the notation of section 0.5, and $\lambda$ on unit pairs, $\mu$ on diametral pairs, as the Lean definition `E99.Skeleton.HasPointwiseStress` does.
5. **Statements in words and in Lean.** (a) `findings.md` states H4 as "every hull point is an endpoint of a diametral pair"; the Lean field `boundary` speaks of every point of $X$ on the topological boundary of the convex hull and does not require the partner to be a different point (section 2.7). (b) The written version of Theorem E has at least $n - 1 - 2\pi D$ rhombi, the Lean lemma `rhombi_card_ge` has $n - 6\pi D$ (section 3.3). (c) `findings.md` gives the total face excess as "at most about $2\pi D$". The Lean-checked bounds are $8\pi D$ without further hypotheses, $4\pi D$ with the connectedness H6, and $2\pi D$ with the row count H8 as a hypothesis (Theorem 2.5.5). The connectedness and the row count are Lean-checked themselves, and since 12:09 a Lean file states the bound $2\pi D$ without a hypothesis (Theorem 2.5.7(i)). (d) `findings.md` quotes "a face that holds a free point has at least 7 sides" from the written report E-04; it is Lean-checked meanwhile (Theorem 2.5.6). This document follows the Lean statements.
6. **A miscount in a comment.** The top comment of `lean/DensityBound.lean` speaks of five declarations taken from Stewart's `Core01.lean`; `lean/README-density-euler.md` lists six and says that the comment is wrong. This document follows the README.
7. **`secondOrder_extension`.** `findings.md` (section 4, item 3) says that Stewart's lemma `secondOrder_extension` "is not in our Lean files". Since 10:44 it is, as `E99.SecondOrder.secondOrder_extension` in `lean/SkeletonSecondOrderB.lean`. Since 11:33 it is joined with `lean/SkeletonEHyp.lean` through `lean/SkeletonGlue.lean` and `lean/SkeletonMain.lean` (grade 3, one computer, over the size limit of the site). The row count that comes from it needs neither Izmestiev's theorem nor $\varphi = 0$ (section 1.3). This document follows `lean/README-skeleton.md`.
8. **Theorem E with seven hypotheses.** `findings.md` lists "H7 and the second half of H4 are not needed" as an interim claim of the referee E-22 at grade 1. It is Lean-checked meanwhile (`Erdos99.theoremE7`, Theorem 2.7.2; grade 3, one computer). `lean/TheoremE7/README.md` says that nobody has refereed the comparison of the Lean fields with the hypotheses of `logs/E-03.md`; the referee reports `logs/E-21.md` and `logs/E-22.md` (the second in the shared folder since 12:22) made that comparison and found no difference. This document states both. `findings.md` has the claim in two wordings: "are not needed" (line 16) and "follow from the other hypotheses and can be dropped" (line 86). The report of E-22 (its section 9, part C) says that the second wording is more than it showed: the proof does not need the two hypotheses, and whether they follow from the other seven for a given set is not decided. `logs/E-21.md` names a set with H8 and without H7, and a set with the field `fan` and without the field `boundary`. This document writes "are not needed" (Theorem 2.7.2).
9. **Where the grade 2 decisions are recorded.** `findings.md` (10:05) has no statement of grade 2 from E-02 or E-04. The records `experiments/E-02.json` and `experiments/E-04.json` say that the orchestrator accepted the referee reports `logs/E-21.md` (at 11:10) and `logs/E-23.md` (at 11:25) and raised the statements listed in section 1.4 to grade 2. This document follows the records. For C8, C9, C11, the rigidity criterion and two parts of C12 of E-02 the grade 2 is conditional on Stewart's two Lean statements; these are Lean-checked in files of the workstream since 10:44, and no record says whether the condition now counts as met. For Lemma F and the items S14 to S17 of E-04 the record `experiments/E-04.json` keeps grade 0 "until a second agent confirms the paragraph E3 that the referee supplied". `wave3-plan.md` (section 4) says that the reading of that paragraph by the referee E-40 "counts as the second confirmation". The record is unchanged, and neither source says that these items now have grade 2. This document states both (section 1.4). Two more referee reports agree with the reports they examined, and no decision is recorded: `logs/E-43.md` for E-14 (the record `experiments/E-14.json` still has grade 0) and `logs/E-40.md` for the written proofs of E-35 (the record `experiments/E-35.json` has grade 0 for them "until refereed in Wave 3"). For these this document writes "grade 0, with a referee report that agrees".
10. **"No void lies inside a sheet".** `findings.md` (section 4) quotes from `logs/E-35.md` that in the 792 triangle-free local minimizers for $n \le 60$ no void lies inside a sheet. `logs/E-41.md` states that these data are no evidence for it: 757 of the 792 sets have no rhombus at all, none has more than 16, and one set (`n038_00`) has a void with no vertex on the outer face. `logs/E-34.md` adds that in the 16 sets with a void that holds free points and further faces, 13 voids have no side on the outer boundary. This document quotes the reports (sections 5.2 and 5.3) and draws no conclusion.
11. **Numbers that changed after `findings.md`.** (a) `wave2-plan.md` expected that a share $\varepsilon$ of free points forces a face with about $1.3\,\varepsilon D$ sides and did not name the outside of the skeleton. `logs/E-30.md` has more than $\pi\varepsilon D$ sides for the bounded faces and adds a second case, the bays (section 5.2). (b) `findings.md` quotes `logs/E-33.md` with 37 rings and gaps from 0.03 to 0.15; the versions since 11:39 have 76 rings and gaps from 0.0228 to 0.1573, and the report is still marked as partial (last update 12:42; section 5.3). This document follows the reports.
12. **Clocks.** The times in this document are UTC times as the sources give them. They are not all read from one clock. `findings.md` carries the status time 10:05 and was in the shared folder at 09:54 by the clock of the computer on which this document is written. The record `experiments/E-04.json` names a decision of 11:25 and was in the folder at 11:04 by that clock; the records `experiments/E-44.json` to `E-55.json` name an assignment of 12:40 and were in the folder at 12:25, and `wave3-plan.md` is dated 12:35 and was in the folder at 12:25. So a time taken from `findings.md` or from a record names a state and is not an exact time. The stamp of this document is taken from the clock of that computer.
13. **Records that are behind the files.** The records of E-27 and E-28 have the status "running" and the note "No result yet", while their Lean files are in `lean/` (sections 2.5 and 2.6); their reports `logs/E-27.md` and `logs/E-28.md` are not in the folder. The records of E-29, E-33 and E-36 say "No result yet", while a first or partial report of each is in `logs/`. The record of E-38 says the same, while its final report is in `logs/` since 12:11. The records of E-20, E-22, E-30, E-34, E-39 and E-40 to E-43 contain the report of the agent and still have the status "running"; no decision of the orchestrator is recorded in them. `wave3-plan.md` (section 3) counts E-20, E-22 and E-38 among the experiments that are still running; their final reports are in `logs/` (12:37, 12:22 and 12:11). The report in `experiments/E-39.json` gives the count of open gaps as 1 "if this result and E-27's composition are adopted" (item 1). This document takes the content from the reports and the files, and the grades from the records where a decision is recorded.
14. **`logs/E-29.md` and the Lean state.** (a) The report (version 1 of 11:45) says that H8 for the skeleton of a minimizer "is not known", and quotes `findings.md` for it. H8 is Lean-checked since 11:33 (Theorem 2.6.8(i)). (b) The Lean files of the report are in `logs/E-29-files.zip` only: there is no copy in `lean/`, and no README in `lean/` describes them. (c) The chains of E-29 keep the names of the Theorem E chain for changed statements: in the file `lean/v2/RobustE/Interface.lean` of the zip, `Erdos99.EHyp` is a structure whose field `density` has the deficit, and `Erdos99.theoremE` in `Main.lean` is the theorem for that structure. So these names do not mean what they mean in `lean/TheoremE/` (section 2.7). This document quotes the statements of E-29 by the names `theoremE_deficit`, `theoremE_skeleton` and `theoremE_skeleton_surplus`, which occur only there. Section 4.4 uses the third and compares the two versions of `Interface.lean`: they differ in four places and nowhere else. (d) `wave3-plan.md` (section 1) counts the theorem of E-29 among the Lean-checked parts of the reduction. The record `experiments/E-29.json` has no result, the report is marked as still being extended, and the chain was compiled once, on one computer. This document gives the grade as "3 according to its report" (step 5d of section 1.4).
15. **"(FP) may be too strict to be true".** `logs/E-39.md` (section 9) says that (FP) in its exact form "may be too strict to be true", and names the caution of `wave2-plan.md`, section 1, and E-29. The caution of the plan is about the best sets found numerically. They contain unit triangles, and (FP) does not speak about them (section 1.2, second remark). By Theorem 2.1.2, (FP) holds whenever the target holds; so (FP) can fail only if the target fails. This document keeps (FP) in the exact form, because that is the hypothesis of the Lean theorems of section 2.6, and reports the weaker form of E-29 in section 5.1.
16. **The referee reports `logs/E-20.md`, `logs/E-22.md` and `logs/E-38.md` against other sources.** (a) `logs/E-22.md` (section 13, item 4) names `density` (H3) and `rowCount` (H8) as the open statements for the skeleton. H8 is Lean-checked since 11:33 (Theorem 2.6.8(i)); that sentence of the report is older than the file. (b) The report corrects `logs/E-03.md` at eight places and adds to it at seven (its section 9); `logs/E-03.md` is unchanged (version 6). Where this document quotes E-03 on one of these points it follows the referee and says so: the first statement of step 1 of section 3.3, the remark on the row count in step 3, and the size of the error terms. (c) Grades. `logs/E-38.md` says that its three statements "are at grade 2 once E-20 confirms those inputs". `logs/E-20.md` confirms them and lists the statements of E-05 that "may be used at grade 2". `logs/E-22.md` lists statements that "the orchestrator can raise" to grade 2. No record has such a decision: `experiments/E-03.json` and `experiments/E-05.json` have grade 0 for the written proofs, the records of E-20 and E-22 hold the reports of the referees and no decision, and the record of E-38 has no result. This document writes "grade 0, with a referee report that agrees" for E-03 and "grade 0, with two referee reports that agree" for E-05. (d) The record of E-19. The referee E-20 (its section 8.3) names a sentence of `experiments/E-19.json` as wrong: "so Theorem 2 of E-05 no longer depends on the external lemma [S]". The Lean theorem of E-19 is the class form (section 2.4). Theorem 2 of E-05 is the pointwise form, and its Lean proof rests on Stewart's theorem (Theorem 2.6.8). This document follows the referee.
17. **The open statement: (FP) or (FP19).** `findings.md`, `wave2-plan.md` and the Lean theorems of sections 2.5 and 2.6 have the open statement in the form (FP). `wave3-plan.md` (dated 12:35) has it in the weaker form (FP19) and says that the experiment E-45 "joins the three bodies into one Lean theorem"; no file of E-45 was in the shared folder when this version was written. The plan states "(FP19) implies the target" without a proof. The argument of section 4.4 was written for this document from the Lean statements and has grade 0. This document gives both forms (section 1.2) and both reductions (sections 4.1 and 4.4).
18. **The size limit of the site (corrected in version 2).** Version 1 said here that the record `experiments/E-55.json`, which describes its task as one file that "stays below 4,096 KiB", disagrees with `setup-notes/lean-and-site.md` ("At most 512 KiB, UTF-8"). They do not disagree. Both numbers are rules of the site, for different kinds of file. 512 KiB (524,288 bytes) is the limit for every file. The site also keeps a list of large proofs with up to 4,096 KiB per entry, and that list is read only for the complete proof of a problem of the catalogue. A step file and a reduction file stay at 512 KiB (`findings.md`, section 4.5; sections 1.5 and 4.5 of this document).
19. **What the site accepts as a reduction, and the size of the file.** An earlier partial report of E-55 had concluded that the joined chains "can go to the site only as part of a complete proof of the target, never as a reduction '(FP19) implies the target'". For the statement of the reduction the file of E-45 shows the opposite: `lean/Reduction/site/Erdos99.erdos_99.R3.lean` has four hypotheses and a proof of the target from them, and the scripts of the site accept it on two computers (section 4.5). What stays over the limit is the Lean proof of the hypotheses H2 and H3 as step files. The notes of the task TASK-5 give the size of the reduction file as 14,061 bytes; the file in the shared folder has 14,975 bytes, as `findings.md` says. This document follows the file.
20. **Records and descriptions that are older than the files.** (a) `experiments/E-45.json` and `experiments/E-29.json` say "No result yet", and `logs/E-45.md` is a partial report of 19:40 UTC on 30 Nov 2026; the Lean files of both experiments are published and were compiled (sections 2.8 and 4.4). This document describes the files. (b) `lean/Reduction/Main.lean` names a description `lean/Reduction/README.md`, which is not in the shared folder. (c) `lean/Reduction/site/README.md` (21:44 UTC) describes an archive that contains files for the pull request #153450 and a script `site_check.sh`; the archive `lean/Reduction/Reduction-chain.zip` in the shared folder is of 21:09 UTC (711,427 bytes) and does not contain them. (d) The chain that proves `target_of_FP19` has 20 modules; the archive and `modules.json` have 25, of which 5 belong to the file for the site. The task notes and `findings.md` speak of 20 modules, the log of E-64 of 25. Both are right. (e) `findings.md` says that the two files of the fallback route were accepted on a second computer and speaks of two reductions; the README of E-45 knows of a second check of the reference file only and says that one file is to be sent. The plan of the liaison (`setup-notes/submission-plan.md`, 22:06 UTC) records the second check of all three route files and names two files for the fallback. This document follows the plan and `findings.md`. (f) The final report of E-44 (Part 1) calls `target_of_FP19` "written and not compiled"; the theorem was compiled at 20:14 to 20:16 UTC. (g) The plan of the liaison (section 9, point 10) notes that one sentence in the header comment of the four reduction files reads the wrong way round ("`H1` is not weaker than the target: it follows from the target"). The Lean text is not affected.
21. **How many gaps are open.** `findings.md` and the task notes count one open gap, (FP19). The final report of E-44 counts two, and several records of 30 Nov 2026 carry the line "open gaps stay 2": they count against the baseline of 2 and say that the report closes none. This document follows `findings.md`: one statement is open, (FP19), and it is equivalent to the target.
22. **The range of the relocation lemma.** The Lean statement (Theorem 2.5.3) covers places within distance $D$ of the other points only. Version 1 of this document and earlier versions of `findings.md` stated it without that limit. The written form, L4 of `logs/E-16.md`, has the same limit in its definition. `findings.md` has the limit since its version of 21:33 UTC on 30 Nov 2026. Resolved.
23. **The thresholds 66 and 4, and what they rest on.** (a) The number 66 rests on $k \le h$, the theorem of Hopf and Pannwitz, which is a theorem of the literature and not a Lean result of the workstream. The report of E-30 had called it Lean-checked; its referee E-47 corrected that (Edit 2 of its section 5), and `findings.md` (section 4.2) says "literature, not Lean". The experiment E-68 was assigned to prove it in Lean and had no report at the cut-off. (b) `wave3-plan.md` cites Corollary 7.1 of E-42 next to Theorem 12 of E-30 for the number 66; according to the referee, Theorem 12(c) of E-30 is the statement to cite. (c) "A bay with more than 3 steps" and "a bay with at least 4 steps" are the same. (d) `findings.md` (section 4.2) quotes the referee's own sharper pair with Lean hypotheses only as "35 sides or 6 steps"; the number 33 of section 5.2 of this document belongs to another statement, Theorem 12(c) for sets in which no bay has more than 3 steps. The statements differ; they do not contradict each other.
24. **A grade in `findings.md`.** Earlier versions of `findings.md` held the thresholds of E-30 and the four types of E-34 at "grade 0 until E-47 and E-48 report". Both referees have reported, the records raise the statements to grade 2, and `findings.md` says so since 21:33 UTC. Resolved.
25. **"No void lies inside a sheet" (item 10 continued).** `findings.md` (section 4.2) still says that in the 792 triangle-free local minimizers for $n \le 60$ no void lies inside a sheet. Item 10 gives the statement of `logs/E-41.md` on this. The second partial report `logs/E-53.md` (22:08 UTC) has the headings "Such sets exist as local minimizers for n ≤ 203" and "None of them is a minimizer", for complete sets with an interior void. The referee E-48 found that one patch of the tables of E-41 (6 × 6, t = 3°, E = 4°) is not a set with minimum distance 1; according to the referee no lemma depends on it. This document follows the reports (section 5.2).
26. **Rings against other sets: which numbers are final.** (a) `findings.md` (21:33 UTC) used the interim rings of E-56 and said that lattice discs beat the large rings. Its version of 22:08 UTC withdraws that and says that above $K = 301$ the comparison is open. (b) The second final version of `logs/E-56.md` (22:06 UTC) has the exact best lattice discs and the enlarged lattice sets, which are ahead of its rings at all 14 sizes. `findings.md` (22:08 UTC) does not use it yet; a message of the orchestrator to the author of this document (22:15 UTC) names these numbers as the final ones. This document follows the report of E-56 (section 5.5). (c) `findings.md` (22:08 UTC) gives "lattice disc minus ring" at $K = 5001$ as $-23$, from the referee E-61, whose report is not in the shared folder. The report of E-56 has $-22$ for the exact best disc; its first final version had $-24$, from a random search. (d) At $K = 101$ the best full ring found is the ring of E-54 (947 points). It is 2 points ahead of the enlarged lattice set of E-56 (945 points) and 3 points behind the set of E-54 without a ring (950 points). So "an explicit set has more points than the best ring found, at all 14 sizes" is true with the lattice sets of E-56 for its own rings, and with the set of E-54 at $K = 101$. (e) The number $0.425 \pm 0.007$ for the wall excess is marked by its author (E-51) as a judgement of grade 0; the measured values behind it have grade 1. (f) The final report and the record of E-44 still carry the statement on lattice discs.
27. **Smaller disagreements of 30 Nov 2026.** (a) The note of E-52 on the literature reads 1365 points from a published table of disc packings at $K = 121$. The final report of E-54, which is later, keeps 1363 for the table and for its own set. The table is not monotone, and the two reports read it in different ways. This document quotes the set of E-54 (6 points more than the ring). (b) `findings.md` gives the lead of the best sets over the rings for $K$ = 101 to 301 as 6 to 19 points. The own set of E-54 at $K = 101$ leads by 3; the 6 uses the entry of the table. (c) `GUIDE.md` names two authors who doubted the conjecture; the note of E-52 names three. Both counts are in print (item 28(e)). (d) The referee E-63 found that the report of E-49 printed four constants rounded to the unsafe side (0.005903, 0.0901, 2.276 and 3.63; correct are 0.005902, 0.0900, 2.275 and 3.6276), and that the archive of E-33 has ten more ring files than when E-49 ran (186 against 176). This document uses the corrected constants. (e) Reports and records carry the times of different clocks. The referee E-63 notes that the clocks of the agents and of the orchestrator differ by about half an hour.

28. **The literature check of version 1** (`writeup/literature-check.md`, 30 Nov 2026, 22:26 UTC, by the agent of the literature search E-52). It compared every statement of version 1 about the literature with the sources or with the digests of the research library, and found six statements to correct and eight without a source. Version 2 applies all of them. What was wrong in version 1, and not only without a source: (a) the definition of a ring in its section 5.3 ("every vertex is an endpoint of a diametral pair") did not imply the diameter $d_K$. The diameter is now part of the definition, and section 1.1 is corrected in the same way. (b) Bateman and Erdős ask whether $D(n+1) > D(n)$ for $n \ge 3$, not for all $n$. (c) Version 1 called the facts on single values of $n$ "refereed literature". The values of $D(n)$ for $n$ = 4, 5, 6 are stated in the paper of 1951 without a proof, and that some minimizer with 8 points has no unit triangle is a computation of the research library; the paper of Bezdek and Fodor does not mention triangles. (d) The isodiametric inequality is Bieberbach's; Stewart's are its Lean proofs. (e) Erdős named two doubters in 1994 and three in 1995, and the offer changed; `GUIDE.md` and version 1 had the form of 1994 only. (f) The bound of Hopf and Pannwitz is now cited from Erdős (1946), because nobody in the workstream read the notes of 1934 and 1935. Two points where this document does not follow the wording that the check proposes: (g) the check reads the curved hexagonal packings of Lubachevsky and Graham "as full rings with $K = 6k$ sides". Their outer layer is a regular polygon with an even number of unit sides, whose diameter is larger than $d_K$. By the corrected definition (a) it is not a ring, and section 5.3 says so. (h) The check proposes the sentence that $k \le h$ is "literature and not Lean-checked". At 22:31 UTC a Lean file with this statement appeared (`lean/HullCounts.lean`, E-68; one computer, no second check). Sections 5.2 and 5.4 report both.

29. **The late facts and the body of this document.** The message of the orchestrator of 22:50 UTC, given under "Late facts" at the head of the first file, is later than every other source, and this document follows it. The body was written for the state at the cut-off and differs from the message in these places. (a) Sections 1.1, 1.3, 1.4, 4.3 and 4.4 say "grade 3 on one computer" of the reduction chain. By fact 3 it is compiled on two computers. When version 2 was written, `lean/second-check/chain-check.md` was still the first version of 22:32 UTC, with two checks on the compiled modules running, and the records `experiments/E-45.json` and `experiments/E-64.json` were `running`. (b) Sections 1.4, 5.2 and 5.4 and item 23 give the thresholds 66 and 4 at grade 2 and the thresholds 68 and 13 at grade 0. By fact 4 the thresholds 68 and 13 are refereed without an error. (c) Sections 1.4, 5.2, 5.3 and 5.4 give grade 0 to the written statements of E-32, to the additions of E-48, to the written arguments of E-44 and to Lemmas 1 to 3 and Theorems W and R of E-50. By fact 5 their referees found no error in the written proofs. The records of 22:49 UTC decide this. `experiments/E-32.json`, `E-47.json`, `E-48.json` and `E-50.json` carry validity 2 for the statements that the reports E-58, E-59, E-60 and E-62 list as checked and correct; Corollary 6.7′ of E-48 is conditional on the strict convexity of the bounded faces (S14 of E-04; grade 2, not Lean-checked). `experiments/E-44.json` keeps validity 1: the statements of E-44 that E-61 lists as correct after its edits are read by a referee and are not raised to grade 2. What the referees did not check, and what they added themselves, stays at grade 0. (d) Fact 1 says that the step file for H3 was accepted on two computers. According to `lean/second-check/site-check-R3.md` (version 2, 22:42 UTC), the two files of 500,912 bytes, which carry a header with the credits, were checked on the computer of the liaison only, and the file without the header (498,993 bytes, written for the name `Erdos99.erdos_99.R3.H3`) was accepted on the computer of E-55. The files differ in the import line, the header, two lines of the last proof and the last line. (e) Fact 1 gives about 1.78 MB for the proof of H2; `lean/Reduction/site/H3-step-files.md` gives 1,762,547 bytes. (f) Section 4.5 and items 19 and 20 describe the file `Erdos99.erdos_99.R3.lean`. By fact 2 and by `setup-notes/submission-plan.md` (version 3, 22:44 UTC) that file is not sent. The two files that are filed, `lean/Reduction/site/Erdos99.erdos_99.R2.H1.R1.lean` and `lean/Reduction/site/Erdos99.erdos_99.R2.H2.R1.lean`, were compared with section 4.5 by the referee (`writeup/referee-v2-lean.md`): their four definitions are letter for letter those quoted in section 4.5.

## 8. Change log (continued): the sources at the cut-off

The first 12 hexadecimal digits of the sha256 of each file. Text files are taken from a copy of the shared folder made at 22:15 UTC on 30 Nov 2026; archives are taken from the shared folder when this version was built. A file marked "after the cut-off" is the literature check or one of the files of the last paragraph of section 5.4, taken from the shared folder when this version was built. "Not in the shared folder" marks a file that a README, a record or `findings.md` names and that this document could not use.

| File | sha256 (first 12 digits) |
|---|---|
| `GUIDE.md` | `b95da2223280` |
| `findings.md` | `707d41810b54` |
| `wave2-plan.md` | `52d0b150a35c` |
| `wave3-plan.md` | `942e1ec0f085` |
| `plan.md` | `0fb1879ead9f` |
| `lean/README.md` | `e1dd6f82bc8f` |
| `lean/README-toolbox.md` | `3c8e14dbd229` |
| `lean/README-contact-minimal.md` | `54c85250e957` |
| `lean/README-upperbound.md` | `bf3fc7b9e7e2` |
| `lean/README-density-euler.md` | `e38d8177c999` |
| `lean/README-strict-stress.md` | `6a546c00207d` |
| `lean/README-free-point-counts.md` | `788c7f5061a7` |
| `lean/README-skeleton.md` | `bb8782009463` |
| `lean/README-pointwise-stress.md` | `06268d4cd963` |
| `lean/README-theoremE7-robust.md` | `1eb38e5ad29b` |
| `lean/TheoremE/README.md` | `24f1df6602cb` |
| `lean/TheoremE7/README.md` | `f9e60077b62c` |
| `lean/OneFile/README.md` | `bde7a9f1f763` |
| `lean/ToolboxStatementAudit.lean` | `ac6a0b562331` |
| `lean/ContactMinimal.lean` | `62eb779e0a79` |
| `lean/UpperBound.lean` | `4be02a8f3574` |
| `lean/DensityBound.lean` | `1ed7a000d6c6` |
| `lean/EulerFormula.lean` | `6fe6f1c229ca` |
| `lean/StrictStress.lean` | `39f0300af388` |
| `lean/FreePointCounts.lean` | `eae7addf36c9` |
| `lean/FreePointCountsBridge.lean` | `887bf542267d` |
| `lean/FreePointCountsRowCount.lean` | `012e2d72ffde` |
| `lean/SkeletonRelease.lean` | `c3b7be66b457` |
| `lean/SkeletonEHyp.lean` | `bb2da7d59beb` |
| `lean/SkeletonSecondOrderA.lean` | `fa6773b17632` |
| `lean/SkeletonSecondOrderB.lean` | `6bf3d5eda3be` |
| `lean/SkeletonGlue.lean` | `14b05dc9c71f` |
| `lean/PointwiseStress.lean` | `4532c6f52250` |
| `lean/SkeletonMain.lean` | `686b3d7d4c80` |
| `lean/SkeletonChain.zip` | `cf9a9d721e37` |
| `lean/TheoremE/Interface.lean` | `dea1cd66f0f2` |
| `lean/TheoremE/Main.lean` | `f879c9a8150d` |
| `lean/TheoremE/SquareExample.lean` | `c29a0d5415ee` |
| `lean/TheoremE/TheoremE-chain.zip` | `322913980f0c` |
| `lean/TheoremE7/Interface7.lean` | `43680aa0c96e` |
| `lean/TheoremE7/Main.lean` | `4b0a56c246ee` |
| `lean/TheoremE7/SquareExample.lean` | `f8dc51d32783` |
| `lean/TheoremE7/TheoremE7-chain.zip` | `697be993c9a7` |
| `lean/TheoremE7Robust.zip` | `340d7fd4eeb0` |
| `lean/R2.lean` | `7d08a62b3867` |
| `lean/oma_local_check.py` | `2f86be12f47c` |
| `lean/Reduction/Main.lean` | `469db636ff4f` |
| `lean/Reduction/RobustMain.lean` | `1dee0d8469ac` |
| `lean/Reduction/RobustInterface.lean` | `c8afcce82011` |
| `lean/Reduction/SiteCheck.lean` | `acd6439cb7e9` |
| `lean/Reduction/StepH2.lean` | `6a1215e944bd` |
| `lean/Reduction/StepH3.lean` | `5aa0b738fd4c` |
| `lean/Reduction/StepH4.lean` | `de7b0a798a82` |
| `lean/Reduction/modules.json` | `8b60f06fb05d` |
| `lean/Reduction/Reduction-chain.zip` | `68321ff17c9d` |
| `lean/Reduction/site/README.md` | `9c2a50dd1b70` |
| `lean/Reduction/site/Erdos99.erdos_99.R3.lean` | `6473c2fda7d3` |
| `lean/Reduction/site/Erdos99.erdos_99.R3.H2.R1.lean` | `9b9308ac991c` |
| `lean/Reduction/site/Erdos99.erdos_99.R2.H1.R1.lean` | `c4af8ae45a43` |
| `lean/Reduction/site/Erdos99.erdos_99.R2.H2.R1.lean` | `4b6262a08015` |
| `lean/second-check/site-check-R3.md` | `8127a0b09590` |
| `logs/E-01.md` | `eb2fa0f4e777` |
| `logs/E-02.md` | `ff4deb2cd3c3` |
| `logs/E-03.md` | `19d2ae72e259` |
| `logs/E-04.md` | `a1c40aed7b9d` |
| `logs/E-05.md` | `904c4428d1b3` |
| `logs/E-06.md` | `4d63fca4f1f5` |
| `logs/E-09.md` | `f281044aae43` |
| `logs/E-13.md` | `36bd287499d0` |
| `logs/E-14.md` | `7b1772ccf194` |
| `logs/E-16.md` | `6c3f933621e8` |
| `logs/E-17.md` | `23993924aa7b` |
| `logs/E-18.md` | `9357aab74d41` |
| `logs/E-20.md` | `fdd365aec50d` |
| `logs/E-21.md` | `b0e8a096a511` |
| `logs/E-22.md` | `446ff237e26e` |
| `logs/E-23.md` | `f69e4be9a03b` |
| `logs/E-24.md` | `e84283301420` |
| `logs/E-26.md` | `4fc39cf995a4` |
| `logs/E-27.md` | `eb83c7d4bbea` |
| `logs/E-28.md` | `e40bd85deb58` |
| `logs/E-29.md` | `53830189f93e` |
| `logs/E-30.md` | `5dfbc7c8f4e8` |
| `logs/E-31.md` | `01c8e6928faa` |
| `logs/E-32.md` | `570d587591cc` |
| `logs/E-33.md` | `b4fce662ac81` |
| `logs/E-34.md` | `36f2f26c3f63` |
| `logs/E-35.md` | `1f677b1edc06` |
| `logs/E-36.md` | `6f00bb8495a8` |
| `logs/E-37.md` | `8034d425ad74` |
| `logs/E-38.md` | `966c80a944f3` |
| `logs/E-39.md` | `0fd5f44db57d` |
| `logs/E-40.md` | `c510babe0f12` |
| `logs/E-41.md` | `e037b5cac60d` |
| `logs/E-42.md` | `7bfeb2c83aba` |
| `logs/E-43.md` | `f456732c3261` |
| `logs/E-44.md` | `bcecde7162bf` |
| `logs/E-45.md` | `ee6834e246d3` |
| `logs/E-47.md` | `2900af9e0258` |
| `logs/E-48.md` | `281053e1870e` |
| `logs/E-49.md` | `e4933f4b6f37` |
| `logs/E-50.md` | `f8f2d37ab908` |
| `logs/E-51.md` | `e491bf8da2f4` |
| `logs/E-52.md` | `55ad828ef7bd` |
| `logs/E-53.md` | `9324c35edbdb` |
| `logs/E-54.md` | `11d9fcb5be57` |
| `logs/E-55.md` | `2185986781af` |
| `logs/E-56.md` | `7d94f1cf9ac8` |
| `logs/E-57.md` | `27dd52b264f1` |
| `logs/E-62.md` | `c5e212d49711` |
| `logs/E-63.md` | `d54ba30abb80` |
| `logs/E-64.md` | `5e0807c26b24` |
| `logs/E-29-files.zip` | `19e4045fd2cc` |
| `experiments/E-02.json` | `6724438f66c1` |
| `experiments/E-03.json` | `2f3947f79167` |
| `experiments/E-04.json` | `2f3bc670dadd` |
| `experiments/E-05.json` | `6caa0ae1e0eb` |
| `experiments/E-14.json` | `87e28867f5d3` |
| `experiments/E-19.json` | `2b4a250b55da` |
| `experiments/E-20.json` | `23d6f88d390f` |
| `experiments/E-22.json` | `19cb926b0fae` |
| `experiments/E-27.json` | `9b623b8275b4` |
| `experiments/E-28.json` | `a04de58247bb` |
| `experiments/E-29.json` | `6f66f31c649c` |
| `experiments/E-30.json` | `b007cf398477` |
| `experiments/E-34.json` | `9bf0d47581fe` |
| `experiments/E-35.json` | `4139307ca84f` |
| `experiments/E-38.json` | `b4e4989683bf` |
| `experiments/E-39.json` | `d85a0cbe910b` |
| `experiments/E-41.json` | `9b5e12886a14` |
| `experiments/E-42.json` | `3c78625b5a58` |
| `experiments/E-45.json` | `9d1ba05060a8` |
| `experiments/E-46.json` | `232d658965dc` |
| `experiments/E-49.json` | `4844aa9a9c4c` |
| `experiments/E-50.json` | `f00355fa0689` |
| `experiments/E-55.json` | `41519163b45b` |
| `experiments/E-56.json` | `37ac1188f918` |
| `experiments/E-62.json` | `4fc190a6cc84` |
| `experiments/E-64.json` | `d736982ca3ec` |
| `setup-notes/lean-and-site.md` | `fc3e10f786fc` |
| `setup-notes/submission-plan.md` | `c60afdd8c546` |
| `setup-notes/competing-reductions.md` | `ebb8bcf72620` |
| `setup-notes/github-access.md` | `76fad97efe2a` |
| `setup-notes/large-file-question-draft.md` | `90050962815c` |
| `research/INDEX.md` | `74194fc2f248` |
| `research/prior-attempts/README.md` | `f6395eb4fc1c` |
| `research/prior-attempts/das-zenodo-22768362.md` | `af65e6382226` |
| `research/prior-attempts/lefttosolve-site-r1-r2.md` | `1d8b88b19b75` |
| `research/packing-density/README.md` | `f27c34e8908d` |
| `research/packing-density/erdos-statements.md` | `fc475a60308c` |
| `research/packing-density/bateman-erdos-1951.md` | `694290635118` |
| `research/packing-density/bezdek-fodor-1999.md` | `823063787665` |
| `research/asymptotics/bounds.md` | `173279af76eb` |
| `research/rigidity/izmestiev-0704.0349.md` | `729bad49dee8` |
| `research/rigidity/hopf-pannwitz-diameter-graphs.md` | `740caa31b9bc` |
| `research/boundary-terms/README.md` | `2f9830b065cd` |
| `research/boundary-terms/statements.md` | `9bd941ab71f0` |
| `research/boundary-terms/numerics.md` | `226a4252864d` |
| `wave1/roster.md` | `13ce04046754` |
| `tasks/TASK-4/task.json` | `25554f869894` |
| `tasks/TASK-5/task.json` | `b95eb5fefe92` |
| `writeup/literature-check.md`, after the cut-off | `dfe636a6544b` |
| `lean/second-check/chain-check.md`, after the cut-off | `45b8e68112ef` |
| `lean/HullCounts.lean`, after the cut-off | `6914de8c6df5` |
| `logs/E-36.md`, after the cut-off | `b63533821019` |
| `logs/E-45.md`, after the cut-off | `c5a5bb3eb556` |
| `logs/E-53.md`, after the cut-off | `f2aa716824eb` |
| `logs/E-55.md`, after the cut-off | `637ec00821ad` |
| `logs/E-57.md`, after the cut-off | `0f8a5c243b14` |
| `logs/E-58.md`, after the cut-off | `1e2bcdd7d852` |
| `logs/E-59.md`, after the cut-off | `b755e38af916` |
| `logs/E-60.md`, after the cut-off | `0105c5c64456` |
| `logs/E-61.md`, after the cut-off | `e832d72ff2f6` |
| `logs/E-62.md`, after the cut-off | `b15d15614186` |
| `logs/E-65.md`, after the cut-off | `245a1d8fef5a` |
| `logs/E-66.md`, after the cut-off | `7140dd363080` |
| `logs/E-67.md`, after the cut-off | `28a29ab4783b` |
| `logs/E-68.md`, after the cut-off | `0026e7d8d333` |
| `logs/E-69.md`, after the cut-off | `993d7bf16c5f` |
| `setup-notes/submission-plan.md`, after the cut-off | `b4df3768f10e` |

**Version 3.** The table above is that of version 2 (built at 22:56 UTC on 30 Nov 2026) and is not changed. Version 3 used in addition the validity in every record `experiments/E-NN.json` and the files of the next table, as they stood when it was built.

| File | sha256 (first 12 digits) |
|---|---|
| `writeup/referee-v2.md` | `2bab4f757ae1` |
| `writeup/referee-v2-lean.md` | `27681e0a9a53` |
| `logs/E-45.md` (for the correction in its line 321) | `6ae9ac77157c` |
| `lean/second-check/chain-check.md` | `209d97514e29` |
| `experiments/E-32.json` | `f217647b13d5` |
| `experiments/E-44.json` | `04d7a0821ac5` |
| `experiments/E-47.json` | `bace8a112a1e` |
| `experiments/E-48.json` | `a751c384ede5` |
| `experiments/E-50.json` | `bf33605d7ab8` |
| `experiments/E-64.json` | `d736982ca3ec` |
| `lean/public/TREE.md` | `cbc1e99865ad` |
| `setup-notes/github-access.md` (only the two pull-request numbers in its section 10) | `919720fb61e2` |

## 9. Appendix: the first-order rigidity of the skeleton

**This appendix is not part of the reduction.** Until 11:33 UTC on 29 Nov 2026 the row count H8 for the skeleton was to come from a statement on first-order rigidity, (R) below. Since then the row count is a Lean theorem that uses no rigidity (Theorem 2.6.8(i); section 1.3). `wave3-plan.md` (section 4) says: "First-order rigidity of the skeleton (E-05, E-37) is no longer on the route: the row count is Lean-checked without it", and that no new work is built on E-05. The material is kept here for two reasons. It is the only source of the *equality* $m + k = 2\lvert S\rvert - 3 + s$, which some written reports on (FP19) quote (section 9.4). And it says what can move near a contact-minimal set: only the free points.

Grades in short: (R) has a written proof of **grade 2 given two results that the proof does not prove**, Stewart's theorem `secondOrder_extension`, which is Lean-checked, and a published theorem of Izmestiev, which is not in Lean (section 9.2). A second written proof, which needs no published theorem, has **grade 0**: no referee has read it (section 9.3). No Lean file proves (R).

### 9.1 The statement (R), and how it is related to the row count

> **(R)** There is $N$ such that for every $n \ge N$ and every contact-minimal set $A$ with $n$ points the following holds. Let $v$ be a velocity field on $A$ with $\langle p - q,\, v_p - v_q\rangle = 0$ for every unit pair and every diametral pair $\{p, q\}$ of $A$. If $v_a = v_b = 0$ for the two points of some unit pair $\{a, b\}$ of $A$, then $v_x = 0$ for every point $x$ of the skeleton $S$.

In Lean the conclusion of (R) for one set $A$ is `E99.Skeleton.IsFirstOrderRigid A`, with these two definitions of `lean/SkeletonEHyp.lean`:

```lean
def IsFlex (A : Finset ℝ²) (v : ℝ² → ℝ²) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ⟪p - q, v p - v q⟫_ℝ = 0) ∧
    ∀ p ∈ A, ∀ q ∈ A, dist p q = diam (A : Set ℝ²) → ⟪p - q, v p - v q⟫_ℝ = 0

def IsFirstOrderRigid (A : Finset ℝ²) : Prop :=
  ∀ v : ℝ² → ℝ², IsFlex A v → ∀ a ∈ A, ∀ b ∈ A, dist a b = 1 → v a = 0 → v b = 0 →
    ∀ x ∈ skeleton A, v x = 0
```

`IsFirstOrderRigid A` is a hypothesis wherever it occurs in the Lean files of the workstream. No Lean file derives it.

*(R) in the usual terms.* A *flex* is a velocity field on $S$ with product zero on every unit pair and every diametral pair. The fields $v_p = W p + w$ with $W$ skew-symmetric are flexes and form a space of dimension 3. Let $\varphi$ be the dimension of the space of all flexes minus 3; then $\varphi \ge 0$. The conclusion of (R) for $A$ is the *pinned form* of the statement $\varphi = 0$. That the two are equivalent is stated in the referee report `logs/E-21.md`, section 5.1, item 3, as the referee's own argument (grade 0). The direction "$\varphi = 0$ gives the conclusion of (R)" is Lean-checked (`E99.Skeleton.isFirstOrderRigid_of_trivial`, section 2.6).

*(R) and the row count.* By C10 of `logs/E-02.md`, for a contact-minimal set with $n \ge 4$ points,
$$2\lvert S\rvert = m + k + 3 + \varphi - s ,$$
where $s \ge 1$ is the dimension of the space of all equilibrium stresses on the unit and diametral pairs (section 3.2). So the row count $2\lvert S\rvert \le m + k + 2$ holds if and only if $s \ge \varphi + 1$. It holds if $\varphi = 0$, and it may hold without that. C10 is a written proof of grade 2 (referee E-21; section 1.4). That the conclusion of (R) for $A$ gives the row count is Lean-checked (`E99.Skeleton.skeleton_rowCount_of_rigid`, Theorem 2.6.3). What the Lean theorem of section 1.3 shows is $s \ge \varphi + 1$. It does not show $\varphi = 0$.

*One half of the stronger statement is in Lean.* For a contact-minimal set with $n \ge 3$ points, every velocity field with products $\ge 0$ on the unit pairs and $\le 0$ on the diametral pairs has all these products equal to zero (`E99.SkeletonMain.firstOrder_locking`, Theorem 2.6.8). What no Lean file shows is that a field with all these products zero is of the form $v_p = W p + w$ on $S$.

### 9.2 The written proof that uses Izmestiev's theorem (`logs/E-05.md`)

**Grade 2, given [S] and [I].** [S] is Stewart's theorem `secondOrder_extension`, which is Lean-checked in the files of the workstream (step 4d of section 1.4) and applied to a contact-minimal set in `lean/SkeletonGlue.lean`. [I] is a theorem of Izmestiev (arXiv:0704.0349), which is published, is not in Lean and was not proved again in the workstream. Referees: E-20 (sections 3 and 4 of the report, which hold its Theorems 1 to 4 with their lemmas and corollaries) and E-38 (Theorem 3(d) and Theorem 4(c) and (d)); neither is an author of E-05, and neither compiled Lean. The orchestrator raised the 17 statements of `logs/E-20.md`, section 12, to grade 2, "each in the form given there and with its condition" (`experiments/E-05.json`; the list is in section 1.4). For the statements (d) and (e) below the condition is [S] and [I], and the record says that the words "given [I]" stay with them.

*Setting of the report.* $A$ is a contact-minimal set with $n \ge 4$ points, $U$ is the set of its unit pairs, $\Delta$ the set of its diametral pairs and $S$ its skeleton.

*The statements* (Theorem 4 of the report, in the notation of this document):

- (a) The graph on $S$ with the edges $U \cup \Delta$ is connected.
- (d) Every velocity field $v$ with $\langle p - q, v_p - v_q\rangle \ge 0$ on the unit pairs and $\le 0$ on the diametral pairs has, on $S$, the form $v_p = W p + w$ with a skew-symmetric matrix $W$ and a vector $w$. This gives the conclusion of (R) for $A$: the implication is Lean-checked (`E99.Skeleton.isFirstOrderRigid_of_trivial`).
- (e) $m + k = 2\lvert S\rvert - 3 + s$ with $s \ge 1$, where $s$ is the dimension of the space of equilibrium stresses on $U \cup \Delta$. Hence $2\lvert S\rvert = m + k + 3 - s \le m + k + 2$, which is the row count H8.

Parts (b) and (c) of the theorem say, in the words of `findings.md`, that the skeleton is universally rigid as a bar framework and that near the minimizer nothing moves except the free points. The reduction does not use them.

*What the proof rests on.* The report quotes two results that it does not prove.

1. **The pointwise strict stress** (Theorem 2 of the report): every field with products $\ge 0$ on the unit pairs and $\le 0$ on the diametral pairs has all these products zero; equivalently, there are positive weights on every unit pair and every diametral pair of $A$, in equilibrium at every point. The report derives it from a theorem of N. Stewart's Lean development, `secondOrder_extension` (`Core02.lean`, line 6001), by Stiemke's lemma. The Lean-checked stress of section 2.4 is the class form and does not give it; the referee E-20 found this, and `findings.md` records it. Since then Theorem 2 of the report has been Lean-checked in both forms for $n \ge 3$ (Theorem 2.6.8(iii) and (iv)). The steps are Theorem 2.6.7, which has the conclusion of Stewart's theorem for $A$ as a hypothesis, and Theorem 2.6.6, which gives that conclusion. The same argument, as C9 of `logs/E-02.md`, was confirmed by the referee E-21, and the orchestrator gave it grade 2 conditional on Stewart's two theorems (section 3.2).
2. **A theorem of Izmestiev** (arXiv:0704.0349 v3, Theorem 2.4 and Theorem A.10; references in section 6). The report uses it in its Theorem 3(d), for the sign and the kernel of the quadratic form of a stress. The digest `research/rigidity/izmestiev-0704.0349.md`, written by the referee E-38, records the exact statements of the paper and two further published sources for the same fact. According to the referee report (below) the theorem applies as E-05 uses it, also to polytopes that are not simple, and Theorem 7 of a paper of Lovász gives the same statement about the matrix from fewer hypotheses. Izmestiev's theorem is not in Lean, and the referee advises against formalising it: the row count needs only the sign of the form, which is Stewart's `stress_sign`.

*Lean-checked parts of the report* (section 2.6): its Theorem 1, the locking principle (`E99.Skeleton.locking`, `locking_addendum`); the second part of its Lemma 5, no straight points (`not_straight`); its Theorem 2 as described in item 1 (`E99.SkeletonMain.firstOrder_locking`, `hasPointwiseStress_of_isContactMinimal`); the step from (d) to (R); the step from (R) to the row count (`skeleton_rowCount_of_rigid`).

*Not in Lean:* Theorem 3(a) to (c) of the report (the stress polytope), the kernel half of its Theorem 3(d), its Lemma 6, and parts (b), (c), (d) and the identity (e) of its Theorem 4. The two referee reports say the same (`logs/E-20.md`, section 8.1; `logs/E-38.md`, section 4.4). The *sign* half of Theorem 3(d) is in Lean. According to the referee E-20 (its section 3.2) the inequality is Stewart's theorem `stress_sign`, for every proper stress, with or without straight points, and Stewart reaches it by the same lifting as E-05. For fields with values in the plane it is the inequality (b) of Theorem 2.6.5 (the report writes the form with the opposite sign and the other letters; section 7, item 4). The statement on the *kernel*, that the form vanishes only on affine fields, has no Lean counterpart. It is the only place where Izmestiev's theorem is needed, and it is the part that gives $\varphi = 0$.

*Numerical tests* (grade 1). The report tests its statements on 124 saved configurations; `findings.md` records that the tests agree. They are evidence and not part of the proof. The referee E-38 tested Theorem 3(d) again with code of its own (below).

*The referee report `logs/E-38.md`* (in the shared folder since 12:11 UTC on 29 Nov 2026; the referee is not an author of E-05 and compiled no Lean). It examines Theorem 3(d) and Theorem 4(c) and (d) of E-05 line by line and writes out each statement with all its quantifiers. The statements below are those of the referee, in the letters of this document.

- **Theorem 3(d): "correct".** *Statement.* Let $A$ be a finite set of the plane whose distinct points have distances in $[1, D]$, where $D = \operatorname{diam} A > 1$. A *proper stress* consists of weights $\lambda_{pq} \ge 0$ on the unit pairs and $\mu_{pq} \ge 0$ on the diametral pairs with $\sum_q \lambda_{pq}\,(p - q) = \sum_q \mu_{pq}\,(p - q)$ at every point $p$ of $A$. Let $S_\omega$ be the set of the points on a pair with positive weight. A point $p$ of $S_\omega$ is *straight* if the directions $q - p$ for its unit pairs with positive weight and $p - q$ for its diametral pairs with positive weight all lie on one line. If the stress is not zero and no point of $S_\omega$ is straight, then for every $d \ge 1$ and every $z : S_\omega \to \mathbb{R}^d$
$$\sum_{\text{diametral}} \mu_{pq}\,\lvert z_p - z_q\rvert^2 \;\le\; \sum_{\text{unit}} \lambda_{pq}\,\lvert z_p - z_q\rvert^2 ,$$
with equality if and only if there are a linear map $T : \mathbb{R}^2 \to \mathbb{R}^d$ and a vector $c$ with $z_p = T p + c$ for all $p \in S_\omega$. The verdict assumes Theorem 3(a) to (c) of E-05 (the stress polytope) and one of two published theorems: Izmestiev's Theorem A.10 with Lemma A.9, or Theorem 7 of Lovász (section 6.4). According to the referee the first makes no assumption that the polytope is simple, which matters because the stress polytopes are not simple, and the second needs no derivative of a volume.
- **Theorem 4(c): "correct, conditional on [S]"**, where [S] is Stewart's theorem `secondOrder_extension`. *Statement.* Let $A$ be contact-minimal with $n \ge 4$ points and skeleton $S$. There is $\varepsilon > 0$ such that for every family of points $(x_p)_{p \in A}$ with $\lvert x_p - p\rvert < \varepsilon$ for all $p$ the following are equivalent: (1) all distances between the points $x_p$ are at least 1 and their diameter is at most $D$; (2) there is an orientation-preserving isometry $g$ of the plane with $x_p = g(p)$ for all $p \in S$.
- **Theorem 4(d): "correct, conditional on [S]".** *Statement.* Let $A$ be contact-minimal with $n \ge 4$ points and skeleton $S$, and let $v : A \to \mathbb{R}^2$. Then $\langle p - q, v_p - v_q\rangle \ge 0$ on every unit pair and $\le 0$ on every diametral pair if and only if there are a skew-symmetric matrix $W$ and a vector $w$ with $v_p = W p + w$ for all $p \in S$. There is no condition on $v_p$ for a free point $p$. This is statement (d) above.
- *What the verdicts rest on.* [S] has no finite-multiplicity hypothesis, and its application to a contact-minimal set with $n \ge 3$ points is Lean-checked (`E99.SkeletonGlue.secondOrderExtension`, Theorem 2.6.6). Theorem 1, the second part of Lemma 5 and Theorem 2 of E-05 are in Lean (see "Lean-checked parts" above). Theorem 3(a) to (c), Lemma 6 and Theorem 4(b) are written proofs whose referee is E-20. The referee E-38 read them and found no error, and calls this reading a note and not a verdict: "the three statements are at grade 2 once E-20 confirms those inputs". E-20 has since confirmed all five (below).
- *Numerical tests of the referee* (grade 1): 67,777 proper stresses of 1,751 configurations that carry a stress. All 62,536 stresses without a straight point have the signature that Theorem 3(d) predicts: no positive eigenvalue, exactly three zero eigenvalues and $\lvert S_\omega\rvert - 3$ negative ones. One stress was too inaccurate to classify. The other 5,240 have straight points and lie outside the theorem; none of them has a positive eigenvalue. The stress polytope was rebuilt for 3,099 stresses. No counterexample was found.
- *Statements of the referee's own* (written proofs of grade 0, not refereed): its Lemma S0, Propositions S1 and S2 and Corollary S3. They say that for a triangle-free set the conclusion of Theorem 3(d) holds for every nonzero proper stress, with or without straight points.
- *Edits.* The referee suggests five edits to the text of E-05 (E1 to E5) and says of each of the three statements "content unchanged".

*The referee report `logs/E-20.md`* (in the shared folder since 12:37 UTC on 29 Nov 2026; the referee is not an author of E-05 and compiled no Lean). It examines sections 3 and 4 of E-05 line by line and finds no error.

- *Verdicts.* Correct as written: Theorem 1, Lemma 3.1, Theorem 3(c), Remark 3.4, Lemma 5 and Lemma 6. Correct after a small edit: the setting (one added line), Corollary 1.1, Theorem 3(a), Lemma 3.3, Corollary 3.2 and Theorem 3(b). Correct given [S]: Theorem 2 and Theorem 4(a). Correct given [I], which is Izmestiev's theorem: Theorem 3(d), after two small edits in its proof. Correct given [S] and [I]: Theorem 4(b) to (e), with the $\varepsilon$ of (c) made explicit, and Corollary 4.1. According to the report no edit changes a statement that the reduction uses. The five statements on which E-38 made its verdicts depend are among those confirmed.
- *Three labels change.* (1) Theorem 2 of E-05 is not the Lean theorem `E99.StrictStress.exists_isStrictStress`, which is the class form (item 1 above). (2) The inequality of Theorem 3(d) is Stewart's Lean theorem `stress_sign`. [I] is needed for the kernel only, hence only for Theorem 4(b) to (e) and Corollary 4.1. (3) The graph that is the graph of a polytope is not the graph of the stressed pairs drawn in the plane, which need not be planar (for the regular pentagon it is $K_5$). It is the lifted graph, with two vertices for each point of $S_\omega$: the graph in which two facets of the stress polytope are joined if they share an edge.
- *The Lean row count.* The referee read the Lean route to H8 and checked its count by hand (its section 8.2). In its words: "For H8, nothing of E-05 is left that exists only as a written proof." The route gives $s \ge \varphi + 1$ and does not give $\varphi = 0$. Theorems 3 and 4 of E-05 remain the only source of the first-order rigidity, of the identity (e), of the universal rigidity and of the statement that only free points move.
- *Numerical tests of the referee* (grade 1): code of its own, 1,583 proper stresses on 451 configurations, no failed test.
- *Statements of the referee's own* (written proofs of grade 0, not refereed): its Proposition R, that for every nonzero proper stress the unit pairs with positive weight alone connect $S_\omega$, and two alternative arguments inside the proofs of Theorem 3(b) and (c).
- *Grade.* Section 12 of the report lists the statements that "may be used at grade 2", those that rest on Izmestiev's theorem with the words "given [I]", and says: "Whether that is enough for grade 2 is the orchestrator's decision". The decision is the one named at the head of this section.

So statement (d), and with it (R), has grade 2 given [S] and [I]. The first condition is met in Lean. The second is a published theorem that no agent of the workstream proved again; the referee E-38 compared its use with the paper and with a second published source.

*The row count without (d).* Theorems 2.6.5 to 2.6.8 reach the row count without (d), without the identity (e) and without Izmestiev's theorem (section 1.3). The referee E-38 notes the same (its section 4.4): the part of the rigidity that Theorem E needs no longer depends on Theorem 3(d) or on Izmestiev's theorem.

### 9.3 A written proof without Izmestiev's theorem (`logs/E-37.md`)

**Grade 0: a written proof that no second agent has refereed.** The report is final (30 Nov 2026, 19:47 UTC). The orchestrator kept the experiment on 30 Nov 2026 (20:00 UTC) with validity 0 and wrote in the record: the orchestrator "read sections 6.1 and 6.2 once and found no gap, which is not a referee step"; no formalisation is ordered (the author estimates 1,000 to 1,500 lines of Lean); and "a referee is ordered only if a later step needs the equality". The author wrote no Lean.

**Theorem R of the report (its section 6.1).** Let $A$ be contact-minimal with $n \ge 3$ points, and let $J$ be the rotation of the plane by a right angle. For every flex $v$ of $A$ (a field with `IsFlex A v`) there are a real number $\gamma$ and a vector $a$ with $v_p = \gamma\,J p + a$ for every point $p$ of the skeleton $S$.

Its corollaries, in the words of the report:

- *Corollary R.1.* `E99.Skeleton.IsFirstOrderRigid A`, by the Lean lemma `isFirstOrderRigid_of_trivial` with $W = \gamma J$. This is the conclusion of (R), for every $n \ge 3$.
- *Corollary R.2.* The rigidity matrix of the framework on $S$ with the unit pairs and the diametral pairs has rank $2\lvert S\rvert - 3$, and $m + k = 2\lvert S\rvert - 3 + s$ with $s \ge 1$ the dimension of the space of stresses.
- *Corollary R.3.* Theorem 4(d) and (e) of E-05 (statements (d) and (e) of section 9.2) hold without [I].

*What the proof uses.* Nine lemmas R0 to R8 of about two pages, and four Lean theorems of the files of section 2.6: the pointwise strict stress (`E99.SkeletonMain.hasPointwiseStress_of_isContactMinimal`); a statement that every flex is in the radical of the form of every proper stress (`E99.Skeleton.stressForm_flex_eq_zero`, with `E99.SkeletonGlue.stressSign` and `secondOrderExtension` for its hypotheses); Stewart's theorem that the lifted form of a proper stress has no negative plane (`E99.SecondOrder.lifted_form_no_negative_plane`); and that no point of the skeleton is straight (`E99.Skeleton.not_straight`). It uses no polytope, not [I] and not Lovász's theorem. The idea, in the words of the report: the rate of a flex on a pair (the number $c$ with $v_p - v_q = c\,J(p - q)$) splits a strict stress into proper stresses, one for each value of the rate; two proper stresses with only one common point force a row of points on a line through that point, and a point of the skeleton that is not straight excludes this, so the rate has one value.

*What the report says it did not obtain* (its section 9): the kernel of the stress form of a general proper stress (the second half of Theorem 3(d) of E-05) and Theorem 4(b) and (c) of E-05 are not obtained without [I] or Lovász's theorem; and without Stewart's theorem `stress_sign` "nothing works", so the hypothesis of the experiment as worded (the second-order extension alone) is not established. *Numerics of the report* (grade 1): the conclusion holds on the minimizers for $n = 4, 5, 6, 8$ and on seven odd rings; the lemmas R1, R5, R6 and R7 were tested on 2,280 proper stresses of 130 sets; R2, R3, R4 and R8 have no numerical test of their own. The report lists five points that a referee should check first (its section 6.4).

### 9.4 Where the equality is quoted, and what survives with the Lean inequality alone

Three written reports on (FP19) assume the equality $m + k = 2\lvert S\rvert - 3 + s$ with $s \ge 1$ under the name (R) or (I2): `logs/E-34.md` (track count with voids), `logs/E-35.md` (Theorem C and Proposition B part 4) and `logs/E-30.md` (Theorem 12, through its Proposition 6). Lean gives the inequality $2\lvert S\rvert \le m + k + 2$ and not the equality. Two reports of 30 Nov 2026, both final, examine what is left of these statements.

- `logs/E-44.md` (Part 4a): put $s^\ast := m + k - 2\lvert S\rvert + 3$. This is an integer, the equation $m + k = 2\lvert S\rvert - 3 + s^\ast$ holds by definition, and the Lean row count says exactly $s^\ast \ge 1$. According to the report every place where E-34, E-35 or E-30 uses (R) uses only the equation and $s \ge 1$; none uses that $s$ is a dimension, and none needs an upper bound for $s$. So every statement survives word for word with $s^\ast$ in the place of $s$. What does not survive is a reading of $s$ as the dimension of the stresses: if the skeleton has $\varphi$ independent flexes beyond the rigid motions, then $s^\ast$ is that dimension minus $\varphi$. This is a written argument of grade 0: the orchestrator kept E-44 on 30 Nov 2026 with its written arguments at grade 0, and the referee E-61 had no report at the cut-off of this version.
- `logs/E-48.md` (the referee of E-34 and of the void identities of E-41) reaches the same conclusion by a hand check of its own and restates Corollary 6.7 of E-34 in this form (section 5.2). The restatement, Corollary 6.7′, is the referee's own text and has grade 0; its referee E-60 had no report at the cut-off of this version.

The orchestrator took this reading over when it raised E-34 and E-30 to grade 2 on 30 Nov 2026 (20:55 UTC). The record of E-34 says that its hypothesis (R) "is to be read as the Lean row count 2|S| <= m + k + 2 with s := m + k - 2|S| + 3", and the record of E-30 that its hypothesis A3 "is the definition s := m + k - 2|S| + 3 with the Lean inequality s >= 1". So the statements of E-34 and E-30 that this document quotes at grade 2 rest on the Lean inequality, and not on (R), on E-05 or on E-37. For E-35 the record is older: it says that Theorem C and Proposition B part 4 are correct given the count (I2) of E-05 and stay conditional on it. That they survive with $s^\ast$ is the statement of E-44 above, at grade 0.

With this, the only hypothesis of E-34 and E-35 that is not Lean-checked is (H): every bounded face with at least 5 sides is a strictly convex polygon. (H) is a written statement of grade 2 (S14 of `logs/E-04.md`; section 1.4).
