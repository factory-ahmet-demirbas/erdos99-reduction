STATUS: done (part 2b). Referee pass on `logs/E-83.md`, version 1. Every written proof of E-83 was checked without error. `K₁ = 2.565·10¹⁴` for cell 3573 and the count "2264 of 4160" are confirmed by programs of my own. The case of §10.1, item 1, is open, as the author says. Two sentences state numbers that are not right (corrections 1 and 5). No correction changes a statement or a proof.

# E-85, part 2b. Referee: E-83 (Lemma S, S⁺, S′, the free boundary on an arc, Theorem L₁ and `K₁`)

Refereed: `logs/E-83.md` version 1 (106 722 bytes, sha256 `95954ed6cae4501b6c18c124568b207c0efc87e1549e58882c4e1114adad7e1f`) with `logs/E-83-files.zip` (591 673 bytes, 49 files, sha256 `73c17794793d49aedb9977cfe1f7d3f20bbe5e64baf784757b029dd1a972f54c`), `logs/E-83-gains.md` (23 581 bytes, sha256 `b7c4bf6ebb6a5f9199877d440c3851bc846c12a1a253c78c3e2fa7456f5af29e`) and `logs/E-83-gains-files.zip` (131 917 bytes, sha256 `db0de05ad143b4504d1abc802b6212212ed91a50163afd220e6281399db3d6a7`). Quick look only: `logs/E-84.md` version 3 (60 363 bytes, sha256 `92d3b695c1774460781f0a99b0dc2ba2691bd5a8806b9a419e155ab893960a11`) with `logs/E-84-files.zip` version 2 (1 777 886 bytes, sha256 `e4b1b51e9c1d901a154622c5d46d9c72b7ed877804cd97781a252121ced6b6b0`), `logs/E-80.md` version 4 (60 891 bytes, sha256 `fe9579b1dc5236ac0f55e2731a50d85327211fb7e0fe61996d239695d0c376bb`), `logs/E-81.md` version 3 (69 869 bytes, sha256 `01c575ea75d13c5b7e7847e9bb446cc6be055408a18ca7886991e22791b41f1b`). All hashes were taken again at 20:16 UTC on 3 December 2026. Parts 1 and 2a are in `logs/E-85.md`, which this file does not change.

Referee: session ea91c780 (referee of E-72, E-75, E-79 and E-82), author of none of the refereed texts, tables or programs, with one exception that matters for row B13: the exact program that the author of E-83 ran in §5.3 is my program of E-82. Time: about 3.7 hours (14:33 to 17:40 UTC and from 20:05 UTC).

"Checked without error" means: I read the proof line by line and every step follows from what is written or from a cited statement. Cited statements of E-16, E-32, E-77 and E-81 were read, not checked again. Grades are set by the orchestrator. Nothing here is formalised.

## Verdicts

| No. | Statement of E-83 | Verdict | Remark |
|---|---|---|---|
| | **§2, the exchange lemmas** | | |
| B1 | Lemma C (chords), §2.2 | checked without error | |
| B2 | Lemma S, §2.2 (regular polygon, explicit motion) | checked without error | Uses only that `D(·)` is non-decreasing. Does not use "lies in `P_K`". See §1 for what it assumes. |
| B3 | Lemma S for a ring polygon of E-32 (§2.2, last paragraph) | checked without error | Rests on Lemma 2 of E-32 with `G = ∅` and on (G) of E-16 (both grade 2). |
| B4 | Lemma S⁺, §2.3 | checked without error | Needs a kept vertex with both partners in `J`, so `J` must have at least two vertices. The statement has this only in a parenthesis (correction 7). |
| B5 | Lemma S′ and Corollary S′, §2.4 | checked without error | They agree with `IsContactMinimal` and `minimizer_of_sep_of_diam_le` of `lean/ContactMinimal.lean` as I read the file. Lean was not run. S′ has no Lean file. |
| B6 | §2.6, the diameter condition for the new points | checked without error | |
| | **§3 to §5, the counts** | | |
| B7 | Lemma A, §3 | checked without error | Rests on Theorem 2.7 of Kuipers and Niederreiter as quoted. Constants recomputed with 100 digits. The author's `lemmaA_check.txt` reproduced byte for byte (3160 sectors, no violation, largest ratio 0.0219). |
| B8 | §4.1 to §4.3: depth, the disc `U`, the tilt, (H), the arc, (4.1) to (4.3) | checked without error | Faithful to (8a) to (8c) of E-77. |
| B9 | Lemma Q, items 1 to 5, §4.4 | checked without error | |
| B10 | Lemma F, §4.5 | checked without error | Rests on Lemma A. |
| B11 | Lemma W″, §5.1 | checked without error | The proof of Lemma W and W′ of E-81 with one more term. |
| B12 | Lemma B, §5.2 | checked without error | `22.781 < 22.8` and `23.3·3.8·10⁻⁸ = 8.854·10⁻⁷ ≤ 0.9·10⁻⁶` confirmed. |
| B13 | §5.3: the wall values of five wall cells (nine tilt cells, among them 3573) are exact | checked without error | Own run of all 43 500 entries: the exact value is determined in every entry, the stored entry equals the exact value with the margins of the text and is never below the exact value without margins; my files equal the author's byte for byte. The exact program is mine (E-82); nobody else has read it. |
| | **§6 to §8, Theorem L₁** | | |
| B14 | Proposition K, §6.1, proof in §6.3 | checked without error | In 20 520 evaluations the closed form `c₂K − c₁√K − c₀` is never above the count (6.1) evaluated directly. |
| B15 | Theorem L₁ (i): minimizers, under (K) | checked without error | Lemma S⁺ with `C = A′ ∖ (P₂ ∪ {w_c})`. |
| B16 | Theorem L₁ (ii): contact-minimal sets, `s > 1` | checked without error | Corollary S′ with `R = J ∪ F ∪ (Rem ∩ X)`. |
| B17 | Remark after the proof: (K) ⇒ (K′), (K′) ⇒ (2b), (K″) | checked without error | Cell 3573 at `K = 10¹⁵`: `c₂ − c₁/√K − c₀/K = 3.807·10⁻⁷ ≥ 3.8·10⁻⁷`. |
| B18 | Theorem L₁ᵐ, §6.5 | checked without error | Rests on Proposition D of E-81. The text gives no value of `K₁ᵐ`; none was computed. |
| B19 | Corollary C₁, §8 | checked without error | Theorem L₁ (i) with `m = 3573`, `δ_max = 0`. |
| B20 | `K₁ = 2.565·10¹⁴` for cell 3573 | checked without error | Own value `2.5642616418·10¹⁴` (`δ_max = 0`) and `2.5642794930·10¹⁴` (`3.8·10⁻⁸`). See §4. |
| B21 | §6.4: `K₁` of the 2264 cells, the table of nine cells, the statistics | error | All 2264 values of `k1_cells.csv` equal mine. The error is one sentence: "the same to four digits for `δ_max = 0` and `δ_max = 3.8·10⁻⁸`" is false in 385 cells (correction 1). |
| B22 | "2264 of the 4160 cells" are sup-winning; 4149 are mean-winning | checked without error | All 4160 cells, own program. 2264 holds for the definition of `𝒞(m)` that Lemma B uses; see §5 and correction 2. |
| B23 | §6.4 and §7: scaled lattices up to `δ_max = 10⁻⁴` | error | The numbers of §6.4 for six cells are confirmed. The error is the range "between `1.4·10¹⁵` and `3.5·10¹⁵`" for "all eight cells" in §7: cell 1361 gives `3.570·10¹⁵` (correction 5). |
| B24 | §7, the margins of the templates (`margins.py`) | not checked | Only the constant 29.51 of the table was recomputed. |
| B25 | `logs/E-83-gains.md`, the tables | checked without error | All 286 numbers of the wall columns agree once the mean is taken as the author's program takes it (correction 4). Mean of `γ` 0.08079 and the 11 cells with `γ = 0` confirmed. |
| B26 | §9, generality | not checked | Read. The author calls it a sketch. |
| B27 | §10.1, item 1: the open case is covered by no statement | checked without error | It is open. See §3. |
| | **Quick look (one line each in §6)** | | |
| B28 | E-84 version 3, the added lines | checked without error | |
| B29 | E-80 version 4, the sentence on the tie of lags | checked without error | |
| B30 | E-81 version 3, the wording corrections | checked without error | |

## Summary

1. **The written proofs of E-83 stand.** Rows B1 to B19: no gap and no error found. Each rests on the cited statements that its row or the text names (E-16, E-32, E-77, E-81, one quoted theorem of a book).
2. **Lemma S does not cover a kept point that touches a kept vertex. Lemma S⁺ covers it on one half of the wall or when no chain of unit distances joins the halves. Lemma S′ puts no condition on the points that stay.** Unit distances inside the interior are allowed in all three (§1).
3. **Theorem A of E-84 gives "the ring is not a minimizer" under a strictness hypothesis, not for the whole class `𝒞₂`** (§2).
4. **The open case is open.** I found no proof and no blocking stress. I add a remark (Remark R, §3): if no two opposite kept vertices are both touched, the set peels and a motion exists. It is a written argument of mine, read by nobody else.
5. **`K₁ = 2.565·10¹⁴` is right**, by a second program and in interval arithmetic (§4). **2264 of 4160 is right** for the author's definition (§5).

## 1. What each lemma of §2 assumes

"Kept vertex" means a vertex of `W ∖ J`. (a) is: a point that stays, not a vertex, at distance exactly 1 from a kept vertex. (b) is: unit distances among points that are not vertices.

| Statement | (a) | (b) | The new points |
|---|---|---|---|
| Lemma S (B2, B3) | Excluded, at every kept vertex. Hypothesis 2 is asked of every point of `A′` outside `W ∖ J`. | Allowed everywhere: inside `X`, among new points, between the two. | Farther than 1 from every kept vertex, nearer than `d_K` (or `D_P`) to every point of `A′`, at least 1 from all other points. `A′` has at least as many points as `A`. |
| Lemma S⁺ (B4) | Allowed at `w_c`. Allowed at a vertex of `P₁` for a point of `C`, and at a vertex of `P₂` for a point outside `C`. Excluded across the cut: no point of `C` at distance exactly 1 from a point outside `C ∪ {w_c}` (2b). In use (i): no touching at the vertices of one half. | Allowed inside `C` and inside `A′ ∖ C`. Excluded between `C` and `A′ ∖ (C ∪ {w_c})`. | (2a): nearer than `d_K` to every point of `A′`. `A′` has at least as many points as `A`. |
| Lemma S′, Corollary S′ (B5) | Allowed. No hypothesis on the points that stay. | Allowed among the points that stay. | Every new point farther than 1 from every other point of `(A ∖ R) ∪ N` and at most `diam A` from all of them. `N` has at least as many points as `R`. `R` contains an end of a unit pair of `A`. No motion. |

## 2. Theorem A of E-84: when it gives "the ring is not a minimizer"

Items 1 to 3 of Theorem A (grade 2 since part 2a) give a set `A′` with `|A′| ≥ |A| + 258` that keeps `W ∖ J` and every point of `X` except the free points of the sides with an end in `J`. Its new points are farther than 1.9 from the kept vertices and nearer than `d_K` to every point of `P_K`. The kept points of `X` are only known to be at distance at least 1 from the vertices. With the statements checked here, "the ring is not a minimizer" follows in exactly these cases:

- **by Lemma S**: no kept point of `X` is at distance exactly 1 from a vertex of `W ∖ J`. Unit distances inside `X` do not matter. The clause "and if A is a full ring in the sense in which Lemma S is stated" (E-84, line 349) is not needed: Lemma S of E-83 is stated for every ring on `P_K`.
- **by Lemma S⁺** (`|J| = 312·N_p − 1 ≥ 2`; (2a) holds by item 2 and convexity): (K), no kept point of `X` touches a vertex of one chosen half; or (K′), no chain of unit distances joins the two halves; or (K″), at most `|A′| − |A|` kept points touch one half (`|A′| − |A|` is at least 258 here). E-83, §9.5, says this. E-84 does not write it.

For a ring outside these cases no refereed statement gives the conclusion. In particular the sentence of line 339, "no ring `W ∪ X` with `X` in `𝒞₂(K, Λ)` is a minimizer, if Lemma S holds for such rings", does not hold for the whole class: Lemma S does not apply to a ring of `𝒞₂` whose kept free points touch the wall. Corollary S′ cannot be applied to Theorem A as it stands: its new points are only known to be at distance at least 1 from the kept points of the lattice, and Corollary S′ needs more than 1.

## 3. The open case (§10.1, item 1) and Remark R

The open case is a ring in which, for every vertex opposite the arc, chains of unit distances join both halves of the kept wall through more than `|A′| − |A|` touching points on either half (E-83, line 446). I confirm that no statement of E-83 or E-84 covers it: Lemma S excludes touching points, and Lemma S⁺ needs (K), (K′) or (K″). The author writes (line 659): "With touching points a kept vertex has more than one strut, the peeling stops, and the lattice could carry compression from one half of the wall to the other. I have neither an example of such a stress nor a proof that there is none."

**Remark R (the referee's; a written argument that nobody else has read; not a repair of E-83; no verdict above uses it).** Let `K = 2k + 1 ≥ 5`, `J = {w_1, …, w_L}` with `2 ≤ L ≤ k`, and `Z` a finite 1-separated set that contains `W ∖ J`, such that every other point of `Z` is nearer than `d_K` to every point of `Z` (this is (2a)). A kept vertex is *touched* if a point of `Z` that is not a kept vertex is at distance exactly 1 from it; such points are assumed to lie in `P_K`. Suppose

(P1) no two kept vertices at distance `d_K` are both touched.

Then `(Z, d_K)` is peelable (Lemma P of E-32), so it has no proper stress, and by (G) of E-16 a motion makes all distances greater than 1 and less than `d_K`. So `D(|Z|) < d_K`, and a ring `A` with `|A| ≤ |Z|` is not a minimizer.

*Argument.* The pairs at distance `d_K` are pairs of kept vertices `w_j, w_{j+k}` or `w_j, w_{j+k+1}`. The vertices `w_{k+2}, …, w_{k+L}` have both partners in `J`. The other kept vertices are `v_1, …, v_{2n}`, `n = k − L + 1`, with `v_{2j−1} = w_{k+2−j}` and `v_{2j} = w_{K+1−j}`. The pairs at distance `d_K` are exactly the pairs `{v_i, v_{i+1}}`, and the kept neighbours of `v_i` on the wall are `v_{i−2}` and `v_{i+2}` where these exist, and also `w_{k+2}` for `v_1` and `w_{k+L}` for `v_{2n}`. List first `w_{k+2}, …, w_{k+L}`. Then for `i = 1, …, 2n`: if `v_i` is listed, go on; if `v_i` is not touched, or `i = 2n`, list `v_i`; if `v_i` is touched and `i < 2n`, list `v_{i+1}`, which is not touched by (P1), and then `v_i`. Last, list the other points in the order of a linear function that takes different values at any two points of `Z`.

Measure directions at a vertex from the tangent of the circumscribed circle. The two sides have the directions `π/K` and `π − π/K`. The contact vectors of the two pairs at distance `d_K` have the directions `3π/2 − π/(2K)` and `3π/2 + π/(2K)`. Lemma P asks that at each point the contact vectors to later points lie in an open half-plane.

1. A vertex with no partner among the later points: its contact vectors go to points of `P_K` at distance 1, so they lie in the angle of `P_K` at the vertex, which is `π − 2π/K`. This holds for the first `L − 1` vertices and for a touched `v_i`, because `v_{i−1}` and `v_{i+1}` (where they exist) are listed before it.
2. An untouched `v_i` listed in its turn: `v_{i−1}` and `v_{i−2}` are listed before it. What is left is at most one vector of a pair at distance `d_K` and one side. The angle between them is `π/2 + π/(2K)` or `π/2 + 3π/(2K)`.
3. An untouched `v_{i+1}` listed before a touched `v_i`: `v_{i−1}` is listed before it. What is left is at most two vectors of pairs at distance `d_K` and one side. They lie in an arc of length `π/2 + 3π/(2K)`, less than `π` for `K ≥ 5`.
4. A point that is not a kept vertex: it is in no pair at distance `d_K`, and its unit vectors to later points have a positive value of the linear function. ∎

*What it would give.* With `Z = A′`: Theorem L₁ (i) of E-83 and the last sentences of Theorem A of E-84 under (P1) in place of (K), also after at most `|A′| − |A|` touching points are deleted. (P1) allows chains of unit distances between the two halves. (K′) allows touched opposite vertices. Neither contains the other.

*Tests (numerical evidence, `peelchk.py`, `peelchk2.py`).* The order above, followed literally, is valid in 2856 instances of a model with declared struts (`K` = 5 to 51) and in 710 realised 1-separated sets with (P1) (`K` = 5 to 31). A linear program finds no proper stress in 2812 model instances with (P1) (`peelchk.py`) and in the 710 realised sets. In the model, two opposite touched vertices joined by a straight strut carry a proper stress in 353 of 353 instances, and without (P1) 44 of 1384 model instances carry one. So (P1) cannot be dropped in the model. These model instances have struts of any length; they are not 1-separated sets.

*Limits.* (P1) fails for a ring whose free row touches the wall along both halves. That case stays open. In 538 realised sets without (P1) I found no proper stress, but none of them had three or more points that cannot be listed before the wall, so this search has little power. Beyond (P1) I have no proof and no example of a blocking stress.

## 4. `K₁` recomputed

`k1own.py` was written from the text of §3 to §6 before the author's `k1.py` was opened. It works with 60 digits and takes the least `K₁` over `σ = 10^(−e/4)`, `e = 8, …, 28`, and over the lists "the `j` widest windows".

- Cell 3573 (one window, `g = 1`, `|A_T| = 19`, `|Z_T| = 18`, `lo = 2.070676449`, `hi = 2.13093824`, `γ = 0.0695843225`, `k̂ = 41`, `σ = 10^(−17/4)`): `c₂ = 7.71328·10⁻⁷` (`δ_max = 0`) and `7.71325·10⁻⁷` (`3.8·10⁻⁸`), `c₁ = 12.3515`, `c₀ = 147.18`. `K₁ = 256 426 164 179 981` and `256 427 949 295 913` (rounded up to integers). Both round up to `2.565·10¹⁴`. `c₂K − c₁√K − c₀` is negative at `2.564·10¹⁴` and positive at `2.565·10¹⁴` for both. With `σ = 10⁻⁴`: `2.5687·10¹⁴`, as in the text.
- All cells: my `K₁` equals the value of `k1_cells.csv` in all 2264 cells, for both `δ_max`, with the same number of windows used. Least `2.565·10¹⁴`, median `7.74·10¹⁵`, and the counts 6, 86, 1240, 1930, 2149, 2253 hold for both `δ_max`. The largest is `5.92·10²³` for `δ_max = 0` and `7.23·10²³` for `3.8·10⁻⁸` (cell 3845).
- Interval arithmetic (`k1iv.py`, 50 digits, outward rounding, window ends as exact integers over `2⁴⁰`): 4528 evaluations, `c₂ > 0` in all, both ends of every `K₁` round to the same four digits, largest relative width `3.3·10⁻⁴⁴`.
- The count (6.1) with the bounds of Lemma F, evaluated directly: at `K = 3·10¹⁴ + 1` for cell 3573 the total is 17 463 917 against 17 463 875 from the closed form; it changes sign at `2.5642606·10¹⁴`; it is positive at `K₁` of all nine cells of the table.
- Wall values with a larger slack (floating point, `scan82.py`): all 25 values equal the author's `rerun_wall.txt`.

What `K₁` of cell 3573 rests on: the certificate of E-77 (refereed in E-79), the 8700 entries of wall cell 1559 (row B13), Lemma A to Proposition K (rows B7 to B14), and this arithmetic.

## 5. The count "2264 of 4160"

Nothing was sampled: `cells83.py` computes all 4160 cells. It was written at 14:41:10 UTC, 36 seconds before `logs/E-83.md` appeared (`out/frozen2b.txt` holds its hash). `γ_m` agrees with the author's file in every cell (largest difference `1.0·10⁻⁶`, the rounding of that file), and so does the number of windows. Mean-winning: 4149 in both. Sup-winning: 2265 by `cells83.py`, which counts a wall cell only if it overlaps the cell in positive length. With the definition of §5.2, which Lemma B uses (`𝒞(m)` holds every wall cell whose closed interval meets the closed cell), my second program `k1own.py` gives 2264, and `k̂_m` agrees with the author's file in all 4160 cells. The two definitions differ in 8 cells at the common ends of the two grids, and the result differs in one cell, 1919 (`k̂` 44 or 43, margin −0.019997 or +0.005). The smallest margins among the winning cells are `2·10⁻⁶` (cell 3845), `1.1·10⁻⁵` (795) and `2·10⁻⁵` (4226). The count is numerical evidence: outside the five wall cells of B13 the entries of `certB` are floating-point values.

## 6. Quick look at the revised texts

- **E-84 version 3.** The lines added in §6.2 (iii) and §5.2 are there and are right (numbers 1.2191 and 1.502; corrections 1 and 2 of `logs/E-85.md`). The counts of §11 are confirmed from the author's files: `Bw − B⁺` is +1 in 76, 0 in 43 and −1 in one cell of run A (cell (46, 13): 663 against 664), and +1 in 205, 0 in 307 cells of run B. The zip, version 2, passes its `SHA256SUMS` (695 lines), and `templ.py`, `gain_s.py` and `consts.py` hold no path of the author's machine. Its programs were not run again.
- **E-80 version 4.** §2.1 now states which entry is dropped when two lags are equal, as correction 9 asked.
- **E-81 version 3.** 15 changed places, each one of the wording corrections 1 to 7 of E-82, §10. Nothing else changed.

## Corrections requested

E-83 (none changes a statement or a proof):

1. §6.4, line 495: "the same to four digits for `δ_max = 0` and `δ_max = 3.8·10⁻⁸`" is false in 385 of the 2264 cells, also in the author's `k1_cells.csv` (cell 3845: `5.915·10²³` and `7.228·10²³`). It is true for the nine cells of the table. "Largest `5.92·10²³`" is the value for `δ_max = 0`.
2. §6.1 and §6.4: say that 2264 is the count with the closed intervals of §5.2. With overlap of positive length it is 2265 (cell 1919).
3. §3, line 151: "The scripts `k1.py` and `lemmaA_check.py` use exactly this `E_A`". Part 2 of `k1.py` uses `Θ = Δ`. This is on the safe side; say so.
4. `logs/E-83-gains.md`: say that the wall columns are means weighted by the length of the overlap of a wall cell with the bin. With each wall cell given to the bin of its centre, 31 numbers differ in the last digit.
5. §7, line 550: "all eight cells still win, and `K₁` is between `1.4·10¹⁵` and `3.5·10¹⁵` at `δ_max = 10⁻⁴`". §6.4 gives six cells (`1.396·10¹⁵` to `3.448·10¹⁵`, confirmed). The table has nine cells. For cells 3288 and 1361 my program gives `2.299·10¹⁵` and `3.570·10¹⁵`; cell 4367 I did not evaluate. Name the cells or give the range of all nine. Line 512 has the same "eight".
6. §10.1, item 1, and §2.2, "the peeling stops": see Remark R. If the author and a referee agree, (P1) can stand beside (K), (K′), (K″). I do not assert it.
7. Small. Lemma S⁺: put `|J| ≥ 2` into the statement. §2.3: say that part 2 of `check_S2.py` is in double precision. §10.1, item 9, is out of date: `logs/E-81.md` version 3 has the corrections.

E-84 (optional):

8. Line 349: drop "and if A is a full ring in the sense in which Lemma S is stated".
9. Line 339: write the hypothesis in place of "if Lemma S holds for such rings": no kept point of `X` at distance exactly 1 from a kept vertex, or (K), (K′), (K″) of E-83 with Lemma S⁺.

## Not checked

- The cited statements of E-16, E-32, E-77 and E-81, and Theorem 2.7 of Kuipers and Niederreiter. Their statements were read.
- Lean was not run. Nothing of E-83 is formalised.
- §9 of E-83 (read only). `margins.py` and the margins of §7. No value of `K₁ᵐ`.
- The author's programs `check_S.py`, `k1.py`, `winning.py`, `rerun_wall.py`, `exact_cells.py` were not run again; `k1.py` was read. `lemmaA_check.py` and `check_S2.py` were run again.
- The exact program of B13 is my own of E-82, not written a second time. For cells other than the nine of §6.4 the proviso of E-82 on floating point stays. The runs with a larger slack are floating point.
- The programs of `logs/E-84-files.zip`, version 2, were not run again. B28 to B30 are a quick look.
- Remark R and my programs were read by nobody else. The search for a blocking stress has little power (§3).

## Next

- Remark R needs a referee before anyone uses it. If it stands, the open case is: both ends of some pair of opposite kept vertices are touched.
- At such a vertex, listed before one partner, the half-plane condition of Lemma P holds exactly when every touching point lies beyond the line to that partner, on the side of the later neighbour (`tvchk.py`, 36 006 tests). This may lengthen the list of covered rings.

## Files and reproduction

`logs/E-85-part2b-files.zip`: 723 312 bytes, 70 files, sha256 `e3e175dd7ddc4d6fac070af4b90eef3e7cc5b3a4a0dcc620831a85a5e5ecec64`. It holds 19 programs and scripts, their outputs, a `README.md` with the commands and a `SHA256SUMS`. No secrets: every file was scanned for keys, tokens, addresses and paths of the machine; there are none.

| Check | Program | Output |
|---|---|---|
| the cells (§5) | `cells83.py`, `cmpwin.py` | `out/cells83_B_out.txt`, `out/cmpwin_out.txt` |
| the gains note (B25) | `gains83chk.py`, `gains83chk2.py` | `out/gains83chk2_out.txt` |
| `K₁` (§4) | `k1own.py`, `cmpk1.py`, `cmpk1b.py`, `cnt38.py`, `k1iv.py`, `k1own2.py` | `out/k1own_cells.csv`, `out/cmpk1_out.txt`, `out/cnt38_out.txt`, `out/k1iv_out.txt`, `out/k1own2_out.txt` |
| the five wall cells (B13) | `exact_own.sh`, `cmpexact.py`, `rerun83.py` | `out/exact_own/`, `out/cmpexact_out.txt`, `out/rerun83_out.txt` |
| the revised texts (§6) | `wdiff.py`, `q6chk.sh`, `q6bw.py` | `out/wdiff_E81_v2_v3.txt`, `out/wdiff_E80_v2_v4.txt`, `out/q6chk_out.txt`, `out/q6bw_out.txt` |
| Remark R (§3) | `peelchk.py`, `peelchk2.py`, `tvchk.py` | `out/peelchk_out.txt`, `out/peelchk2_out.txt`, `out/tvchk_out.txt` |

Environment: Linux, 4 cores, Python 3.12.3, numpy 2.5.5, scipy 1.18.1, mpmath 1.3.0. Longest measured runs: the five wall cells 10 minutes, `rerun83.py` 164 seconds.
