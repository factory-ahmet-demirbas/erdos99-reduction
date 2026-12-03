# Waves 4 to 9: rings, the two-constant comparison, and local exchanges on one arc

Companion to `writeup/erdos99.md` and `writeup/erdos99-appendix.md` (Version 4 of the write-up, 3 Dec 2026). **State of the sources: `findings.md` version 27 (3 Dec 2026, 20:30 UTC), `wave4-plan.md` to `wave9-plan.md`, and `logs/E-70.md` to `logs/E-85-part2b.md`.**

> **The problem stays open.** Nothing in waves 4 to 9 proves or refutes Erdős Problem 99 in its Lean form `Erdos99.erdos_99`, and nothing in waves 4 to 9 solves `(FP19)`. **Nothing in waves 4 to 9 is checked by Lean (grade 3).** Every positive result in this document is a written proof refereed by a second agent (grade 2, in three cases with a stated proviso on a computed table or bound), numerical evidence with saved code (grade 1), or an unrefereed written argument (grade 0). The human stopped the attack on the open core on 3 Dec 2026 at 20:05 UTC to consolidate.

**Conventions and grades.** Notation follows `writeup/erdos99.md` (sections 0.4, 0.5 and 5.3): $c = \pi/(2\sqrt{3}) \approx 0.906900$, $H = \sqrt{3}/2$, $D(n)$ is the least diameter of $n$ points in the plane with minimum distance 1, $M(d) = \max\{m : D(m) < d\}$ is the largest size of a finite 1-separated plane set of diameter strictly less than $d$, $P_K$ is the regular $K$-gon of unit side length with circumradius $R_K = 1/(2\sin(\pi/K))$ and apothem $r_K = \frac{1}{2}\cot(\pi/K)$, and $d_K = 1/(2\sin(\pi/(2K)))$ (the diameter of $P_K$ for odd $K$; for even $K$, $\operatorname{diam} P_K = 2R_K = 1/\sin(\pi/K)$). Grades follow `writeup/erdos99.md`, section 0.6: **3** = Lean-checked; **2** = written proof read line by line by a referee other than its author and accepted by the orchestrator; **1** = numerical evidence with saved code and data; **0** = unrefereed written proof or sketch. **The word "proved" is used for grade 3 only.** The author of this document proved nothing new; every statement and number is taken from the logs and records listed in section 9.

## Summary table of waves 4 to 9

| Wave | Experiment (referee) | Main result | Grade (with proviso) | Effect on `(FP19)` / odd-ring gap $\alpha - \beta$ |
|---|---|---|---|---|
| 4 | E-70 (E-72) | **Theorem E:** no regular even full ring ($K \ge 6$, interior distances $> 1$) is a minimizer ($K + \nu(P_K) \le M(\operatorname{diam} P_K)$). For odd $K$: Proposition O (grade 0) reduces $(M_K)$ to $\alpha < \beta$. | **2** (Theorem E, Lemmas E1–E4); **0** (Prop. O); **1** (tests) | Removes regular even full rings ($K \ge 6$); odd-ring gap starts at $0.492$ ($\alpha = 0.49195$, $\beta = 0$) |
| 4 | E-71 (E-72) | Chord budget (Theorem 1) and sharper contact-minimal thresholds (conditional on strict convexity of bounded faces `(H)`): violator of `(FP19)` has $J \ge 68$ or $b_{\max} \ge \min(26, D/\sqrt{2})$ (Theorem 4); at most **90** free points outside a near-ring face (Theorem 5, Corollary 6); $W \le 3x + 10$ and consequences for voids (Theorem 7). | **2** (Theorems 1, 4, 5, 7, Lemmas 2–3, Cor. 6); **0** (E-72 remark on type (4)) | Sharpens bay, near-ring and void bounds; none of the five non-ring families closed in full |
| 5 | E-74 (E-75) | **Theorem A:** zigzag chains on lattice terraces give $M(d) \ge c\,d^2 + \beta(\theta_1,\theta_2)\pi d$ ($C' = 0$); interval arithmetic in E-75 certifies **$\beta = 0.0249$** ($\beta \ge 0.0249718$) for all $d \ge 9\,622\,830$. | **2** (Theorem A, Lemmas 1–7; integral certified by E-75 in interval arithmetic) | First refereed $\beta > 0$; odd-ring gap drops from $0.492$ to **$0.467$** |
| 5 | E-73 (none) | Anchored line-holonomy bound with sharp single-triangle constant $C_T = 11.06$: $\alpha = 0.4741$, $C = 4.14$ (Theorem 2). Method ceiling $\alpha \ge 0.47265$ ($\ge 0.46221$ conditional on E-63 Prop. Z). | **0** (written proofs + interval step, unrefereed); **1** (ring measurements) | Does not move refereed gap ($0.467$); shows single-triangle line integrals cannot reach $\alpha < \beta$ |
| 6 | E-76 (none) | Scoping of upper-bound methods for arbitrary interiors; **stop rule triggered** (no method for every interior has ceiling $\alpha \le 0.09$). Exact surplus identity $E = (\pi/6)K - (\sqrt{3}/2)G - (\pi - \sqrt{3}/2)$ (Lemma 1). One free row over a rigid lattice is an exact 1D recursion (Lemma 2, Prop. 3; confirmed in E-81 §2). | **1** (numerics, ceilings); **0** (written proofs; Lemma 2 & Prop. 3 read by E-81) | Refereed gap unchanged ($0.467$); redirects upper-bound work to lattice-core interiors |
| 7 | E-77 (E-79) | **Theorem B:** rigid local templates ($4^\circ$–$30^\circ$, 4,160 cells, 2,534 templates, 21,063 windows) plus E-74 chains ($< 4^\circ$) give **$M(d) \ge c\,d^2 + 0.082\pi d - 461854$** for all real $d \ge 9\,622\,830$ ($\beta \ge 0.082092$). | **2** (Theorem B, Lemmas 8–10; certificate checked in exact integer arithmetic by E-77 and E-79) | Odd-ring gap drops from $0.467$ to **$0.410$** (87% of measured $\beta \approx 0.0945$); odd rings now need $\alpha < 0.082$ |
| 7 | E-78 (none) | Rigidity obstruction (Prop. 1: global lattice-proximity hypothesis implies the bound itself; **stop rule applied**); local disc rigidity (Lemmas R1–R2); two-free-row measurements ($\alpha \approx +0.0065$ to $+0.0163$) and two-chain relaxation ($+0.103$, above $0.082$); tilt-0 lower bound ($\ge +0.20$ for two rows, $\ge +0.247$ for one). | **0** (written proofs); **1** (numerics) | Refereed gap unchanged ($0.410$); confirms global bounds must average over tilts |
| 8 | E-81 (E-82; E-85 pt 1) | Lattice-core rings $\mathcal{C}_r(K,\Lambda)$: **Theorem P** (passage from straight-wall table to $P_K$ for any $r \ge 1$ via equidistribution); **Theorem F1** ($r=1$: $a_1 = -0.000097$ from 18,226,500-entry table `certB`); **Corollary C** (no odd ring in $\mathcal{C}_1(K,\Lambda)$ is a minimizer for $K \ge K_0$; **$K_0$ non-explicit**, $> 10^{21}$). | **2** (Theorem P; Theorem F1, F1′, Cor. C with **proviso**: `certB` computed in floating point with hand rounding analysis; all 18,226,500 entries matched by E-82/E-85, 12,756 checked in exact arithmetic) | First refereed exclusion of an infinite class of odd rings; global gap unchanged ($0.410$) |
| 8 | E-80 (E-82; E-85 pt 2a) | Two free rows on the straight wall: four-band recursion (Theorem 1), finite weighted-mean reduction (Theorem 2, E-82), periodic-tilt box bound (Prop. 4, E-85). Sampled mean $+0.038$ to $+0.050$; no certified bound (estimated ~600 core-years). | **2** (written straight-wall statements); **1** (sampled numerics, record validity 1) | No certified $a_2$; global gap unchanged ($0.410$) |
| 9 | E-83 (E-85 pt 2b) | Three exchange lemmas on one arc: **Lemma S** (circle motion), **Lemma S⁺** (hinge motion under `(K)`, `(K')` or `(K'')`), **Lemma S′ / Cor. S′** (contact-minimal sets). **Theorem L₁** (one free row under one arc, no equidistribution): 2,264 of 4,160 cells sup-winning; best cell 3573 gives **$K_1 = 2.565\cdot 10^{14}$** (**Cor. C₁** for $\mathcal{C}_1(K,\Lambda)$ under `(K)`; contact-minimal form for scaled lattices $(1+\delta)\Lambda$). | **2** (all written proofs and $K_1$ confirmed; **proviso**: exact check of 5 wall cells ran referee's E-82 exact program, unread by a third party; floating-point proviso on other cells) | Explicit $K_1$ for one free row on one arc; touching on both halves open; global gap unchanged ($0.410$) |
| 9 | E-84 (E-85 pt 2a, 2b) | Two free rows at periodic tilt $27.7958^\circ$ (period 13, cell 4447): no winning cell (sup $+0.2565$, mean $+0.1262$ vs gain $0.1095$), but pointwise winning rectangle $\mathrm{Rect}$ ($+0.0897$ vs $+0.1538$). **Theorem A:** for odd **$K \ge 10^{12}$**, lattice interior between depths $3H$ and $3H + 1.01$ under $\lceil 0.3025\sqrt{K}\rceil + 160$ sides yields $A'$ with $|A'| \ge |A| + 258$; with E-83 Lemma S / S⁺ excludes rings with no kept touching or under `(K)`/`(K')`/`(K'')`. | **2** (Lemmas 3′, P, T, N, Theorem A items 1–3 with **proviso** on computed $B^+ \le 652$ confirmed by independent engine on 80/80 cells; minimizer conclusion via E-83) | Explicit $K_1 = 10^{12}$ for two free rows on one arc; does not cover all of $\mathcal{C}_2$ or contact-minimal sets; global gap unchanged ($0.410$) |

---

## 1. Overview of waves 4 to 9 and the two-constant measure

Version 3 of this write-up (1 Dec 2026) closed the Lean phase of the workstream: the Lean theorem `E99.Reduction.FP19_iff_target` proved (grade 3, compiled on two computers) that `Erdos99.erdos_99` is equivalent to `(FP19)`, and the reduction was filed on lefttosolve.com as pull requests #163902 and #164000. On 1 Dec 2026 at 21:39 UTC the human reopened the workstream to investigate whether `(FP19)` could be attacked directly. Waves 4 through 9 (experiments E-70 to E-85) ran from 1 Dec to 3 Dec 2026. On 3 Dec at 20:05 UTC the human decided to stop the attack and consolidate the refereed results.

Two threads ran through waves 4 to 9:

1. **The non-ring families of `(FP19)`** (wave 4, E-71): tightening the structural constraints on a hypothetical contact-minimal triangle-free minimizer that violates `(FP19)` without being a ring or near-ring.
2. **The ring comparison $(M_K)$** (waves 4 to 9, E-70 and E-73 to E-85): deciding whether the saturated full ring on the regular $K$-gon is ever a minimizer, i.e. whether $K + \nu(P_K) \le M(\operatorname{diam} P_K)$.

In wave 4, E-70 settled regular even full rings ($K \ge 6$, refereed by E-72) and formulated the odd-$K$ comparison as a two-constant race (**Proposition O**, grade 0): if there are constants $\alpha < \beta$ and $C, C'$ such that
$$(\mathrm{RU}_\alpha)\quad K + \nu(P_K) \le c\,d_K^2 + \alpha K + C \qquad (\text{large odd } K),$$
$$(\mathrm{FL}_\beta)\quad M(d) \ge c\,d^2 + \beta\pi d - C' \qquad (\text{large } d),$$
then $(M_K)$ holds for all odd $K \ge (C + C')/(\beta - \alpha)$ in that range, because $\pi d_K = \pi/(2\sin(\pi/(2K))) \ge K$.

Waves 5 to 9 tracked the **odd-ring measure** $\alpha - \beta$ using refereed constants (goal: below $0$):

| After wave | Refereed $\alpha$ (source) | Refereed $\beta$ (source) | Refereed $\alpha - \beta$ | Measured (E-65, grade 1) |
|---|---|---|---|---|
| Wave 3 / Wave 4 | $0.49195$ (E-50 / E-62) | $0$ (lattice translate) | $0.492$ | $\alpha \approx 0.0124$, $\beta \approx 0.0945$ |
| Wave 5 | $0.49195$ (E-73: $0.4741$ unrefereed) | $0.0249$ (E-74 / E-75) | $0.467$ | $\alpha - \beta \approx -0.082$ |
| Wave 6 | $0.49195$ (stop rule on E-76) | $0.0249$ | $0.467$ | |
| Wave 7 | $0.49195$ (stop rule on E-78) | $0.082$ (E-77 / E-79) | **$0.410$** | |
| Wave 8 | $0.49195$ ($-0.000097$ on $\mathcal{C}_1$, E-81 / E-82) | $0.082$ | **$0.410$** | |
| Wave 9 | $0.49195$ (local arc bounds on $\mathcal{C}_1, \mathcal{C}_2$) | $0.082$ | **$0.410$** | |

An outside numerical check on the published Packomania table of best known packings of circles in a circle ($N \le 5000$, sparse above 2600; orchestrator, grade 1, 3 Dec) fits $(N - c\,D^2)/(\pi D)$ with slope $0.074$ to $0.093$, consistent with the refereed $\beta = 0.082$ and E-65's measured $0.0945$.

**Site status (3 Dec 2026, 15:40 UTC).** Both reduction pull requests (#163902 and #164000) remained open with no review comments and no verdict; since 12:58 UTC on 1 Dec the site stopped issuing new leases while processing its queue. No step proof has been filed (filing step proofs is permitted only after merge).

---

## 2. Wave 4: even regular rings and the non-ring families (E-70, E-71, E-72)

### 2.1 Regular even full rings: Theorem E (E-70, refereed by E-72, grade 2)

Let $K = 2h \ge 6$ be even. Parametrize a closed unit-side $K$-gon by edge angles $\theta = (\theta_0,\dots,\theta_{K-1})$ with $e_k = (\cos\theta_k, \sin\theta_k)$ and closure condition $c(\theta) = \sum_{k=0}^{K-1} e_k = 0$. At the regular polygon $\theta^0_k = 2\pi k/K$, the diameter $2R_K = 1/\sin(\pi/K)$ is attained precisely by the $h$ opposite pairs $(p_i, p_{i+h})$ ($0 \le i < h$), while every other non-adjacent pair has distance in $[2\cos(\pi/K),\, 2R_K\cos(\pi/K)] \subseteq [\sqrt{3},\, 2R_K\cos(\pi/K)]$.

- **Lemmas E1–E4 (E-70 §3; refereed by E-72, grade 2).** Along $\theta^0 + t\varepsilon$, each opposite distance $g_i(\theta) = \lvert \sum_{j<h} e_{i+j}\rvert$ expands as $2R_K + t\,\delta_i(\varepsilon) + \frac{t^2}{2}q_i(\varepsilon) + O(t^3)$ (Lemma E1), where $q_i(\varepsilon) \le 0$ by Cauchy–Schwarz, with equality only when $\varepsilon$ is constant on the half-chain (Lemma E2). For any odd mode $m$ with $3 \le m \le K - 3$ and $\varepsilon_k = \cos(2\pi m k/K)$, the first- and second-order closure sums vanish, $\delta_i(\varepsilon) = 0$ for every $i$, and $q_i(\varepsilon) < 0$ for every $i$ (Lemma E3). By the implicit function theorem in $(\theta_0, \theta_1)$, there is an analytic closed-polygon family $t \mapsto \theta(t)$ with $c(\theta(t)) = 0$ exactly and $\lvert \theta(t) - \theta^0 - t\varepsilon\rvert = O(\lvert t\rvert^3)$ (Lemma E4).
- **Theorem E (E-70 §3; refereed by E-72, grade 2).** Let $K \ge 6$ be even and $P_K \cup I$ a *full ring* on the regular unit-side $K$-gon, meaning $I \subset P_K$ is finite and all distances between points of $I$, and from points of $I$ to vertices of $P_K$, are **strictly greater than 1**. Then taking $m = 3$ and small $t \ne 0$ leaves $I$ fixed and keeps adjacent vertices at distance 1, strictly shortens all $h$ diameters $g_i$, and preserves every other pairwise distance in $(1, 2R_K)$. Hence $D(K + \lvert I\rvert) < 1/\sin(\pi/K) = \operatorname{diam} P_K$, and with $\lvert I\rvert = \nu(P_K)$:
  $$K + \nu(P_K) \le M(\operatorname{diam} P_K).$$
  Thus no regular even full ring with $K \ge 6$ is a minimizer. The bound is sharp in $K$: at $K = 4$ the unit square is the minimizer ($D(4) = \sqrt{2}$).

**Strictness caveat (E-72 §2.2, added to E-70).** Replacing "greater than 1" by "at least 1" makes Theorem E **false at $K = 6$** (the regular hexagon with its centre has 7 points, least distance 1, and diameter $2 = D(7)$ by Bateman–Erdős 1951) and leaves a **gap for $K \ge 8$** whenever an interior point is at distance exactly 1 from a vertex. Note also that $(M_K)$ for even $K$ is read with $\operatorname{diam} P_K = 1/\sin(\pi/K)$, not with $d_K = 1/(2\sin(\pi/(2K)))$. E-72 verified the explicit closed-form motion in 40-digit interval arithmetic for $K = 6, 8, 10$ (grade 1).

### 2.2 Odd regular rings in E-70 (grade 0 and grade 1)

The mechanism of Theorem E fails for odd $K$: the space of first-order motions preserving side lengths and all diameters has dimension $K/2 - 1$ (rotation included) for even $K$, but dimension $1$ (rotation alone) for odd $K$ (tested numerically in E-70 §3.1 for $K$ up to 33, grade 1).

E-70 §4 records four further negative findings for odd $K$ (written arguments grade 0, computations grade 1; not refereed by E-72):

- **Proposition O** (section 1 above): reduces odd $(M_K)$ to $\alpha < \beta$.
- **Four tested routes:** (1) Moving a zigzag necklace into the open disc of diameter $d_K$ pushes every second vertex inward by $6.850/K$, losing area $\approx 3.6$ (about 4 points); (2) the conjectured first-layer mean-depth bound $\sqrt{3}/4 + \pi/6 = 0.9566$ is **false** for large $K$: an explicit alternating layer of $K$ points (even $K$, tested up to $K = 10000$) achieves mean depth $0.883$ at $K = 10000$, costing only $O(\sqrt{K})$ in depth times length; (3) the excess budget $(\sqrt{3}/4)K$ allows $O(K)$ wall-zone freedom, so stability gives no global structure; (4) for odd $K \ge 9$, Theorem 2 of E-32 implies a saturated minimizing ring must place an interior point in a sliver of thickness $2\sin(\pi/K)\cos\alpha$ and area $\approx 2\pi/K$ near every vertex, which is not contradictory by itself.
- **Two Oler traps:** Oler's inequality fails on the non-convex room $\Omega_K$ (explicit counterexample: 12-point hexagon ring of side 2, where Oler's formula gives $6.514$ for a room holding 7 points); applying Oler to the convex inner polygon $Q_K$ improves only the constant ($K + \nu(P_K) \le c\,d_K^2 + K/2 - 0.28$), leaving slope $1/2$.

### 2.3 Non-ring families for contact-minimal sets (E-71, refereed by E-72, grade 2)

E-71 tested whether the five non-ring exclusion statements of E-44 (`(BAY)`, `(BEYOND)`, `(REST)`, `(DEEP)` and `(PORT-V)`) could be established for a contact-minimal triangle-free minimizer $A$ (diameter $D$, skeleton $S$, $f = \lvert A \setminus S\rvert$ free points, $k$ diametral pairs, $h$ hull vertices of $S$, stress dimension $s = m + k - 2\lvert S\rvert + 3 \ge 1$). All statements below are **conditional on `(H)`** (bounded faces of the unit graph on $S$ are strictly convex; E-04, grade 2, not in Lean) and use refereed inputs of E-30, E-34, E-47, E-48, Lean bounds of E-12/E-13/E-18/E-68, and Folkman–Graham / isoperimetric bounds.

None of the five statements was established in full, none was refuted, and no reduction to or from the ring comparison was found. E-71 obtained one new identity and three groups of consequences, all **refereed without error by E-72 (grade 2)** (after correcting five printed last digits and the wording on type (4)):

- **Theorem 1 (chord budget, grade 2).** With bounded faces $F$ of $j_F$ sides and $h$ bays of $b_i \ge 1$ steps over hull edges of length $\ell_i$:
  $$\operatorname{per}(\operatorname{conv} S) = \sum_F (j_F - 4) + \sum_{i=1}^h (b_i + \ell_i - 2) + 2(s - 1) + 2(h - k) \le \pi D,$$
  with all four terms $\ge 0$. Charging each bay $b_i + \ell_i - 2$ rather than $b_i - 1$ (E-30 Prop. 6(c)) captures the chord length $\ell_i$.
- **Lemmas 2–3 and Theorem 4 (bay and face thresholds, grade 2).** A wide hull edge ($\ell_i = D$, or $\ell_i < D$ with angle $\psi_i \ge 90^\circ$) forces total bay charge $\ge 2D - 4$ (Lemma 2). For non-wide bays, capacity against charge satisfies $\lfloor g_b(\ell)\rfloor \le r_b(b + \ell - 2)$ with $\gamma^+(25) = 5.98208$ and $\gamma^+(26) = 6.21339$, and both $g_b(\ell)$ and $\kappa(j)$ are bounded by the superadditive quadratic $q(t) = 0.12106\,t^2 + 1.2792\,t$ (Lemma 3). For $D > \sqrt{2}\,b_{\max}$, $f \le \max(\rho(J), \gamma^+(b_{\max}))\cdot(\pi D - 2(s-1) - 2(h-k))$, and $J \le 67$, $b_{\max} \le 25$ give $f \le 18.90\,D$ and `(FP19)`. Hence a violator of `(FP19)` has **$J \ge 68$ or $b_{\max} \ge \min(26,\, D/\sqrt{2})$**; in particular $b_{\max} \ge 15$ always, and **$b_{\max} \ge 26$ if $n \ge 1266$** (sharpening E-47/E-59's 13 steps).
- **Theorem 5 and Corollary 6 (everything outside a large face, grade 2).** For a bounded face $P$ with $j$ sides and $x = \pi D - j$: if $x < 2D - 8$, no hull edge is wide and all free points outside $P$ (other faces, pockets, and outside $\operatorname{conv} S$) number at most
  $$f - \lvert F \cap P\rvert \le q(x + 4) = 0.12106\,(x + 4)^2 + 1.2792\,(x + 4).$$
  This gives `(REST)` with $C = 19$ whenever $x \le 12.5\sqrt{D} - 9.4$ and $x < 2D - 8$. For **near-rings** ($x < 21.8$ and $D \ge 14.9$; every near-ring of E-34 has $x < 21.8$ by E-48 Cor. 6.7′(1)), a verified knapsack bound (recomputed independently by E-72) gives **at most 90 free points outside $P$** (before: 1,134 for other faces alone, with no bound outside $\operatorname{conv} S$), every other face has $\le 29$ sides, and every bay has $\le 26$ steps.
- **Theorem 7 (voids without outside hypotheses, grade 2).** For any bounded face $P$ with $j \ge 5$ sides: (a) the number of tracks avoiding $P$ satisfies $W \le 3(k - j) + 15 - 5s \le 3x + 10$ (before: $5x + 10$); (b) if $j \ge \frac{6}{7}\pi D + \frac{25}{7}$, then $W \le \frac{3\pi}{5}D - 0.2\,j$ (`(PORT-V)` with $C = 0$); (c) if $x < 2D - 8$, then $A(P) \le N(P) + j/2 + H(x)$ with $H(x) = 2.37106\,x^2 + 20.2477\,x + 42.054$; (d) if $21.8 \le x \le 0.1194\,D - 9.18$, then $N(P) \ge A(P)/4$ (flat sides are forced, regardless of free points outside $P$). Round voids ($N(P) = o(D^2)$) now contradict for $j > 0.9254\,\pi D$ with no hypothesis on outside free points (before: $0.9780$).

**Wording correction on type (4) (E-72 §3.1).** Type (4) of E-34 Corollary 6.7 ($f_{\mathrm{beyond}} \ge A(P)/4$) is *not* ruled out for all $x < 2D - 8$ (it is impossible in the range of Theorem 7(d), where $A(P)/4 - q(x+4) \ge 691$). Rather, by Theorem 7(c) it is not needed as a separate type: for $x < 2D - 8$ the alternatives are (1), (2), or $H(x) > A(P)/2$. E-72 §3.1 added a two-line argument (grade 0, unrefereed) that type (4) cannot be the sole surviving type in Corollary 6.7′ when $x < 2D - 8$.

**Remaining four cases of a violator of `(FP19)` ($P$ largest face, $x = \pi D - j_P$):** (1) $j_P \le 67$ with a bay of $\ge \min(26, D/\sqrt{2})$ steps; (2) $j_P \ge 68$ and $x < 21.8$ (ring or near-ring, $\le 90$ free points outside $P$); (3) $j_P \ge 68$, $21.8 \le x \le 0.1194\,D - 9.18$ with flat sides ($N(P) \ge A(P)/4$); (4) $j_P \ge 68$ and $x > 0.1194\,D - 9.18$.

---

## 3. Wave 5: the first positive lower constant and the single-triangle ceiling (E-73, E-74, E-75)

### 3.1 Lower constant $\beta = 0.0249$: zigzag chains on terraces (E-74, refereed by E-75, grade 2)

E-74 gave the first written argument establishing $(\mathrm{FL}_\beta)$ with $\beta > 0$ (previously only $\beta = 0$ was known). Starting from a translate $(\Lambda + u) \cap B$ of the triangular lattice inside an open disc $B$ of diameter $d$, on each boundary terrace whose boundary tilt $\varphi$ lies in $[\theta_1, \theta_2]$ (with $\tan\theta_2 \le 1/5$), E-74 replaces the top lattice row by an explicit alternating zigzag chain between the disc chord and the line at height 1 above the row below, then averages the net point gain over all translates $u$ in a fundamental cell $[0,1) \times [0,H)$. Averaging eliminates lattice-point remainder terms and yields $C' = 0$.

- **Theorem A (E-74 §3; refereed by E-75, grade 2).** For $0 < \theta_1 < \theta_2 \le \arctan(1/5)$ and every real $d \ge d_0(\theta_1) = 2(\sqrt{3} + 0.1)/(1 - \cos\theta_1)$,
  $$M(d) \ge c\,d^2 + \beta(\theta_1, \theta_2)\,\pi d, \qquad \beta(\theta_1,\theta_2) = \frac{4\sqrt{3}}{\pi}\int_{\theta_1}^{\theta_2} \bar{G}(\tan\varphi)\sin\varphi\,d\varphi,$$
  with no error term ($C' = 0$). Here $\bar{G}$ is the explicit translate-averaged chain gain of E-74 §3.9, shown monotone on each grid step by Lemma 2 so that lower Riemann sums are rigorous lower bounds.

E-75 verified Lemmas 1–7 and Theorem A line by line with no error or gap, built 218 sets in double precision, 33 in 40-digit arithmetic and 400 random sets (0 failures), and recomputed the lower sums in interval arithmetic (`beta_iv.py`):

| $\theta_1$ | E-74 lower sum (double) | E-75 certified lower bound (interval) | Valid for all $d \ge d_0(\theta_1)$ |
|---|---|---|---|
| $0.05^\circ$ | $0.02492$ | **$0.0249718$** | $9\,622\,830$ |
| $0.1^\circ$ | $0.02475$ | $0.0248006$ | $2\,405\,708$ |
| $0.2^\circ$ | $0.02441$ | $0.0244592$ | $601\,428$ |
| $0.5^\circ$ | $0.02339$ | $0.0234447$ | $96\,229$ |
| $1^\circ$ | $0.02174$ | $0.0217861$ | $24\,058$ |
| $2^\circ$ | $0.01852$ | $0.0185694$ | $6\,015$ |

Thus **$(\mathrm{FL}_\beta)$ holds with $\beta = 0.0249$ and $C' = 0$ for all $d \ge 9.63 \cdot 10^6$** (exact $d_0(0.05^\circ) = 9\,622\,830$). The family ceiling as $\theta_1 \to 0$ is about $0.0251$. After wave 7 (E-77, E-79), E-74 was corrected to clarify that the figure $0.0984$ is the adiabatic formula without end losses, not a ceiling of single-row chains.

### 3.2 Upper constant $\alpha = 0.4741$ and method ceiling (E-73, unrefereed, grade 0)

E-73 sharpened the Delaunay-excess line-integral bound of E-49 and E-50 ($E \ge 0.0069732\,K - 0.149$, $\alpha = 0.49195$, grade 2) in two ways: (1) **Lemma T** lowers the single-triangle constant for the corner-weighted charge $\Phi_6(T) \le C_T\,\mathrm{ex}(T)$ from $\kappa_3 = 18.798672$ to $C_T = 11.06$ (best possible $2\pi\sqrt{2}(2+\sqrt{3})/3 = 11.05404\dots$), using hand proofs on two regions and an interval-arithmetic certificate on the third; (2) anchoring each Crofton chord at an interior triangle charges both ends of the chord against the anchor orientation, with the worst-case anchor direction computed by Fourier series (Lemma P).

- **Theorem 2 (E-73, unrefereed, grade 0 + interval step):** for all $K \ge 3$, $E \ge 0.0224433\,K - 0.13636\ln K - 1.5912$, giving
  $$K + N \le c\,d_K^2 + 0.474085\,K + 0.15746\ln K + 2.8373,$$
  hence **$\alpha = 0.4741$ with $C = 4.14$**. Without a logarithmic term (**Theorem 1**, grade 0): $E \ge 0.0200093\,K - 1.388$, giving $\alpha = 0.476896$, $C = 2.61$. Without the computer step (using $\kappa_3$ of E-50): $\alpha = 0.484753$ (with log) and $0.486407$.
- **Method ceiling (E-73 §9, grade 0):** no anchor design using $\Phi_6$ can give $\alpha < 0.47265$ (slope $\le 0.023684$), and no single-triangle weight can give $\alpha < 0.46221$ (slope $\le 0.032725$) if Proposition Z of E-63 holds. On stored rings ($K \ge 1001$, grade 1), the measured excess is $\approx 0.42$ per side and is spread across the first four slabs under the wall (38–45%, 35–40%, 15–22%, 2–5%), so the line-integral bounds capture only 1.6% (refereed) to 5% (unrefereed) of the true excess.

*(Discrepancy noted in section 8: E-73 §2 labels its five inputs (I1)–(I5) from E-49 and E-50 as grade 0, though E-62 and E-63 refereed all five to grade 2 on 30 Nov 2026.)*

---

## 4. Wave 6: scoping upper-bound methods for arbitrary interiors (E-76)

Wave 6 asked one scoping question under a stop rule: is there a registry-based upper-bound method for $(\mathrm{RU}_\alpha)$ covering every interior whose best possible value is $\alpha \le 0.09$? E-76 answered **no** and triggered the stop rule. Everything in E-76 is grade 1 (numerics) or grade 0 (written lemmas), except Lemma 2 and Proposition 3, which E-81 §2 read line by line and confirmed.

- **Exact surplus identity (E-76 Lemma 1 and Corollary 1, grade 0).** Writing $\Omega$ for $P_K$ minus the open unit discs around its vertices and $G = \lvert X\rvert - \frac{2}{\sqrt{3}}\operatorname{area}(\Omega)$ for the packing surplus in $\Omega$,
  $$E = \frac{\pi}{6}K - \frac{\sqrt{3}}{2}G - \left(\pi - \frac{\sqrt{3}}{2}\right), \qquad \alpha(X) = \frac{G}{K} - 0.104600 + \frac{2.6276}{K}.$$
  Stored rings have $G/K \in [0.112, 0.118]$; Oler's inequality allows $0.6046$; closing odd rings against wave 7's $\beta = 0.082$ requires $G \le 0.1866\,K + C$ (equivalently $E \ge 0.362\,K - C$).
- **Ceilings of methods covering arbitrary interiors (grade 1 / grade 0):**
  - *Fixed $J$ rows under the wall (Method A0) and bounded-range wall clusters (Method C):* ceiling $\alpha \to 1/2$ as $K \to \infty$. Explicit buckled bands of $J$ rows in registry with the wall cost only $O(\sqrt{K})$ in total (for four rows: $0.26$, $0.20$, $0.15$ per side at $K = 1000, 2000, 4000$), pushing the linear excess down to where registry ends (depth up to $\approx 0.5\,K^{1/3}$ rows).
  - *Recursion over wall-like chains reading registry off the next row (Method A):* stops at $\alpha \approx 0.15$ to $0.25$ on stored rings.
  - *Flat-wall strips (Method D, Füredi 1991):* ceiling $\alpha \ge 0.131$ (one flat side) or $\ge 0.209$ (two flat sides).
- **Lattice-core class (Method B):** restricting to interiors that coincide with a single triangular lattice below depth $D$ yields low values: for one free row ($D = \sqrt{3}$), **Lemma 2 and Proposition 3** reduce the straight-wall problem to an exact 1D recursion (read and confirmed by E-81 §2) with measured tilt-mean $\alpha = -0.0435$, and for $D = 6.5$ measured $\alpha = +0.0075$ to $+0.016$.
- **Erratum (E-78 §6, E-80 §6):** E-76 §4.6 originally stated that one free row cannot bring the wall cost below $0.443$ at any tilt; this is false at tilt $0$ (where E-78 achieves wall cost $\le 0.219$, cell value $\ge +0.247$), and E-76 was corrected to restrict that figure to the 60 computed tilts $0.25^\circ$ to $29.75^\circ$.

---

## 5. Wave 7: lower constant $\beta = 0.082$ and the rigidity obstruction (E-77, E-78, E-79)

### 5.1 Lower constant $\beta = 0.082$: rigid local templates (E-77, refereed by E-79, grade 2)

To raise $\beta$ beyond the $0.0251$ ceiling of E-74's small-tilt zigzag chains, E-77 extracted 2,379 local gain events from E-65's saved free-boundary sets, simplified and optimized them into **rigid templates** $T = (Z_T, A_T)$ (removed lattice sites $Z_T$, added points $A_T$, gain $g(T) = \lvert A_T\rvert - \lvert Z_T\rvert \ge 1$) valid over small tilt intervals of width $\Delta = \pi/28800 = 0.00625^\circ$ from $4^\circ$ to $30^\circ$, and packed non-conflicting depth windows $(T, \mathrm{lo}, \mathrm{hi}]$ into a certificate covering all **4,160 tilt cells** (2,534 templates, 21,063 windows; gains 1 in 2,306 templates, 2 in 193, 3 in 35; the last 11 cells above $29.93^\circ$ are empty). Combining these templates on $[4^\circ, 30^\circ]$ with E-74's zigzag chains below $4^\circ$ and averaging over lattice translates gives:

- **Theorem B (E-77 §3.6; refereed by E-79, grade 2).** Let $\theta_2 = \arctan(0.0699268119435104)$ (just below $4^\circ$) and $0 < \theta_1 < \theta_2$. For every real $d \ge \max(2(\sqrt{3} + 0.1)/(1 - \cos\theta_1),\, 10192)$,
  $$M(d) \ge c\,d^2 + \bigl(\beta_{\mathrm{chain}}(\theta_1, \theta_2) + \beta_T\bigr)\,\pi d - C', \qquad C' = 461854,$$
  where $\beta_{\mathrm{chain}}(\theta_1,\theta_2)$ is the E-74 integral on $[\theta_1, \theta_2]$ and $\beta_T = 4\sqrt{3}\,S_1/28800$.

**Independent verification (E-79).** E-79 verified Lemmas 8–10 and Theorem B line by line with no error or gap (including all eight pairwise distance cases and the junction between chains and templates at $4^\circ$). E-79 wrote an independent exact-integer verifier (`verify79.py`) from the text alone and checked conditions `(T)`, `(W1)`, `(W2)` on all 4,160 cells, 2,534 templates, 21,063 windows and **46,157,420 triples** (0 failures; 13 deliberate mutations rejected), and built 20 full-arc template sets (48.6 million added points) and 20 joint chain+template sets at the $4^\circ$ junction (0 failures, grade 1). Certified values:

- Template constant: $S_1 = 320018004514421/2^{40}$, $G_1 = 24240$, $\beta_T \ge 0.0700168740013$ (templates alone give $M(d) \ge c\,d^2 + 0.070016\,\pi d - 461854$ for all $d \ge 10192$).
- Chain constant (interval arithmetic): $\beta_{\mathrm{chain}}(0.05^\circ, \theta_2) \ge 0.012075245$.
- **Combined bound:** $\beta \ge 0.082092$, so
  $$M(d) \ge c\,d^2 + 0.082\,\pi d - 461854 \qquad \text{for every real } d \ge 9\,622\,830.$$
  At smaller thresholds (same $C' = 461854$): $\beta \ge 0.0819$ ($d \ge 2\,405\,708$), $0.0815$ ($d \ge 601\,428$), $0.0805$ ($d \ge 96\,229$), $0.0789$ ($d \ge 24\,058$), $0.0756$ ($d \ge 10\,192$).

Because $C' = 461854$ is large, the bound exceeds $c\,d^2$ only for $d > 1.8 \cdot 10^6$ and exceeds E-74 only for $d > 2.6 \cdot 10^6$. This does not affect large-$K$ applications. Refereed $\beta = 0.082$ reaches 87% of E-65's measured $0.0945$ and lowers the refereed odd-ring measure $\alpha - \beta$ from $0.467$ to **$0.410$**. E-77's first-pass single-row search (grade 1) found $0.062$ to $0.063$ with cooperating terraces and $0.034$ with independent terraces (lower estimates, not upper bounds; E-79's wording correction was applied to E-77 v2 and E-74 v3).

### 5.2 The rigidity obstruction and two free rows (E-78, unrefereed, grade 0 and grade 1)

Wave 7's upper-bound experiment E-78 tested whether a global rigidity statement could supply a reference lattice from the excess budget, triggering the plan's stop rule:

- **Proposition 1 and 1′ (E-78, grade 0):** if every interior with excess $E < B K$ were close to a single lattice at depth $h$ on all but $\varepsilon K$ sides (statement $R(B)$ for one $\varepsilon \le 1/16$ and $h \ge 4$), then every interior would satisfy $E \ge (B - 14\varepsilon)K - 14$, because a local defect costs only a bounded amount, so a ring with linear margin below $B K$ could carry defects on a positive fraction of its sides. Thus $R(B)$ *is* the desired bound itself, not a weaker intermediate step.
- **Local rigidity (Lemmas R1, R2, Corollary R3, grade 0):** unconditionally, a disc of radius $\rho$ with excess $\delta \le 1/(900(\rho + 4))$ is a lattice patch within $300(\rho + 4)\delta$. Applying this at depth $h$ requires excess $O(K/h^2)$, which an $O(K)$ budget does not force.
- **Lattice-core interiors and two free rows (grade 1 / grade 0):** for interiors equal to one lattice below depth $D$, the missing step reduces to a single mean-over-tilts cell bound ($\ge 0.362$ for $\beta = 0.082$). Measured values (grade 1): $\alpha \in [-0.044, -0.020]$ for one free row, $[+0.0065, +0.0163]$ for two free rows ($D = 3H$), and $[+0.008, +0.017]$ for three free rows. A two-chain relaxation (soundness written, grade 0) gave floating-point mean $+0.103$ (above $0.082$). Explicit constructions at tilt $0$ (grade 0) give cell value $\ge +0.20$ for two free rows and $\ge +0.247$ for one free row, confirming that any bound below $0.082$ for the full ring must average over tilts. Any bound linear in local misorientation is capped at $E \ge 0.21\,K$.

---

## 6. Wave 8: rings with a lattice core (E-80, E-81, E-82, E-85 part 1)

Wave 8 targeted the restricted class $\mathcal{C}_r(K, \Lambda)$ of interiors $X \subset P_K$ (all mutual and vertex distances **$\ge 1$**, equality allowed) that coincide with a single unit lattice $\Lambda$ at depth $\ge D = (r + 1)H$ (leaving $r$ free rows under the wall). Because this restricts the interior class, it does not move the global odd-ring measure ($0.410$).

### 6.1 Passage to the ring and one free row: Theorems P, F1 and Corollary C (E-81, refereed by E-82 and E-85 part 1)

E-81 defined a straight-wall displaced-window problem for $(r, \ell, \eta)$ (wall vertices within $\eta$ of $(i, 0)$, $0 \le i \le \ell$; free points in $[-\eta, \ell+\eta] \times [H-\eta, D+\eta]$ at distance $\ge 1$ from the wall, from each other, and from lattice points at depth $\ge D+\eta$). A *table* partitions $[0, \pi/6]$ into tilt cells and the translation cell $Q_0 = [-1/2, 1/2] \times [-H/2, H/2]$ into boxes with integer upper bounds $k_{c,b}$ satisfying property `(W)`, having tilt-and-translation mean $\bar{k}$ and supremum-over-translation mean $\hat{k}$.

- **Theorem P (E-81 §1, §5; refereed by E-82, grade 2).** For any $r \ge 1$ and any table for $(r, \ell, \eta)$ ($\ell \ge r + 2$) satisfying `(W)`, for every $\varepsilon > 0$ there exists $K_0$ (depending only on the table and $\varepsilon$, uniform in $\Lambda$ and $X$) such that for all $K \ge K_0$, every unit lattice $\Lambda$, and every $X \in \mathcal{C}_r(K, \Lambda)$:
  $$\lvert Y\rvert \le \left(\frac{\bar{k}}{\ell} + \varepsilon\right)K, \qquad K + \lvert X\rvert \le c\,d_K^2 + \left(\frac{\bar{k}}{\ell} - r + \varepsilon\right)K.$$
  The proof uses van der Corput's exponential-sum estimate (Kuipers and Niederreiter, Theorem 2.7, confirmed in the book by E-82) to show uniform equidistribution of window translations as the polygon wall turns (error $O(K^{2/3})$), and Krätzel (2004) to count the lattice core inside smooth discs (checked by E-82 in two secondary sources; the original paper was not reached, and is needed only for the explicit error in Theorem F1′).
- **Theorem F1 (E-81 §1, §4; refereed by E-82, grade 2 with proviso).** For $r = 1$ ($D = \sqrt{3}$), using the 1D neighbour-separation recursion of Lemma W / W′ with $\ell = 40$, $\eta = 10^{-3}$, 96 depth cells, 2,095 tilt cells and 8,700 translation boxes per cell (table `certB`, **18,226,500 entries**), Theorem P gives
  $$K + \lvert X\rvert \le c\,d_K^2 + (a_1 + \varepsilon)K \qquad (K \ge K_0(\varepsilon)),$$
  with **$a_1 = -71305/729060000 = -0.000097$** (rounded up; exact $-0.000097804\dots$; the coarser table `certA` gives $+0.012458$).
- **Theorem F1′ (explicit sup bound, grade 2 with proviso):** using $\hat{k}$ avoids equidistribution and gives $K + \lvert X\rvert < c\,d_K^2 + 0.096993\,K + 4\,072\,896 + 88(K/\pi)^{2/3} + 1103\sqrt{K/\pi}$ for all $K \ge 40\,213\,386$. Because $0.096993 > 0.082$, the mean over translations is essential for Corollary C.
- **Corollary C (E-81 §1, §6; with Theorem B of E-77; refereed by E-82, grade 2 with proviso).** There is $K_0$ such that for every odd $K \ge K_0$, every unit lattice $\Lambda$ and every $X \in \mathcal{C}_1(K, \Lambda)$, the ring $W \cup X$ has fewer than $M(d_K)$ points and is therefore not a minimizer. **$K_0$ is non-explicit** (Lemma E uses a non-quantitative trigonometric-polynomial approximation) and astronomically large: at least $10^{21}$ with `certB`, and of order $10^{42} C_E^3$ as written.

**Proviso on `certB` (E-82 summary item 12; updated by E-85 part 1).** Theorem F1, Theorem F1′ and Corollary C require every entry of `certB` to satisfy `(W)`. The table was computed in IEEE double precision with safety margins (`MR = 10^{-9}`, `MQ = 10^{-12}`) and a hand rounding analysis (confirmed sound by E-82 under the stated assumptions on `cos`/`sin` accuracy, at most $10^{-15}$, and no floating-point reordering), not in interval arithmetic. E-82 checked 12,756 entries (6,517 of `certA`, 6,239 of `certB`) in exact integer arithmetic (`exact82.py`, 0 mismatches) and recomputed all of `certA` (4,401,600 entries) plus 284 tilt cells of `certB` in an independent floating-point program (`scan82.py`, 0 mismatches). In wave 9, **E-85 part 1** ran `scan82.py` on the remaining 1,811 tilt cells (15,755,700 entries, 0 mismatches), so **all 18,226,500 entries of `certB`** match an independent program (identical array sha256). The rounding proviso remains for entries outside the exact samples (12,756 in E-82 plus 43,500 in E-83/E-85 part 2b). E-81 v3 applied all seven wording corrections requested by E-82 (confirmed in E-85 part 2b §6).

### 6.2 Two free rows on the straight wall (E-80, refereed by E-82 and E-85 part 2a)

E-80 designed a four-band dynamic-programming recursion for $r = 2$ ($D = 3H$) on the straight wall (exact wall $(k, 0)$).

- **Refereed written statements (grade 2):** Lemma 1, Theorem 1 (the recursion upper-bounds free-set counts), Lemmas 2–3, Proposition 5, and Theorem 2 (reduces the straight-wall constant $A_2$ to a finite weighted mean over tilt boxes and translation cells via Weyl's criterion, dropping the supremum over translations at all but countably many tilts) were refereed without error by E-82. Proposition 4 (the box bound around a periodic tilt) was refereed without error by E-85 part 2a. E-80 v4 added the tie-breaking rule for equal lags (E-85 correction 9; checked in E-85 part 2b).
- **Numerics and cost (grade 1; record validity 1):** Over 30 tilts, 160 depth cells and windows of length 100, the sampled mean is **$+0.038$** (slope) to **$+0.050$** (count), below $0.082$; explicit free sets on the same windows give $-0.003$. However, **no certified bound** was obtained: one certified box around the periodic tilt $13.1736^\circ$ gave $+0.114$ (mean) and $+0.136$ (sup), above $0.082$, and a full certified run via Theorem 2 is estimated at **~600 core-years** ($8 \cdot 10^7$ runs at 160 depth cells). As E-82 §12 and E-84 §8 note, E-80's runs bound the exact-wall straight model rather than the displaced-wall window problem of Theorem P.

---

## 7. Wave 9: local exchange on one arc with explicit sizes (E-83, E-84, E-85)

To eliminate non-explicit equidistribution thresholds $K_0$ and the 600-core-year global table for two free rows, wave 9 compared a ring against E-77 templates **locally on a single arc** of $P_K$. Every written proof in E-83 and E-84 was checked line by line without error by E-85 (parts 2a and 2b). Neither result covers arbitrary interiors, so the global odd-ring measure stays at $0.410$.

### 7.1 The three exchange lemmas (E-83 §2, refereed by E-85 part 2b, grade 2)

Let $A = W \cup X$ be a ring on $P_K$ (odd $K \ge 5$; interior distances $\ge 1$, equality allowed), and suppose an arc $J \subset W$ of consecutive wall vertices and nearby free points are replaced by a new set to obtain a 1-separated set $A' \supseteq W \setminus J$ with $\lvert A'\rvert \ge \lvert A\rvert$. E-83 established three exchange lemmas (all checked without error by E-85 part 2b):

- **Lemma S (explicit circle motion, grade 2).** Moves the kept wall vertices $W \setminus J$ smoothly onto a slightly smaller circle while keeping all other points fixed, producing a 1-separated set of size $\lvert A'\rvert$ and diameter $< d_K$ (also stated for any E-32 ring polygon via Lemma 2 of E-32 and `(G)` of E-16). Unit distances *inside* $X$ and among new points are allowed, but **every point of $A' \setminus (W \setminus J)$ must be at distance strictly greater than 1 from every kept vertex $W \setminus J$** (and strictly less than $d_K$ from every point of $A'$).
- **Lemma S⁺ (hinge motion, grade 2).** For $\lvert J\rvert \ge 2$, pivots one half of the kept wall around a kept vertex $w_c$ opposite $J$. Weakens strictness to a cut condition `(2b)` across the two halves of $W \setminus J$: in particular it applies under **`(K)`** (no kept interior point touches a vertex of one chosen half), **`(K')`** (no unit-distance chain in the interior joins the two halves), or **`(K'')`** (at most $\lvert A'\rvert - \lvert A\rvert$ kept interior points touch one half, which can be deleted).
- **Lemma S′ and Corollary S′ (contact-minimal sets, grade 2).** Matches `IsContactMinimal` and `minimizer_of_sep_of_diam_le` in `lean/ContactMinimal.lean` (no Lean file for S′). Requires **no motion and no condition on the kept points** and works with equal counts $\lvert N\rvert \ge \lvert R\rvert$, provided $R$ contains an endpoint of a unit pair of $A$ and every new point in $N$ is at distance **strictly greater than 1** from every other point of $(A \setminus R) \cup N$ and at distance $\le \operatorname{diam} A$ from all of them.

**Open strictness case (E-83 §10.1 item 1; confirmed open by E-85 part 2b §3).** No refereed lemma covers a ring whose kept free points touch both halves of $W \setminus J$ (more than $\lvert A'\rvert - \lvert A\rvert$ points per half) and are connected across the interior by unit-distance chains. E-85 part 2b §3 adds an **unrefereed Remark R (grade 0)**: if no two opposite kept vertices at distance $d_K$ are both touched (`(P1)`), then $(A', d_K)$ is peelable (E-32 Lemma P) and a motion exists by `(G)` of E-16. Even if Remark R holds, a ring with a full touching free row along both halves stays open.

### 7.2 One free row on one arc: Theorem L₁ and $K_1 = 2.565 \cdot 10^{14}$ (E-83, refereed by E-85 part 2b)

In `logs/E-83-gains.md`, E-83 computed the exact per-cell free-boundary gains $\gamma_m$ from E-77's certificate across all 4,160 tilt cells (mean $0.08079$; 11 cells have $\gamma_m = 0$; largest gains $0.10$ to $0.12$ occur at $5^\circ$–$8^\circ$ and $27.5^\circ$–$29.5^\circ$, while low-period tilts are weak places). Comparing $\gamma_m$ against the supremum wall value $\hat{k}_m$ from E-81's table `certB` over the closed-interval overlap $\mathcal{C}(m)$ of Lemma B yields **2,264 sup-winning cells** out of 4,160 (2,265 with positive-length overlap, differing at cell 1919; 4,149 cells are mean-winning): all 4,160 cells were independently confirmed by E-85 part 2b.

- **Theorem L₁ (E-83 §6; Lemmas A, Q, F, W″, B and Proposition K; refereed by E-85 part 2b, grade 2 with proviso).** Let $m$ be a sup-winning tilt cell, $K \ge K_1(m)$ odd, and let $A = W \cup X$ be a ring on $P_K$ whose interior under one arc of cell $m$, between depths $\sqrt{3}$ and $30$, coincides with a scaled unit lattice of least distance $s \in [1,\, 1 + \delta_{\max}]$. Then:
  - **(i)** if `(K)` (or `(K')`, `(K'')`) holds, $A$ is not a minimizer;
  - **(ii)** if $s > 1$, $A$ is not contact-minimal (via Corollary S′).
- **Best cell 3573 and Corollary C₁ (grade 2 with proviso).** Cell 3573 ($22.33125^\circ$ to $22.33750^\circ$, wall cell 1559, arc of $K/57600$ sides, one template window of gain 1 with $\gamma = 0.069584$) yields
  $$K_1 = 2.565 \cdot 10^{14}$$
  (independently confirmed to 60 digits and in 50-digit interval arithmetic by E-85 part 2b: $2.56426 \cdot 10^{14}$ at $\delta_{\max} = 0$ and $2.56428 \cdot 10^{14}$ at $\delta_{\max} = 3.8 \cdot 10^{-8}$). In particular (**Corollary C₁**), for every odd $K \ge 2.565 \cdot 10^{14}$ and every unit lattice $\Lambda$, no ring in $\mathcal{C}_1(K, \Lambda)$ satisfying `(K)` is a minimizer.
- **Mean form (Theorem L₁ᵐ, E-83 §6.5, grade 2):** replaces $\hat{k}_m$ by the cell mean via Proposition D of E-81; $K_1^m$ is non-explicit ($> 4.5 \cdot 10^{22}$).

**Proviso and limits.** Both E-83 and E-85 part 2b confirmed all **43,500 entries** of 5 wall cells (covering 9 tilt cells, including cell 3573) in exact integer arithmetic (0 mismatches); however, both ran the referee's E-82 exact program `exact82.py`, which no third party has read, and the remaining wall cells keep the floating-point proviso of E-82. For Theorem L₁ (ii), contact-minimal sets are triangle-free and cannot contain an unscaled lattice ($s = 1$); the theorem covers **scaled lattices** $(1+\delta)\Lambda$ ($\delta \le 3.8 \cdot 10^{-8}$ with stored tables, up to $10^{-4}$ with five re-run floating-point wall cells), not individually displaced points (some E-77 template margins are as small as $2.7 \cdot 10^{-14}$).

### 7.3 Two free rows at one periodic tilt: Theorem A and $K_1 = 10^{12}$ (E-84, refereed by E-85 parts 2a and 2b)

E-84 studied two free rows ($D = 3H$) near the periodic tilt $\tau_u = 27.795772^\circ$, lattice direction $(15,7)$ (wall vector $(8,7)$, period $P = 13$, row spacing $h = H/13 = 0.0666173$, cell 4447 of E-77 with mean gain $\gamma = 0.10945$). Every table of all 632 cells (120 in run A, 512 in run B) was checked in exact integer arithmetic by both E-84 (`verify_tables.py`) and E-85 (`tabcmp85.py`), and all 48 geometric constants were confirmed in 200-bit interval arithmetic for all real $K \ge 10^{12}$ by E-85 (`consts85.py`, 0 failures).

- **No winning cell in the plan's sense (Run B, 512 cells, pieces of 156 sides, 80 depth cells, $\eta = 0.009$, $\eta_w = 0.001$):** the certified wall value is at most **$+0.2565$** (sup over translations, 352 free points; $+0.2564$ rounded to nearest) and **$+0.1262$** (mean over translations, 331.686 points), both above $\gamma = 0.10945$. Moreover, E-84 §7 shows that translations along an arc near a periodic tilt are *not* equidistributed on the torus at any $K$: pieces visit only 26 horizontal lines $\varphi_0 + k/26$ (no mean-over-arc theorem is established).
- **Pointwise winning rectangle (Run A, 80 cells, pieces of 312 sides, $\eta = 0.0055$, $\eta_w = 0.001$):** on
  $$\mathrm{Rect} = \bigl\{\varphi \in [44/128,\, 84/128],\; s \in [11h/16,\, 13h/16]\bigr\} \qquad (3.9\% \text{ of translations}),$$
  Run A certifies $B^+ \le 652$ free points per 312-side piece (wall value $\le 652/312 - 2 = +0.08974$), while E-77 template T0 gains $2/13 = +0.15385$ per side (48 points per 24 periods: 964 ring points vs 984 free-boundary points, margin 20 points per piece). E-85's independent integer engine `rec85.py` confirmed $B^+ \le 652$ on **all 80 cells of $\mathrm{Rect}$** (and reproduced E-84's sequences digit for digit on 84 cells under E-84's equal-lag rule).
- **Theorem A (E-84 §6.5; Lemmas 3′, P, T, N; refereed by E-85 parts 2a and 2b, grade 2 with proviso).** Let $K \ge 10^{12}$ be odd and $\Lambda$ a unit lattice. Suppose an interior $X$ of $P_K$ satisfies `(H)`: in the sector of $\lceil 0.3025\sqrt{K}\rceil + 160$ sides following the tangent point of one of the six period directions of $\Lambda$, the points of $X$ at depth in $[3H,\, 3H + 1.01]$ are exactly those of $\Lambda \cap P_K$. By Lemma T, among four consecutive depth levels $h$ (along which $\varphi$ steps by $7/26$), at least one lands in $\mathrm{Rect}$ and supplies a stretch of $N_p \ge 15$ consecutive 312-side pieces. Replacing the $312 N_p - 1$ wall vertices $J$ and their free points by the local template set $N$ of Lemma N yields a 1-separated set $A'$ containing $W \setminus J$ whose new points lie in $P_K$ at depth $\in [0.007, 3H)$, at distance $> 1.9$ from $W \setminus J$, at distance $< d_K$ from every point of $P_K$, and with
  $$\lvert A'\rvert \ge \lvert A\rvert + 20 N_p - 42 \ge \lvert A\rvert + 258.$$
- **Minimizer conclusion via E-83 (E-85 part 2b §2):** combining Theorem A with E-83's refereed exchange lemmas shows that $A = W \cup X$ is not a minimizer whenever no kept point of $X$ touches a vertex of $W \setminus J$ (Lemma S), or under `(K)`, `(K')`, or `(K'')` with gain $\ge 258$ (Lemma S⁺).

**Proviso and limits.** Theorem A rests on the computed bound $B^+ \le 652$ on the 80 cells of $\mathrm{Rect}$ (tables exact, sequences confirmed by an independent integer engine in E-85; the program `cellw` itself is tested, not formally verified). Theorem A does **not** cover the whole class $\mathcal{C}_2(K, \Lambda)$ (rings with touching free points on both halves stay open), does **not** cover contact-minimal sets (Corollary S′ requires strict distance $> 1$ between new points and kept points, whereas $N$ meets the kept lattice at distance 1), and the six mirror directions are not written out. E-84 v3 applied corrections 1–8, 10 and 11 of E-85 (added lines checked in E-85 part 2b §6).

---

## 8. Discrepancies, corrections, and what remains open

### 8.1 Discrepancies noticed across the wave 4–9 logs and `findings.md`

Continuing section 7 of `writeup/erdos99-appendix.md`, the following discrepancies were found while reading the wave 4–9 sources (none invalidates a refereed theorem):

1. **Grade of E-73's five inputs.** `logs/E-73.md` (header and §2) labels its five inputs `(I1)`–`(I5)` from E-49 and E-50 as unrefereed (grade 0), and `findings.md` (rank 77) repeats that they are unrefereed. In fact all five statements (E-50 Lemmas 1–3 and Theorem R; E-49 Lemmas 4–5) were refereed to grade 2 on 30 Nov 2026 by E-62 and E-63. E-73 itself stays grade 0 because no referee read E-73. Also, E-73 §0 prints "Open gaps: 2, unchanged", whereas `findings.md` records 1 open gap since E-39/E-45.
2. **Baseline $\alpha$ in E-70 §4.1.** The table in `logs/E-70.md` §4.1 cites $\alpha = 0.4932$ from E-49 ("if accepted"), omitting the sharper $\alpha = 0.49195$ of E-50 (both already grade 2 since E-62/E-63).
3. **Two slips in `findings.md` §7.** Under "After wave 8", `findings.md` writes $(\bar{k}/\ell - 1 + \varepsilon)K$ for Theorem P for any $r$; E-81 Theorem P has $(\bar{k}/\ell - r + \varepsilon)K$ (the $-1$ is the case $r = 1$). The first bullet of `findings.md` §7 still quotes the wave-3 bay threshold "at least 13 steps", superseded in wave 4 by $\min(26, D/\sqrt{2})$ (E-71 Theorem 4 / E-72). Also `findings.md` occasionally uses the word "proved" in its prose summaries for grade 2 theorems (E-77, E-83, E-84); this write-up keeps "proved" for grade 3 only.
4. **Value $0.0984$ in E-74 / E-77 / E-79.** E-74 originally described $0.0984$ as a ceiling of single-row chains; E-77 and E-79 showed it is only the adiabatic formula without end losses, while E-77's $0.062$–$0.063$ is a grade 1 lower estimate, not an upper bound. Corrected in E-74 v3 and E-77 v2.
5. **Tilt-0 erratum in E-76 §4.6.** E-76 originally claimed one free row cannot lower wall cost below $0.443$ at any tilt; E-78 §6 and E-80 §6 showed wall cost $\le 0.219$ at tilt $0$. Corrected in E-76 to the 60 computed tilts $0.25^\circ$–$29.75^\circ$.
6. **Two numerical-prose errors and minor notes in E-83 v1 (unapplied, flagged by E-85 part 2b).** (a) E-83 §6.4 line 495 claims $K_1$ agrees to four digits for $\delta_{\max} = 0$ and $3.8 \cdot 10^{-8}$; this is true for the 9 exact cells of the table, but false in 385 of the 2,264 cells (e.g., cell 3845: $5.915 \cdot 10^{23}$ vs $7.228 \cdot 10^{23}$). (b) E-83 §7 lines 512 and 550 write "all eight cells" and "$1.4\cdot 10^{15}$ to $3.5\cdot 10^{15}$" at $\delta_{\max} = 10^{-4}$, whereas §6.4 lists 6 cells, the table has 9, and cell 1361 gives $3.570 \cdot 10^{15}$. (c) "2,264 of 4,160" uses closed-interval overlap $\mathcal{C}(m)$; positive-length overlap gives 2,265 (cell 1919). (d) E-83 §10.1 item 9 is out of date: `logs/E-81.md` v3 applied all E-82 corrections.
7. **Wording of E-84 v3 on Lemma S (optional corrections 8–9 of E-85 part 2b).** E-84 line 339 still states "no ring $W \cup X$ with $X$ in $\mathcal{C}_2(K,\Lambda)$ is a minimizer, if Lemma S holds for such rings", whereas Lemma S does not apply when kept free points touch kept vertices; the conclusion holds under no kept touching (Lemma S) or `(K)`/`(K')`/`(K'')` (Lemma S⁺). Line 349's "full ring" clause is unnecessary because Lemma S of E-83 allows unit distances inside $X$.
8. **Meaning of "full ring".** `writeup/erdos99.md`, E-32, and E-70 define a full ring with strict interior distances $> 1$ (required for Theorem E of E-70 at $K = 6$). E-81, E-83, and E-84 define interiors in $\mathcal{C}_r(K, \Lambda)$ with distances $\ge 1$, allowing lattice unit distances.

### 8.2 What remains open after wave 9

- **Erdős Problem 99 (`Erdos99.erdos_99`) and `(FP19)`.** Equivalent by a Lean-checked theorem (grade 3); both stay open.
- **Odd rings with arbitrary interiors.** Refereed $\alpha - \beta = 0.410$ ($\alpha = 0.49195$, $\beta = 0.082$). Closing odd rings needs $\alpha < 0.082$ ($E \ge 0.362\,K - C$), and waves 5–7 gave no method for arbitrary interiors with ceiling below $0.15$.
- **Lattice-core rings: open cases.** Kept free points touching both halves of the kept wall and joined by unit-distance chains through the lattice (for local exchanges in E-83 and E-84); non-scaled (individually displaced) interiors for contact-minimal sets (E-83); $r \ge 3$ free rows; explicit $K_0$ and interval-arithmetic certification of `certB` (E-81).
- **Non-ring families of `(FP19)`:** the four surviving cases of E-71 §5 (bays of $\ge \min(26, D/\sqrt{2})$ steps without a 68-gon face; near-rings with $\le 90$ outside free points; voids with flat sides; voids with $x > 0.1194\,D - 9.18$).
- **Formalization:** no statement of waves 4 to 9 is in Lean.

---

## 9. Sources of waves 4 to 9

Byte sizes and first 12 hexadecimal digits of the sha256 of every wave 4–9 file as read from the shared folder on 3 Dec 2026 (20:45 UTC). Of these, the 18 log files `logs/E-70.md` to `logs/E-85-part2b.md` are added to `writeup/cited-logs.txt`.

| File | Bytes | sha256 (first 12 digits) |
|---|---|---|
| `findings.md` (version 27) | 151,147 | `856539c1d820` |
| `wave4-plan.md` | 3,237 | `95e90051560e` |
| `wave5-plan.md` | 3,387 | `92f3b1582e5d` |
| `wave6-plan.md` | 8,486 | `9f26bd4af49e` |
| `wave7-plan.md` | 6,209 | `f2a66eecd349` |
| `wave8-plan.md` | 8,708 | `fc2f60012604` |
| `wave9-plan.md` | 10,907 | `66deeb1dcaf1` |
| `logs/E-70.md` | 21,200 | `4017fc43072c` |
| `logs/E-71.md` | 30,647 | `c3f4ac973975` |
| `logs/E-72.md` | 18,408 | `6fffe8043e6e` |
| `logs/E-73.md` | 37,985 | `67df68b2cb63` |
| `logs/E-74.md` | 37,314 | `2714f4813679` |
| `logs/E-75.md` | 32,202 | `002be9c453a0` |
| `logs/E-76.md` | 36,799 | `a147ad027801` |
| `logs/E-77.md` | 49,221 | `3ac414d3acb1` |
| `logs/E-78.md` | 56,494 | `2d60e3079a82` |
| `logs/E-79.md` | 46,370 | `cc919535613b` |
| `logs/E-80.md` | 60,891 | `fe9579b1dc52` |
| `logs/E-81.md` | 69,869 | `01c575ea75d1` |
| `logs/E-82.md` | 41,749 | `84bfab42a211` |
| `logs/E-83.md` | 106,722 | `95954ed6cae4` |
| `logs/E-83-gains.md` | 23,581 | `b7c4bf6ebb6a` |
| `logs/E-84.md` | 60,363 | `92d3b695c177` |
| `logs/E-85.md` | 58,205 | `2e1bf4afb103` |
| `logs/E-85-part2b.md` | 25,021 | `3183a26979e5` |
| `experiments/E-70.json` to `E-85.json` | 1,951–6,549 | `16f8da2cddbe`, `fb71ea943162`, `adf8722a3e7f`, `13b64bd7546e`, `f42d2c7b3398`, `ec410bd54f3d`, `b84caad09ce3`, `6e1ed4c7f3b0`, `8dea958b65ce`, `d4d548a563dc`, `156f5d022c29`, `106f37c77a22`, `7decb9530b27`, `c53bcc2808c1`, `a9b8865b0364`, `78ae7a065da4` |
| `logs/E-70-files.zip` | 42,776 | `45ee280e5768` |
| `logs/E-71-files.zip` | 11,224 | `8259a4620ef7` |
| `logs/E-72-files.zip` | 28,837 | `07bbd5d624e7` |
| `logs/E-73-files.zip` | 162,901 | `8054b569bc04` |
| `logs/E-74-files.zip` | 325,302 | `51da6d1b2741` |
| `logs/E-75-files.zip` | 52,223 | `c48b012ba34e` |
| `logs/E-76-files.zip` | 49,580 | `0f0f1689a142` |
| `logs/E-77-files.zip` | 867,579 | `a2ebfcccdcef` |
| `logs/E-78-files.zip` | 47,565 | `a9872929203f` |
| `logs/E-79-files.zip` | 61,931 | `7af32d7904f6` |
| `logs/E-80-files.zip` | 895,221 | `68d461967d45` |
| `logs/E-81-files.zip` | 5,085,014 | `7670ccf1dd33` |
| `logs/E-82-files.zip` | 172,853 | `f3f064e087d2` |
| `logs/E-83-files.zip` | 591,673 | `73c17794793d` |
| `logs/E-83-gains-files.zip` | 131,917 | `db0de05ad143` |
| `logs/E-84-files.zip` | 1,777,886 | `e4b1b51e9c1d` |
| `logs/E-85-files.zip` | 632,853 | `64a465b562b7` |
| `logs/E-85-part2b-files.zip` | 723,312 | `e3e175dd7ddc` |
