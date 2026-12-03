# E-83, early note: the certified gain of the free boundary of E-77 by tilt

Written 2026-12-03, 09:00 UTC, for E-84 (choice of a tilt box) and for Theorem L_r of `wave9-plan.md`. The full log is `logs/E-83.md` (later today). Scripts and per-cell data: `logs/E-83-gains-files.zip`.

Status of the statements, in the words of `GUIDE.md`:

- the numbers `γ_m` are exact arithmetic on the certificate of E-77, whose conditions (T), (W1), (W2) and Lemma 8 are refereed (E-79); the script is `gains.py`, and it reproduces `S₁ = 291.05467957781` and `β_T = 0.0700168740013`;
- the columns for the wall with one free row come from the tables `certA`, `certB` of E-81, which are at the referee (E-82): computed, grade 1;
- the statement of section 3 on arcs is a **sketch** in this note; its written proof goes into `logs/E-83.md`.

## 1. Definition

Notation of E-77, section 3: `h = √3/2`; `Δ = π/28800` (0.00625°); the cell `m` is the tilt interval `[mΔ, (m+1)Δ]`, `640 ≤ m ≤ 4799` (4° to 30°); a window is a triple `(T, lo, hi)` with a template `T` of gain `g(T) = |A_T| − |Z_T| ≥ 1`; `𝒲_m` is the list of windows of the cell `m`. The tilt is the angle between the boundary and the nearest row direction of the lattice, reduced to `[0°, 30°]` by the 12 symmetries of the lattice.

**Definition.** `γ_m = (1/h) · Σ over the entries (T, lo, hi) of 𝒲_m of g(T)·(hi − lo)`.

What the certificate gives (E-77, section 3.2 and Lemma 8). Let a unit lattice fill a half-plane whose boundary line has a tilt `φ` in the cell `m`, and call the distance of a lattice point from the boundary line its depth. For every lattice point `p` whose depth lies in `(lo, hi]` for an entry `(T, lo, hi)` of `𝒲_m`, remove the lattice points `p + Z_T` and add the points `p + A_T`. All of these operations can be done at once: all distances stay at least 1, the added points stay in the half-plane, and each operation adds `g(T)` points net. So

**gain of a stretch of the boundary = Σ over the entries of `𝒲_m` of `g(T)` · #{lattice points `p` of the stretch with depth in `(lo, hi]`}.**

- **Mean over the depth offset.** The lattice points with depth in `(lo, hi]` number `(hi − lo)/h` per unit length of the boundary, in the mean over the translations of the lattice. So the mean gain per unit length is exactly `γ_m`.
- **Least over the depth offset.** At a tilt that is not periodic, the gain per unit length of a long straight stretch tends to `γ_m` for every translation (Weyl), so the least equals the mean. At a periodic tilt (the boundary runs along a lattice vector `(a, b)` of length `P = √(a² + ab + b²)`, tilt `arctan(√3·b/(2a + b))`) the lattice points lie on lines parallel to the boundary, `h/P` apart, with one point per length `P` on each line. The gain per unit length is then `(1/P)·Σ g(T)·#{k : t + k·h/P in (lo, hi]}`, a function of the offset `t` with period `h/P` and mean `γ_m`. Its least and largest values are in table 3. **The least is 0 at 64 of the 65 periodic tilts with `P² ≤ 400`**: for some offsets no level falls into any window.
- On a disc of radius `R` the windows lose a margin `ω = arcsin(ρ/(R − r))` at the two ends of a cell and a margin `η = ρ²/(2(R − 3r − 1))` at the lower end `lo` of each window (`r ≤ 24.98`, `ρ = 2r + 1 ≤ 50.96`). Both losses are bounded independently of `R` (they are the constant `C′` of E-77).

The lower constant of E-77 is the mean of `γ` over the tilts: `β_T = (1/4800)·Σ γ_m = 0.0700168` (with `γ = 0` below 4°), and `β = β_T + β_chain ≥ 0.082`.

## 2. Normalisation: how `γ` compares with the value of a wall with `r` free rows

Both numbers are counts per side against the same baseline, the number of points of the given lattice in the same region.

- **Wall with `r` free rows** (E-81 for `r = 1`, E-80 for `r = 2`). Under `n` consecutive sides the ring has the `n` wall vertices and the free points `F` of depth below `D = (r + 1)·h`. The lattice has `(r + 1)·n + o(n)` points in that band (the band has area `D` per side and the lattice has `1/h` points per unit area). The value is `v_r = |F|/n − r`: the points of the ring in the band, minus the lattice count of the band, per side. This is the "value" of E-80 ("density minus 2") and the number `k/ℓ − 1` of E-81 (table entry `k`, window of `ℓ = 40` sides).
- **Free boundary.** The construction of E-77 keeps the lattice points of the open disc of radius `d_K − R_K` and adds `g(T)` points net for every placement. Per unit length of its boundary circle the gain is `γ_m`. The circle of radius `d_K − R_K` has length `K·(1 − O(K⁻²))`, and a point of this open disc is at distance below `d_K` from every vertex of `P_K` and from every other point of the disc. So **`γ_m` per unit length is `γ_m` per side**, up to a factor `1 − O(K⁻²)`.

So a cell is winning for `r` when `γ > v_r`, with `γ` and `v_r` as above. Against the global constants: `v_r` is the coefficient `a` in `K + |X| ≤ c·d_K² + a·K`, and `γ` is the local form of `β` in `M(d) ≥ c·d² + β·π·d − C′` (and `π·d_K = K·(1 + O(K⁻²))`).

## 3. What an arc of `P_K` gives (sketch; the proof is in `logs/E-83.md`)

An arc of `P_K` is not at one tilt and not at one offset: along the arc the boundary turns, and the depth offset of the lattice sweeps through all values. Statement that E-83 will prove:

*Let `I` be a tilt interval of positive length inside one cell `m`. For a unit lattice `Λ` and an arc of the circle of radius `ρ` whose directions fill `I`, the number of placements with anchors under the arc is `(ρ·|I|/h)·Σ g(T)·(hi − lo) − O(1) − o(ρ)`, uniformly in the position of the lattice. So the gain per side on the arc tends to `γ_m` as `K → ∞`.*

The `o(ρ)` is a lattice-point estimate for a thin sector of an annulus (van der Corput), the `O(1)` is the loss by the margins `ω`, `η`.

**Consequences for the choice of a box (E-84).**

1. For a box of tilts inside the cell `m`, use **`g = γ_m`**, the mean over the depth offset. If the box meets two cells, use the smaller `γ` (or the mean weighted by length). The least over the offset at the exact periodic tilt (0 almost everywhere in table 3) is not the relevant number for an arc; it is listed because the plan asks for it.
2. The price is the size of `K`. Near a periodic tilt of period `P` the offset moves through one level `h/P` only after the boundary has turned by about `√(2h/(P·R))`. For a box of half-width `ε` around the periodic tilt the sweep covers many levels only when `R·ε²·P/(2h)` is large. For `ε = 0.00115°` and `P = 19` this is `R` above `2.3·10⁸`, `K` above `1.4·10⁹`, before any constant of the lattice-point estimate.
3. **Low-period tilts are the weak places of the certificate**, not the strong ones: `γ` of the cell is 0.0026 at (2,1), 0.0117 at (3,2), 0.0135 at (3,1), 0.030 at (4,1) and (4,3), 0.033 at (5,2). A box around such a tilt lies inside one cell (the cells are 0.00625° wide), so it inherits that small number.
4. The largest certified gains are at 5° to 8° (`γ` 0.10 to 0.12) and at 27.5° to 29.5° (0.10 to 0.12). Periodic tilts with large `γ` of their cell: (10,9) 28.2595° 0.1213; (9,8) 28.0549° 0.1151; (17,2) 5.4964° 0.1105; (15,2) 6.1784° 0.1104; (8,7) 27.7958° 0.1095; (11,10) 28.4252° 0.1095; (16,3) 8.4445° 0.1079; (9,1) 5.2087° 0.1048; (8,1) 5.8175° 0.1042; (13,2) 7.0527° 0.1037; (7,6) 27.4571° 0.1006.
5. The box of E-80 (13.1736°, the vector (16,5), cell 2107) has `γ = 0.0717`. The certified two-row values of E-80 on that box are +0.136 and +0.114, so that box is not winning.
6. The certificate of E-77 was built for the mean over all tilts, not for one tilt. At a chosen tilt more templates may raise `γ`; the numbers here are lower bounds for what the free boundary can do, not its value.

## 4. Table 1: bins of 2°

`γ` mean, least and largest over the cells of the bin. `v₁` is the value of the wall with one free row from E-81: "mean" is the mean over the translation boxes of `k/40 − 1`, averaged over the tilt cells of the bin; "largest over translations" is `(largest entry of the tilt cell)/40 − 1`, averaged over the tilt cells of the bin. All tilts 4° to 30°: `γ` mean 0.08079, least 0, largest 0.12128; 11 cells with `γ = 0` (above 29.93°), 21 below 0.03, 66 below 0.05.
| Tilt (degrees) | `γ` mean | `γ` least cell | `γ` largest cell | `v₁` mean (`certB`) | `v₁` mean (`certA`) | `v₁` largest over translations (`certB`, mean of the cells) | `γ − v₁` (means, `certB`) |
|---|---|---|---|---|---|---|---|
| 4 to 6 | 0.1004 | 0.0826 | 0.1194 | +0.0334 | +0.0472 | +0.1085 | +0.0670 |
| 6 to 8 | 0.1042 | 0.0794 | 0.1165 | +0.0217 | +0.0368 | +0.0982 | +0.0824 |
| 8 to 10 | 0.0906 | 0.0493 | 0.1081 | +0.0040 | +0.0190 | +0.0879 | +0.0866 |
| 10 to 12 | 0.0828 | 0.0303 | 0.0927 | -0.0062 | +0.0062 | +0.0809 | +0.0891 |
| 12 to 14 | 0.0774 | 0.0135 | 0.0981 | -0.0095 | +0.0026 | +0.0770 | +0.0869 |
| 14 to 16 | 0.0777 | 0.0591 | 0.0937 | -0.0183 | -0.0064 | +0.0674 | +0.0959 |
| 16 to 18 | 0.0639 | 0.0190 | 0.0799 | -0.0082 | +0.0034 | +0.0739 | +0.0721 |
| 18 to 20 | 0.0666 | 0.0026 | 0.0841 | -0.0117 | -0.0009 | +0.0899 | +0.0783 |
| 20 to 22 | 0.0685 | 0.0563 | 0.0766 | -0.0229 | -0.0116 | +0.0660 | +0.0914 |
| 22 to 24 | 0.0688 | 0.0117 | 0.0871 | -0.0231 | -0.0116 | +0.0678 | +0.0919 |
| 24 to 26 | 0.0613 | 0.0302 | 0.0768 | -0.0161 | -0.0050 | +0.0829 | +0.0774 |
| 26 to 28 | 0.0862 | 0.0166 | 0.1139 | -0.0047 | +0.0062 | +0.0779 | +0.0909 |
| 28 to 30 | 0.1019 | 0.0000 | 0.1213 | +0.0084 | +0.0192 | +0.1086 | +0.0935 |

With the mean over translations every bin wins for `r = 1`, by 0.06 to 0.11 per side. With the largest over translations the bins where `γ` mean exceeds the last-but-one column are candidates; the list by cell, with the proof, is in `logs/E-83.md`.

## 5. Table 2: bins of 0.5°
| Tilt (degrees) | `γ` mean | `γ` least cell | `γ` largest cell | `v₁` mean (`certB`) | `v₁` mean (`certA`) | `v₁` largest over translations (`certB`, mean of the cells) | `γ − v₁` (means, `certB`) |
|---|---|---|---|---|---|---|---|
| 4 to 4.5 | 0.0887 | 0.0826 | 0.0928 | +0.0287 | +0.0408 | +0.1098 | +0.0601 |
| 4.5 to 5 | 0.0956 | 0.0906 | 0.1005 | +0.0351 | +0.0476 | +0.1072 | +0.0605 |
| 5 to 5.5 | 0.1056 | 0.1006 | 0.1105 | +0.0368 | +0.0517 | +0.1086 | +0.0688 |
| 5.5 to 6 | 0.1117 | 0.1042 | 0.1194 | +0.0330 | +0.0487 | +0.1086 | +0.0787 |
| 6 to 6.5 | 0.1098 | 0.1031 | 0.1165 | +0.0320 | +0.0471 | +0.1000 | +0.0777 |
| 6.5 to 7 | 0.1024 | 0.0885 | 0.1110 | +0.0221 | +0.0381 | +0.1093 | +0.0803 |
| 7 to 7.5 | 0.1049 | 0.0857 | 0.1164 | +0.0212 | +0.0356 | +0.0893 | +0.0837 |
| 7.5 to 8 | 0.0996 | 0.0794 | 0.1090 | +0.0117 | +0.0264 | +0.0943 | +0.0880 |
| 8 to 8.5 | 0.0974 | 0.0824 | 0.1079 | +0.0092 | +0.0260 | +0.0939 | +0.0882 |
| 8.5 to 9 | 0.0912 | 0.0493 | 0.1081 | +0.0075 | +0.0206 | +0.0929 | +0.0837 |
| 9 to 9.5 | 0.0871 | 0.0737 | 0.0985 | +0.0006 | +0.0145 | +0.0800 | +0.0866 |
| 9.5 to 10 | 0.0867 | 0.0758 | 0.0940 | -0.0012 | +0.0148 | +0.0850 | +0.0879 |
| 10 to 10.5 | 0.0876 | 0.0727 | 0.0915 | -0.0006 | +0.0127 | +0.0736 | +0.0883 |
| 10.5 to 11 | 0.0787 | 0.0303 | 0.0899 | -0.0050 | +0.0067 | +0.0996 | +0.0837 |
| 11 to 11.5 | 0.0833 | 0.0735 | 0.0927 | -0.0095 | +0.0027 | +0.0762 | +0.0928 |
| 11.5 to 12 | 0.0817 | 0.0748 | 0.0926 | -0.0098 | +0.0028 | +0.0743 | +0.0915 |
| 12 to 12.5 | 0.0879 | 0.0665 | 0.0981 | -0.0074 | +0.0057 | +0.0729 | +0.0953 |
| 12.5 to 13 | 0.0761 | 0.0670 | 0.0827 | -0.0047 | +0.0079 | +0.0721 | +0.0808 |
| 13 to 13.5 | 0.0726 | 0.0662 | 0.0835 | -0.0096 | +0.0018 | +0.0623 | +0.0821 |
| 13.5 to 14 | 0.0731 | 0.0135 | 0.0851 | -0.0163 | -0.0051 | +0.1008 | +0.0894 |
| 14 to 14.5 | 0.0777 | 0.0650 | 0.0914 | -0.0191 | -0.0078 | +0.0786 | +0.0968 |
| 14.5 to 15 | 0.0682 | 0.0591 | 0.0765 | -0.0204 | -0.0084 | +0.0661 | +0.0886 |
| 15 to 15.5 | 0.0813 | 0.0719 | 0.0894 | -0.0174 | -0.0052 | +0.0635 | +0.0987 |
| 15.5 to 16 | 0.0834 | 0.0706 | 0.0937 | -0.0163 | -0.0043 | +0.0614 | +0.0997 |
| 16 to 16.5 | 0.0699 | 0.0330 | 0.0799 | -0.0133 | -0.0012 | +0.0814 | +0.0832 |
| 16.5 to 17 | 0.0622 | 0.0386 | 0.0737 | -0.0087 | +0.0030 | +0.0787 | +0.0709 |
| 17 to 17.5 | 0.0629 | 0.0190 | 0.0759 | -0.0058 | +0.0057 | +0.0670 | +0.0687 |
| 17.5 to 18 | 0.0606 | 0.0489 | 0.0679 | -0.0051 | +0.0063 | +0.0686 | +0.0657 |
| 18 to 18.5 | 0.0708 | 0.0617 | 0.0789 | -0.0073 | +0.0036 | +0.0729 | +0.0781 |
| 18.5 to 19 | 0.0703 | 0.0545 | 0.0841 | -0.0105 | +0.0003 | +0.0904 | +0.0807 |
| 19 to 19.5 | 0.0560 | 0.0026 | 0.0706 | -0.0116 | -0.0009 | +0.1362 | +0.0676 |
| 19.5 to 20 | 0.0694 | 0.0554 | 0.0827 | -0.0174 | -0.0066 | +0.0602 | +0.0869 |
| 20 to 20.5 | 0.0644 | 0.0563 | 0.0723 | -0.0216 | -0.0106 | +0.0593 | +0.0860 |
| 20.5 to 21 | 0.0741 | 0.0689 | 0.0766 | -0.0236 | -0.0123 | +0.0493 | +0.0977 |
| 21 to 21.5 | 0.0669 | 0.0599 | 0.0714 | -0.0230 | -0.0116 | +0.0596 | +0.0899 |
| 21.5 to 22 | 0.0686 | 0.0612 | 0.0710 | -0.0233 | -0.0118 | +0.0958 | +0.0919 |
| 22 to 22.5 | 0.0717 | 0.0666 | 0.0817 | -0.0243 | -0.0126 | +0.0634 | +0.0960 |
| 22.5 to 23 | 0.0768 | 0.0623 | 0.0871 | -0.0246 | -0.0128 | +0.0551 | +0.1013 |
| 23 to 23.5 | 0.0613 | 0.0117 | 0.0757 | -0.0227 | -0.0112 | +0.0902 | +0.0840 |
| 23.5 to 24 | 0.0653 | 0.0559 | 0.0745 | -0.0210 | -0.0097 | +0.0627 | +0.0863 |
| 24 to 24.5 | 0.0662 | 0.0462 | 0.0768 | -0.0188 | -0.0078 | +0.0628 | +0.0850 |
| 24.5 to 25 | 0.0594 | 0.0374 | 0.0669 | -0.0167 | -0.0057 | +0.0657 | +0.0761 |
| 25 to 25.5 | 0.0558 | 0.0302 | 0.0645 | -0.0155 | -0.0046 | +0.1122 | +0.0714 |
| 25.5 to 26 | 0.0638 | 0.0544 | 0.0752 | -0.0133 | -0.0020 | +0.0908 | +0.0771 |
| 26 to 26.5 | 0.0714 | 0.0166 | 0.0818 | -0.0105 | +0.0006 | +0.0732 | +0.0819 |
| 26.5 to 27 | 0.0737 | 0.0664 | 0.0858 | -0.0075 | +0.0035 | +0.0743 | +0.0811 |
| 27 to 27.5 | 0.0920 | 0.0835 | 0.1012 | -0.0025 | +0.0083 | +0.0696 | +0.0945 |
| 27.5 to 28 | 0.1078 | 0.1010 | 0.1139 | +0.0018 | +0.0125 | +0.0946 | +0.1059 |
| 28 to 28.5 | 0.1152 | 0.1047 | 0.1213 | +0.0052 | +0.0160 | +0.0855 | +0.1100 |
| 28.5 to 29 | 0.1009 | 0.0902 | 0.1145 | +0.0079 | +0.0186 | +0.0880 | +0.0930 |
| 29 to 29.5 | 0.1041 | 0.0908 | 0.1164 | +0.0098 | +0.0205 | +0.0908 | +0.0943 |
| 29.5 to 30 | 0.0874 | 0.0000 | 0.1080 | +0.0109 | +0.0215 | +0.1701 | +0.0765 |

## 6. Table 3: periodic tilts with `P² ≤ 400`

The wall runs along the lattice vector `a·(1,0) + b·(1/2, h)`. "Least" and "largest" are the least and largest gain per unit length over the depth offset at the exact periodic tilt; their mean over the offset is `γ` of the cell. "Windows" is the number of entries of the cell.
| Wall vector `(a, b)` | `P²` | Tilt (degrees) | Cell `m` | Level spacing `h/P` | `γ` of the cell | Least over the offset | Largest over the offset | Windows |
|---|---|---|---|---|---|---|---|---|
| (1, 1) | 3 | 30.0000 | 4799 | 0.5000 | 0.0000 | 0.0000 | 0.0000 | 0 |
| (2, 1) | 7 | 19.1066 | 3057 | 0.3273 | 0.0026 | 0.0000 | 0.3780 | 1 |
| (3, 1) | 13 | 13.8979 | 2223 | 0.2402 | 0.0135 | 0.0000 | 0.2774 | 1 |
| (3, 2) | 19 | 23.4132 | 3746 | 0.1987 | 0.0117 | 0.0000 | 0.2294 | 1 |
| (4, 1) | 21 | 10.8934 | 1742 | 0.1890 | 0.0305 | 0.0000 | 0.2182 | 2 |
| (5, 1) | 31 | 8.9483 | 1431 | 0.1555 | 0.0493 | 0.0000 | 0.1796 | 1 |
| (4, 3) | 37 | 25.2850 | 4045 | 0.1424 | 0.0302 | 0.0000 | 0.1644 | 2 |
| (5, 2) | 39 | 16.1021 | 2576 | 0.1387 | 0.0330 | 0.0000 | 0.1601 | 2 |
| (6, 1) | 43 | 7.5891 | 1214 | 0.1321 | 0.0794 | 0.0000 | 0.1525 | 2 |
| (5, 3) | 49 | 21.7868 | 3485 | 0.1237 | 0.0612 | 0.0000 | 0.1429 | 1 |
| (7, 1) | 57 | 6.5868 | 1053 | 0.1147 | 0.0919 | 0.0000 | 0.1325 | 3 |
| (5, 4) | 61 | 26.3295 | 4212 | 0.1109 | 0.0583 | 0.0000 | 0.1280 | 1 |
| (7, 2) | 67 | 12.2163 | 1954 | 0.1058 | 0.0665 | 0.0000 | 0.1222 | 2 |
| (8, 1) | 73 | 5.8175 | 930 | 0.1014 | 0.1042 | 0.0000 | 0.1170 | 2 |
| (7, 3) | 79 | 16.9961 | 2719 | 0.0974 | 0.0386 | 0.0000 | 0.1125 | 1 |
| (6, 5) | 91 | 26.9955 | 4319 | 0.0908 | 0.0811 | 0.0000 | 0.1048 | 2 |
| (9, 1) | 91 | 5.2087 | 833 | 0.0908 | 0.1048 | 0.0000 | 0.1048 | 1 |
| (7, 4) | 93 | 21.0517 | 3368 | 0.0898 | 0.0599 | 0.0000 | 0.1037 | 2 |
| (8, 3) | 97 | 15.2953 | 2447 | 0.0879 | 0.0733 | 0.0000 | 0.1015 | 2 |
| (9, 2) | 103 | 9.8264 | 1572 | 0.0853 | 0.0871 | 0.0000 | 0.0985 | 2 |
| (7, 5) | 109 | 24.5036 | 3920 | 0.0830 | 0.0374 | 0.0000 | 0.0958 | 2 |
| (10, 1) | 111 | 4.7150 | 754 | 0.0822 | 0.0949 | 0.0000 | 0.0949 | 1 |
| (7, 6) | 127 | 27.4571 | 4393 | 0.0768 | 0.1006 | 0.0000 | 0.1775 | 2 |
| (8, 5) | 129 | 22.4109 | 3585 | 0.0762 | 0.0773 | 0.0000 | 0.0880 | 1 |
| (9, 4) | 133 | 17.4802 | 2796 | 0.0751 | 0.0450 | 0.0000 | 0.0867 | 2 |
| (11, 1) | 133 | 4.3066 | 689 | 0.0751 | 0.0867 | 0.0000 | 0.0867 | 1 |
| (10, 3) | 139 | 12.7305 | 2036 | 0.0735 | 0.0746 | 0.0000 | 0.0848 | 2 |
| (11, 2) | 147 | 8.2132 | 1314 | 0.0714 | 0.0824 | 0.0000 | 0.0825 | 2 |
| (9, 5) | 151 | 20.6330 | 3301 | 0.0705 | 0.0763 | 0.0000 | 0.0814 | 3 |
| (11, 3) | 163 | 11.7415 | 1878 | 0.0678 | 0.0780 | 0.0000 | 0.0783 | 1 |
| (8, 7) | 169 | 27.7958 | 4447 | 0.0666 | 0.1095 | 0.0000 | 0.1538 | 2 |
| (11, 4) | 181 | 14.9209 | 2387 | 0.0644 | 0.0683 | 0.0000 | 0.0743 | 2 |
| (9, 7) | 193 | 25.8722 | 4139 | 0.0623 | 0.0687 | 0.0000 | 0.0720 | 1 |
| (13, 2) | 199 | 7.0527 | 1128 | 0.0614 | 0.1037 | 0.0000 | 0.1418 | 3 |
| (11, 5) | 201 | 17.7837 | 2845 | 0.0611 | 0.0545 | 0.0000 | 0.0705 | 1 |
| (9, 8) | 217 | 28.0549 | 4488 | 0.0588 | 0.1151 | 0.0000 | 0.1358 | 4 |
| (13, 3) | 217 | 10.1583 | 1625 | 0.0588 | 0.0881 | 0.0000 | 0.1358 | 2 |
| (10, 7) | 219 | 24.1825 | 3869 | 0.0585 | 0.0683 | 0.0000 | 0.1351 | 3 |
| (11, 6) | 223 | 20.3626 | 3258 | 0.0580 | 0.0684 | 0.0000 | 0.1339 | 2 |
| (12, 5) | 229 | 16.6272 | 2660 | 0.0572 | 0.0582 | 0.0000 | 0.0661 | 1 |
| (13, 4) | 237 | 13.0039 | 2080 | 0.0563 | 0.0662 | 0.0000 | 0.1299 | 4 |
| (11, 7) | 247 | 22.6889 | 3630 | 0.0551 | 0.0843 | 0.0000 | 0.1273 | 2 |
| (14, 3) | 247 | 9.5153 | 1522 | 0.0551 | 0.0827 | 0.0000 | 0.1273 | 3 |
| (13, 5) | 259 | 15.6084 | 2497 | 0.0538 | 0.0906 | 0.0000 | 0.1243 | 4 |
| (15, 2) | 259 | 6.1784 | 988 | 0.0538 | 0.1104 | 0.0000 | 0.1243 | 3 |
| (10, 9) | 271 | 28.2595 | 4521 | 0.0526 | 0.1213 | 0.0000 | 0.1215 | 1 |
| (11, 8) | 273 | 24.7913 | 3966 | 0.0524 | 0.0573 | 0.0000 | 0.0605 | 1 |
| (12, 7) | 277 | 21.3609 | 3417 | 0.0520 | 0.0706 | 0.0000 | 0.1202 | 2 |
| (13, 6) | 283 | 17.9917 | 2878 | 0.0515 | 0.0658 | 0.0000 | 0.1189 | 2 |
| (14, 5) | 291 | 14.7047 | 2352 | 0.0508 | 0.0695 | 0.0000 | 0.1172 | 2 |
| (11, 9) | 301 | 26.6957 | 4271 | 0.0499 | 0.0704 | 0.0000 | 0.1153 | 2 |
| (15, 4) | 301 | 11.5175 | 1842 | 0.0499 | 0.0828 | 0.0000 | 0.1153 | 2 |
| (13, 7) | 309 | 20.1736 | 3227 | 0.0493 | 0.0583 | 0.0000 | 0.1138 | 2 |
| (16, 3) | 313 | 8.4445 | 1351 | 0.0490 | 0.1079 | 0.0000 | 0.1130 | 3 |
| (17, 2) | 327 | 5.4964 | 879 | 0.0479 | 0.1105 | 0.0553 | 0.1106 | 1 |
| (11, 10) | 331 | 28.4252 | 4548 | 0.0476 | 0.1095 | 0.0000 | 0.1099 | 1 |
| (13, 8) | 337 | 22.1729 | 3547 | 0.0472 | 0.0696 | 0.0000 | 0.1089 | 3 |
| (17, 3) | 349 | 7.9941 | 1279 | 0.0464 | 0.0929 | 0.0000 | 0.1071 | 2 |
| (16, 5) | 361 | 13.1736 | 2107 | 0.0456 | 0.0717 | 0.0000 | 0.1053 | 2 |
| (13, 9) | 367 | 24.0074 | 3841 | 0.0452 | 0.0715 | 0.0000 | 0.1044 | 2 |
| (17, 4) | 373 | 10.3327 | 1653 | 0.0448 | 0.0907 | 0.0000 | 0.1036 | 2 |
| (15, 7) | 379 | 18.1432 | 2902 | 0.0445 | 0.0760 | 0.0000 | 0.1027 | 4 |
| (12, 11) | 397 | 28.5621 | 4569 | 0.0435 | 0.1003 | 0.0000 | 0.1004 | 1 |
| (13, 10) | 399 | 25.6934 | 4110 | 0.0434 | 0.0566 | 0.0000 | 0.1001 | 2 |
| (17, 5) | 399 | 12.5198 | 2003 | 0.0434 | 0.0800 | 0.0000 | 0.1001 | 2 |

For the 26 periodic tilts with `P² ≤ 133`, the means of `γ` over the cells within 0.05° and within 0.25° of the tilt, and the mean value of the wall with one free row (`certB`) within 0.25°:
| Wall vector `(a, b)` | `P²` | Tilt (degrees) | Level spacing `h/P` | `γ` of the cell of that tilt | `γ` mean within 0.05° | `γ` mean within 0.25° | Least over depth offsets at the exact tilt | Largest over depth offsets | `v₁` mean (`certB`) within 0.25° |
|---|---|---|---|---|---|---|---|---|---|
| (1, 1) | 3 | 30.0000 | 0.5000 | 0.0000 | 0.0000 | 0.0734 | 0.0000 | 0.0000 | +0.0111 |
| (2, 1) | 7 | 19.1066 | 0.3273 | 0.0026 | 0.0405 | 0.0558 | 0.0000 | 0.3780 | -0.0111 |
| (3, 1) | 13 | 13.8979 | 0.2402 | 0.0135 | 0.0580 | 0.0715 | 0.0000 | 0.2774 | -0.0170 |
| (3, 2) | 19 | 23.4132 | 0.1987 | 0.0117 | 0.0446 | 0.0595 | 0.0000 | 0.2294 | -0.0222 |
| (4, 1) | 21 | 10.8934 | 0.1890 | 0.0305 | 0.0653 | 0.0784 | 0.0000 | 0.2182 | -0.0068 |
| (5, 1) | 31 | 8.9483 | 0.1555 | 0.0493 | 0.0811 | 0.0870 | 0.0000 | 0.1796 | +0.0048 |
| (4, 3) | 37 | 25.2850 | 0.1424 | 0.0302 | 0.0496 | 0.0564 | 0.0000 | 0.1644 | -0.0154 |
| (5, 2) | 39 | 16.1021 | 0.1387 | 0.0330 | 0.0640 | 0.0709 | 0.0000 | 0.1601 | -0.0144 |
| (6, 1) | 43 | 7.5891 | 0.1321 | 0.0794 | 0.0989 | 0.1026 | 0.0000 | 0.1525 | +0.0151 |
| (5, 3) | 49 | 21.7868 | 0.1237 | 0.0612 | 0.0659 | 0.0686 | 0.0000 | 0.1429 | -0.0233 |
| (7, 1) | 57 | 6.5868 | 0.1147 | 0.0919 | 0.1029 | 0.1060 | 0.0000 | 0.1325 | +0.0248 |
| (5, 4) | 61 | 26.3295 | 0.1109 | 0.0583 | 0.0547 | 0.0700 | 0.0000 | 0.1280 | -0.0101 |
| (7, 2) | 67 | 12.2163 | 0.1058 | 0.0665 | 0.0831 | 0.0875 | 0.0000 | 0.1222 | -0.0077 |
| (8, 1) | 73 | 5.8175 | 0.1014 | 0.1042 | 0.1082 | 0.1121 | 0.0000 | 0.1170 | +0.0327 |
| (7, 3) | 79 | 16.9961 | 0.0974 | 0.0386 | 0.0560 | 0.0641 | 0.0000 | 0.1125 | -0.0069 |
| (6, 5) | 91 | 26.9955 | 0.0908 | 0.0811 | 0.0844 | 0.0824 | 0.0000 | 0.1048 | -0.0051 |
| (9, 1) | 91 | 5.2087 | 0.0908 | 0.1048 | 0.1047 | 0.1047 | 0.0000 | 0.1048 | +0.0365 |
| (7, 4) | 93 | 21.0517 | 0.0898 | 0.0599 | 0.0656 | 0.0681 | 0.0000 | 0.1037 | -0.0235 |
| (8, 3) | 97 | 15.2953 | 0.0879 | 0.0733 | 0.0821 | 0.0828 | 0.0000 | 0.1015 | -0.0172 |
| (9, 2) | 103 | 9.8264 | 0.0853 | 0.0871 | 0.0873 | 0.0876 | 0.0000 | 0.0985 | -0.0007 |
| (7, 5) | 109 | 24.5036 | 0.0830 | 0.0374 | 0.0548 | 0.0597 | 0.0000 | 0.0958 | -0.0178 |
| (10, 1) | 111 | 4.7150 | 0.0822 | 0.0949 | 0.0948 | 0.0948 | 0.0000 | 0.0949 | +0.0349 |
| (7, 6) | 127 | 27.4571 | 0.0768 | 0.1006 | 0.1006 | 0.0990 | 0.0000 | 0.1775 | -0.0006 |
| (8, 5) | 129 | 22.4109 | 0.0762 | 0.0773 | 0.0771 | 0.0766 | 0.0000 | 0.0880 | -0.0245 |
| (9, 4) | 133 | 17.4802 | 0.0751 | 0.0450 | 0.0473 | 0.0605 | 0.0000 | 0.0867 | -0.0052 |
| (11, 1) | 133 | 4.3066 | 0.0751 | 0.0867 | 0.0866 | 0.0886 | 0.0000 | 0.0867 | +0.0295 |

## 7. Below 4°

The certificate has no cells below 4°. There the lower constant of E-77 uses the chains of E-74: `β_chain(0.05°, 4°) ≥ 0.0120752` as a share of the mean over 0° to 30°, which is a mean gain of about 0.0917 per unit length over the tilts 0.05° to 4°. It is a different construction (chains along terraces), and the local form of this wave is not written for it.

## 8. Files (`logs/E-83-gains-files.zip`)

- `gains.py`: reads the four certificate files of `logs/E-77-files.zip`; writes `gains_cells.csv` (one line per cell: cell, tilt from, tilt to, number of windows, `W_m` in units of 2⁻⁴⁰, `γ_m` rounded down, flag), `gains_bins.txt`, `gains_periodic.txt`.
- `gains2.py`: adds the columns for the wall with one free row from `certA.npz`, `certB.npz` of `logs/E-81-files.zip`; writes `gains_md_tables.txt`, `wall_cells_certA.csv`, `wall_cells_certB.csv` (per tilt cell of the table: mean value and largest entry).
