import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1
import Mathlib
/-
Step proof for Erdős Problem 99: hypothesis H3 of the reduction Erdos99.erdos_99.R2.H2.R1,
which the first line imports.

The text is machine-squeezed to fit the limit of 512 KiB per file. A script removed the comments,
the indentation and the blanks that Lean does not need, and replaced 575 name parts of the
development by two-letter codes. Apart from that no statement and no proof was changed. The
readable source is the skeleton chain of the Erdős 99 workstream (ten Lean modules). This file
keeps the 599 of its 681 declarations that the proof of H3 uses and ends with the step itself.

Credits. They must stay in the file. The following parts are the work of Naveen Stewart and are
copied from his Lean development Erdos-99-Partial (commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d, Apache License 2.0; files Erdos99Proof/Core01.lean,
Core02.lean and Core03.lean). The names are those of the original:
* the definitions Plane, IsSeparated, diam, HasUnitTriangle, unitEdges, diamPairs, hullVertices
  and contactGraph;
* 395 declarations: the theorem secondOrder_extension with all that it depends on in these files,
  the theorem stress_sign among them, and four lemmas proved by rfl;
* 72 declarations: the theorem exists_release_C with all that it depends on in these files;
* the declarations toC, isHV_toC and contactRel and the middle part of the proof of
  exists_release.
Changes made to the copied text: the declarations were cut out of their files in the order of the
files; the namespaces Erdos99 and EstablishedExternalResults were replaced by E99.SecondOrder and
E99.Release, except for the eight definitions; the visibility keywords of the module system were
removed; the script named above shortened names and layout; copied declarations that the proof
of H3 does not use were left out.
The rest was written by AI agents (Factory Droid) in the Erdős 99 workstream.
-/
section
section Interface
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
namespace Erdos99
abbrev AR:=EuclideanSpace ℝ (Fin 2)
def IsSeparated (X:Finset AR):Prop:=
 ∀x∈X,∀y∈X,x≠y→1≤dist x y
def diam (X:Finset AR):ℝ:=Metric.diam (X:Set AR)
def JU (X:Finset AR):Finset (Sym2 AR):=
 ((X ×ˢ X).filter (fun p=>dist p.1 p.2=1)).image (fun p=>s(p.1,p.2))
def Bu (X:Finset AR):Finset (Sym2 AR):=
 ((X ×ˢ X).filter (fun p=>p.1≠p.2∧dist p.1 p.2=diam X)).image (fun p=>s(p.1,p.2))
def EY (X:Finset AR):Finset AR:=
 X.filter (fun x=>x∈Set.extremePoints ℝ (convexHull ℝ (X:Set AR)))
def BA (X:Finset AR):SimpleGraph X where
 Adj x y:=dist (x:AR) y=1
 symm:=⟨fun x y h=>by simpa [dist_comm] using h⟩
 loopless:=⟨fun x h=>by simp at h⟩
end Erdos99
end
end Interface
end
section
namespace E99.A2
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
noncomputable def JW (A:Finset ℝ²):ℕ:=
 ((A ×ˢ A).filter (fun z=>dist z.1 z.2=1)).card
noncomputable def Bu (A:Finset ℝ²):ℕ:=
 ((A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²))).card
def Ag (n:ℕ) (A:Finset ℝ²):Prop:=
 A.card=n∧Erdos99.HasMinDist1 A∧
  IsMinOn (fun B:Finset ℝ²=>diam (B:Set ℝ²))
   {B:Finset ℝ² | B.card=n∧Erdos99.HasMinDist1 B} A∧
  ¬∃p∈A,∃q∈A,∃r∈A,dist p q=1∧dist q r=1∧dist p r=1
def AI (n:ℕ) (A:Finset ℝ²):Prop:=
 Ag n A∧∀B:Finset ℝ²,Ag n B→
  JW A≤JW B∧(JW B=JW A→Bu A≤Bu B)
lemma Gu {A:Finset ℝ²} (hA:Erdos99.HasMinDist1 A):
  1≤diam (A:Set ℝ²):=by
 obtain ⟨p,hp,q,hq,hpq⟩:=hA.2
 have h:=dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
 linarith
lemma GN {A B:Finset ℝ²}
  (hA:Erdos99.HasMinDist1 A)
  (hmin:IsMinOn (fun C:Finset ℝ²=>diam (C:Set ℝ²))
    {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C} A)
  (hcard:B.card=A.card)
  (hsep:∀p∈B,∀q∈B,p≠q→1≤dist p q)
  (hdiam:diam (B:Set ℝ²)≤diam (A:Set ℝ²)):
  Erdos99.HasMinDist1 B∧diam (B:Set ℝ²)=diam (A:Set ℝ²):=by
 have hD:1≤diam (A:Set ℝ²):=Gu hA
 obtain ⟨p0,hp0,q0,hq0,hpq0⟩:=hA.2
 have hne0:p0≠q0:=by
  intro h
  rw [h,dist_self] at hpq0
  norm_num at hpq0
 have hcardB:1<B.card:=by
  rw [hcard]
  exact Finset.one_lt_card.mpr ⟨p0,hp0,q0,hq0,hne0⟩
 obtain ⟨x0,hx0,y0,hy0,hxy0⟩:=Finset.one_lt_card.mp hcardB
 have hpair:((B ×ˢ B).filter (fun z=>z.1≠z.2)).Nonempty:=
  ⟨(x0,y0),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx0,hy0⟩,hxy0⟩⟩
 obtain ⟨z,hz,hzmin⟩:=Finset.exists_min_image ((B ×ˢ B).filter (fun z=>z.1≠z.2))
  (fun w=>dist w.1 w.2) hpair
 have hz_mem:=Finset.mem_filter.mp hz
 have hz1:z.1∈B:=(Finset.mem_product.mp hz_mem.1).1
 have hz2:z.2∈B:=(Finset.mem_product.mp hz_mem.1).2
 have hzne:z.1≠z.2:=hz_mem.2
 obtain ⟨m,hm⟩:∃m:ℝ,m=dist z.1 z.2:=⟨_,rfl⟩
 have hm1:1≤ m:=by
  rw [hm]
  exact hsep z.1 hz1 z.2 hz2 hzne
 have hm0:0< m:=lt_of_lt_of_le zero_lt_one hm1
 have hmi:0≤ m⁻¹:=inv_nonneg.mpr hm0.le
 have hmle:∀x∈B,∀y∈B,x≠y→m≤dist x y:=by
  intro x hx y hy hxy
  rw [hm]
  exact hzmin (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hxy⟩)
 have hds:∀x y:ℝ²,dist (m⁻¹•x) (m⁻¹•y)=m⁻¹*dist x y:=by
  intro x y
  rw [dist_smul₀,Real.norm_of_nonneg hmi]
 have hinj:Set.InjOn (fun x:ℝ²=>m⁻¹•x) B:=by
  intro x _ y _ hxy
  exact smul_right_injective ℝ² (inv_ne_zero hm0.ne') hxy
 have hB'card:(B.image (fun x:ℝ²=>m⁻¹•x)).card=A.card:=by
  rw [Finset.card_image_of_injOn hinj,hcard]
 have hB'sep:∀u∈B.image (fun x:ℝ²=>m⁻¹•x),
   ∀w∈B.image (fun x:ℝ²=>m⁻¹•x),u≠w→dist u w≥1:=by
  intro u hu w hw huw
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hw
  have hxy:x≠y:=fun h=>huw (by rw [h])
  have hle:m≤dist x y:=hmle x hx y hy hxy
  show 1≤dist (m⁻¹•x) (m⁻¹•y)
  rw [hds]
  calc (1:ℝ)=m⁻¹*m:=(inv_mul_cancel₀ hm0.ne').symm
   _≤ m⁻¹*dist x y:=mul_le_mul_of_nonneg_left hle hmi
 have hB'unit:∃u∈B.image (fun x:ℝ²=>m⁻¹•x),
   ∃w∈B.image (fun x:ℝ²=>m⁻¹•x),dist u w=1:=by
  refine ⟨m⁻¹•z.1,Finset.mem_image_of_mem (fun x:ℝ²=>m⁻¹•x) hz1,
   m⁻¹•z.2,Finset.mem_image_of_mem (fun x:ℝ²=>m⁻¹•x) hz2,?_⟩
  rw [hds,←hm]
  exact inv_mul_cancel₀ hm0.ne'
 have hB'mem:B.image (fun x:ℝ²=>m⁻¹•x)∈
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C}:=
  ⟨hB'card,hB'sep,hB'unit⟩
 have h1:diam (A:Set ℝ²)≤
  diam ((B.image (fun x:ℝ²=>m⁻¹•x):Finset ℝ²):Set ℝ²):=hmin hB'mem
 have h2:diam ((B.image (fun x:ℝ²=>m⁻¹•x):Finset ℝ²):Set ℝ²)≤
   m⁻¹*diam (B:Set ℝ²):=by
  refine diam_le_of_forall_dist_le (mul_nonneg hmi diam_nonneg) ?_
  intro u hu w hw
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hu)
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hw)
  show dist (m⁻¹•x) (m⁻¹•y)≤ m⁻¹*diam (B:Set ℝ²)
  rw [hds]
  exact mul_le_mul_of_nonneg_left
   (dist_le_diam_of_mem B.finite_toSet.isBounded hx hy) hmi
 have h3:m*diam (A:Set ℝ²)≤diam (B:Set ℝ²):=by
  have h:=mul_le_mul_of_nonneg_left (h1.trans h2) hm0.le
  rwa [←mul_assoc,mul_inv_cancel₀ hm0.ne',one_mul] at h
 have hm_le:m≤1:=by
  by_contra hgt
  have hgt':1< m:=not_le.mp hgt
  nlinarith [mul_nonneg (sub_nonneg.mpr hgt'.le) (sub_nonneg.mpr hD)]
 have hm_eq:m=1:=le_antisymm hm_le hm1
 refine ⟨⟨fun p hp q hq hpq=>hsep p hp q hq hpq,z.1,hz1,z.2,hz2,?_⟩,
  le_antisymm hdiam ?_⟩
 ·rw [←hm,hm_eq]
 ·rw [hm_eq,one_mul] at h3
  exact h3
lemma Az {A:Finset ℝ²} {f:ℝ²→ℝ²} (hf:Set.InjOn f A) (c:ℝ):
  ((A.image f ×ˢ A.image f).filter (fun z=>dist z.1 z.2=c)).card=
    ((A ×ˢ A).filter (fun z=>dist (f z.1) (f z.2)=c)).card:=by
 symm
 refine Finset.card_bij (fun z _=>(f z.1,f z.2)) ?_ ?_ ?_
 ·intro z hz
  obtain ⟨hzA,hzc⟩:=Finset.mem_filter.mp hz
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hzA
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
   ⟨Finset.mem_image_of_mem f h1,Finset.mem_image_of_mem f h2⟩,hzc⟩
 ·intro z hz w hw hzw
  obtain ⟨hz1,hz2⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  obtain ⟨hw1,hw2⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hw).1
  have h1:f z.1=f w.1:=congrArg Prod.fst hzw
  have h2:f z.2=f w.2:=congrArg Prod.snd hzw
  exact Prod.ext (hf hz1 hw1 h1) (hf hz2 hw2 h2)
 ·intro y hy
  obtain ⟨hyB,hyc⟩:=Finset.mem_filter.mp hy
  obtain ⟨h1,h2⟩:=Finset.mem_product.mp hyB
  obtain ⟨p,hp,hp'⟩:=Finset.mem_image.mp h1
  obtain ⟨q,hq,hq'⟩:=Finset.mem_image.mp h2
  refine ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,?_⟩,?_⟩
  ·show dist (f p) (f q)=c
   rw [hp',hq']
   exact hyc
  ·exact Prod.ext hp' hq'
theorem Ag.image {n:ℕ} {A:Finset ℝ²}
  (hA:Ag n A) (f:ℝ²→ℝ²)
  (hsep:∀p∈A,∀q∈A,p≠q→1≤dist (f p) (f q))
  (hunit:∀p∈A,∀q∈A,dist (f p) (f q)=1→dist p q=1)
  (hle:∀p∈A,∀q∈A,dist (f p) (f q)≤diam (A:Set ℝ²))
  (hdiam:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²)→
    dist p q=diam (A:Set ℝ²)):
  Ag n (A.image f)∧
   diam ((A.image f:Finset ℝ²):Set ℝ²)=diam (A:Set ℝ²)∧
   JW (A.image f)≤JW A∧
   (JW A≤JW (A.image f)→
     ∀p∈A,∀q∈A,dist p q=1→dist (f p) (f q)=1)∧
   Bu (A.image f)≤Bu A∧
   (Bu A≤Bu (A.image f)→
     ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→
      dist (f p) (f q)=diam (A:Set ℝ²)):=by
 obtain ⟨hcard,hmd,hmin,htri⟩:=hA
 have hD:1≤diam (A:Set ℝ²):=Gu hmd
 have hinj:Set.InjOn f A:=by
  intro x hx y hy hxy
  by_contra hne
  have h1:=hsep x hx y hy hne
  rw [hxy,dist_self] at h1
  linarith
 have hBcard:(A.image f).card=A.card:=Finset.card_image_of_injOn hinj
 have hmin':IsMinOn (fun C:Finset ℝ²=>diam (C:Set ℝ²))
   {C:Finset ℝ² | C.card=A.card∧Erdos99.HasMinDist1 C} A:=by
  simpa only [hcard] using hmin
 have hBsep:∀x∈A.image f,∀y∈A.image f,x≠y→1≤dist x y:=by
  intro x hx y hy hxy
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
  exact hsep p hp q hq (fun h=>hxy (by rw [h]))
 have hBdiam:diam ((A.image f:Finset ℝ²):Set ℝ²)≤diam (A:Set ℝ²):=by
  refine diam_le_of_forall_dist_le (by linarith) ?_
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (Finset.mem_coe.mp hy)
  exact hle p hp q hq
 obtain ⟨hBmd,hBD⟩:=GN hmd hmin' hBcard hBsep hBdiam
 have hcount:∀c:ℝ,(∀ p∈A,∀q∈A,dist (f p) (f q)=c→dist p q=c)→
   ((A.image f ×ˢ A.image f).filter (fun z=>dist z.1 z.2=c)).card≤
     ((A ×ˢ A).filter (fun z=>dist z.1 z.2=c)).card∧
   (((A ×ˢ A).filter (fun z=>dist z.1 z.2=c)).card≤
     ((A.image f ×ˢ A.image f).filter (fun z=>dist z.1 z.2=c)).card→
     ∀p∈A,∀q∈A,dist p q=c→dist (f p) (f q)=c):=by
  intro c hc
  have hsub:(A ×ˢ A).filter (fun z=>dist (f z.1) (f z.2)=c)⊆
    (A ×ˢ A).filter (fun z=>dist z.1 z.2=c):=by
   intro z hz
   obtain ⟨hzA,hz1⟩:=Finset.mem_filter.mp hz
   obtain ⟨h1,h2⟩:=Finset.mem_product.mp hzA
   exact Finset.mem_filter.mpr ⟨hzA,hc z.1 h1 z.2 h2 hz1⟩
  rw [Az hinj c]
  refine ⟨Finset.card_le_card hsub,fun hcle p hp q hq hpq=>?_⟩
  have heq:=Finset.eq_of_subset_of_card_le hsub hcle
  have hmem:(p,q)∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=c):=
   Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hpq⟩
  rw [←heq] at hmem
  exact (Finset.mem_filter.mp hmem).2
 obtain ⟨hU1,hU2⟩:=hcount 1 hunit
 obtain ⟨hD1,hD2⟩:=hcount (diam (A:Set ℝ²)) hdiam
 refine ⟨⟨hBcard.trans hcard,hBmd,?_,?_⟩,hBD,hU1,hU2,?_,?_⟩
 ·intro C hC
  show diam ((A.image f:Finset ℝ²):Set ℝ²)≤diam (C:Set ℝ²)
  rw [hBD]
  exact hmin hC
 ·rintro ⟨x,hx,y,hy,z,hz,hxy,hyz,hxz⟩
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hz
  exact htri ⟨p,hp,q,hq,r,hr,hunit p hp q hq hxy,hunit q hq r hr hyz,
   hunit p hp r hr hxz⟩
 ·unfold Bu
  rw [hBD]
  exact hD1
 ·intro h
  unfold Bu at h
  rw [hBD] at h
  exact hD2 h
theorem AI.BC {n:ℕ} {A:Finset ℝ²}
  (hA:AI n A) (f:ℝ²→ℝ²)
  (hsep:∀p∈A,∀q∈A,p≠q→1≤dist (f p) (f q))
  (hunit:∀p∈A,∀q∈A,dist (f p) (f q)=1→dist p q=1)
  (hle:∀p∈A,∀q∈A,dist (f p) (f q)≤diam (A:Set ℝ²))
  (hdiam:∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²)→
    dist p q=diam (A:Set ℝ²)):
  (∀ p∈A,∀q∈A,dist p q=1→dist (f p) (f q)=1)∧
  (∀ p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→
    dist (f p) (f q)=diam (A:Set ℝ²)):=by
 obtain ⟨hB,-,hU1,hU2,-,hD2⟩:=Ag.image hA.1 f hsep hunit hle hdiam
 obtain ⟨hU,hDm⟩:=hA.2 (A.image f) hB
 exact ⟨hU2 hU,hD2 (hDm (le_antisymm hU1 hU))⟩
lemma DI {A:Finset ℝ²} (hA:Erdos99.HasMinDist1 A) (v:ℝ²→ℝ²)
  (hunit:∀p∈A,∀q∈A,dist p q=1→0≤ ⟪p-q,v p-v q⟫_ℝ)
  (hdiam:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→
    v p=v q∨ ⟪p-q,v p-v q⟫_ℝ<0):
  ∃t:ℝ,0<t∧∀p∈A,∀q∈A,
   (p≠q→1≤dist (p+t•v p) (q+t•v q))∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q)∧
   dist (p+t•v p) (q+t•v q)≤diam (A:Set ℝ²)∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²)↔
     dist p q=diam (A:Set ℝ²)∧v p=v q):=by
 have hD:1≤diam (A:Set ℝ²):=Gu hA
 have hdist_sq:∀(t:ℝ) (p q:ℝ²),
   dist (p+t•v p) (q+t•v q)^2=
    dist p q^2+2*t* ⟪p-q,v p-v q⟫_ℝ+t^2*‖v p-v q‖^2:=by
  intro t p q
  have hsub:(p+t•v p)-(q+t•v q)=(p-q)+t•(v p-v q):=by
   rw [smul_sub]
   abel
  rw [dist_eq_norm,dist_eq_norm,hsub,norm_add_sq_real,norm_smul,Real.norm_eq_abs,
   inner_smul_right,mul_pow,sq_abs]
  ring
 have hsame:∀(t:ℝ) (p q:ℝ²),v p=v q→
   dist (p+t•v p) (q+t•v q)=dist p q:=by
  intro t p q h
  rw [h,dist_add_right]
 have hlim:∀p q:ℝ²,Tendsto (fun t:ℝ=>dist (p+t•v p) (q+t•v q))
   (𝓝[>] 0) (𝓝 (dist p q)):=by
  intro p q
  have hc:Continuous (fun t:ℝ=>dist (p+t•v p) (q+t•v q)):=by fun_prop
  have h:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
   (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simpa using h
 have hpairs:∀p∈A,∀q∈A,∀ᶠ t in 𝓝[>] (0:ℝ),
   (p≠q→1≤dist (p+t•v p) (q+t•v q))∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q)∧
   dist (p+t•v p) (q+t•v q)≤diam (A:Set ℝ²)∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²)↔
     dist p q=diam (A:Set ℝ²)∧v p=v q):=by
  intro p hp q hq
  have h12:∀ᶠ t in 𝓝[>] (0:ℝ),
    (p≠q→1≤dist (p+t•v p) (q+t•v q))∧
    (dist (p+t•v p) (q+t•v q)=1→dist p q=1∧v p=v q):=by
   by_cases hpq:p=q
   ·refine Eventually.of_forall fun t=>⟨fun h=>(h hpq).elim,fun h=>?_⟩
    rw [hpq,dist_self] at h
    exact absurd h (by norm_num)
   ·have hge:1≤dist p q:=hA.1 p hp q hq hpq
    rcases eq_or_lt_of_le hge with h1eq | h1lt
    ·filter_upwards [eventually_mem_nhdsWithin] with t ht
     have ht0:0<t:=ht
     have h0:0≤ ⟪p-q,v p-v q⟫_ℝ:=hunit p hp q hq h1eq.symm
     have hsq:=hdist_sq t p q
     rw [←h1eq] at hsq
     have hti:0≤t* ⟪p-q,v p-v q⟫_ℝ:=mul_nonneg ht0.le h0
     refine ⟨fun _=>?_,fun h=>⟨h1eq.symm,?_⟩⟩
     ·have h1:(1:ℝ)≤dist (p+t•v p) (q+t•v q)^2:=by
       rw [hsq]
       nlinarith [mul_nonneg (sq_nonneg t) (sq_nonneg ‖v p-v q‖)]
      nlinarith [dist_nonneg (x:=p+t•v p) (y:=q+t•v q)]
     ·rw [h] at hsq
      have ht2:0<t^2:=by positivity
      have hn:‖v p-v q‖^2≤0:=by
       by_contra hcon
       have hpos:0<t^2*‖v p-v q‖^2:=mul_pos ht2 (not_le.mp hcon)
       nlinarith
      have hn0:‖v p-v q‖≤0:=by
       nlinarith [norm_nonneg (v p-v q)]
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hn0)
    ·filter_upwards [(hlim p q).eventually (Ioi_mem_nhds h1lt)] with t ht
     have ht':1<dist (p+t•v p) (q+t•v q):=ht
     exact ⟨fun _=>ht'.le,fun h=>absurd h (ne_of_gt ht')⟩
  have h34:∀ᶠ t in 𝓝[>] (0:ℝ),
    dist (p+t•v p) (q+t•v q)≤diam (A:Set ℝ²)∧
    (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²)→
      dist p q=diam (A:Set ℝ²)∧v p=v q):=by
   have hle:dist p q≤diam (A:Set ℝ²):=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
   rcases eq_or_lt_of_le hle with hdeq | hdlt
   ·rcases hdiam p hp q hq hdeq with hv | hneg
    ·refine Eventually.of_forall fun t=>?_
     rw [hsame t p q hv]
     exact ⟨hle,fun _=>⟨hdeq,hv⟩⟩
    ·have hten:Tendsto
       (fun t:ℝ=>2* ⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2)
       (𝓝[>] 0) (𝓝 (2* ⟪p-q,v p-v q⟫_ℝ)):=by
      have hc:Continuous
        (fun t:ℝ=>2* ⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2):=by
       fun_prop
      have h:=(hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
       (nhdsWithin_le_nhds (s:=Set.Ioi 0))
      simpa using h
     have hneg2:2* ⟪p-q,v p-v q⟫_ℝ<0:=by linarith
     filter_upwards [hten.eventually (Iio_mem_nhds hneg2),eventually_mem_nhdsWithin]
      with t ht ht0'
     have ht0:0<t:=ht0'
     have ht':2* ⟪p-q,v p-v q⟫_ℝ+t*‖v p-v q‖^2<0:=ht
     have hsq:=hdist_sq t p q
     rw [hdeq] at hsq
     have hlt:dist (p+t•v p) (q+t•v q)<diam (A:Set ℝ²):=by
      have h1:dist (p+t•v p) (q+t•v q)^2<diam (A:Set ℝ²)^2:=by
       rw [hsq]
       nlinarith [mul_neg_of_pos_of_neg ht0 ht']
      nlinarith [dist_nonneg (x:=p+t•v p) (y:=q+t•v q)]
     exact ⟨hlt.le,fun h=>absurd h (ne_of_lt hlt)⟩
   ·filter_upwards [(hlim p q).eventually (Iio_mem_nhds hdlt)] with t ht
    have ht':dist (p+t•v p) (q+t•v q)<diam (A:Set ℝ²):=ht
    exact ⟨ht'.le,fun h=>absurd h (ne_of_lt ht')⟩
  filter_upwards [h12,h34] with t ht12 ht34
  refine ⟨ht12.1,⟨ht12.2,fun h=>?_⟩,ht34.1,⟨ht34.2,fun h=>?_⟩⟩
  ·rw [hsame t p q h.2]
   exact h.1
  ·rw [hsame t p q h.2]
   exact h.1
 have hall:∀ᶠ t in 𝓝[>] (0:ℝ),∀p∈A,∀q∈A,
   (p≠q→1≤dist (p+t•v p) (q+t•v q))∧
   (dist (p+t•v p) (q+t•v q)=1↔dist p q=1∧v p=v q)∧
   dist (p+t•v p) (q+t•v q)≤diam (A:Set ℝ²)∧
   (dist (p+t•v p) (q+t•v q)=diam (A:Set ℝ²)↔
     dist p q=diam (A:Set ℝ²)∧v p=v q):=
  (Finset.eventually_all A).mpr fun p hp=>
    (Finset.eventually_all A).mpr fun q hq=>hpairs p hp q hq
 obtain ⟨t,ht,ht0⟩:=(hall.and eventually_mem_nhdsWithin).exists
 exact ⟨t,ht0,ht⟩
theorem H8 {n:ℕ} {A:Finset ℝ²} (hA:AI n A) (v:ℝ²→ℝ²)
  (hunit:∀p∈A,∀q∈A,dist p q=1→0≤ ⟪p-q,v p-v q⟫_ℝ)
  (hdiam:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→
    v p=v q∨ ⟪p-q,v p-v q⟫_ℝ<0):
  (∀ p∈A,∀q∈A,dist p q=1→v p=v q)∧
  (∀ p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→v p=v q):=by
 obtain ⟨t,-,ht⟩:=DI hA.1.2.1 v hunit hdiam
 obtain ⟨h1,h2⟩:=AI.BC hA (fun p=>p+t•v p)
  (fun p hp q hq=>(ht p hp q hq).1)
  (fun p hp q hq h=>((ht p hp q hq).2.1.mp h).1)
  (fun p hp q hq=>(ht p hp q hq).2.2.1)
  (fun p hp q hq h=>((ht p hp q hq).2.2.2.mp h).1)
 exact ⟨fun p hp q hq h=>((ht p hp q hq).2.1.mp (h1 p hp q hq h)).2,
  fun p hp q hq h=>((ht p hp q hq).2.2.2.mp (h2 p hp q hq h)).2⟩
theorem H7 {n:ℕ} {A:Finset ℝ²} (hA:AI n A) (v:ℝ²→ℝ²)
  (hunit:∀p∈A,∀q∈A,dist p q=1→0≤ ⟪p-q,v p-v q⟫_ℝ)
  (hdiam:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→v p=v q):
  ∀p∈A,∀q∈A,dist p q=1→v p=v q:=
 (H8 hA v hunit (fun p hp q hq h=>Or.inl (hdiam p hp q hq h))).1
theorem D5 {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  (S:Set ℝ²)
  (hS:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→(p∈S↔q∈S))
  (hcross:∃p∈A,∃q∈A,dist p q=1∧p∈S∧q∉S)
  (w:ℝ²) (hw:w≠0):
  ∃p∈A,∃q∈A,dist p q=1∧p∈S∧q∉S∧ ⟪p-q,w⟫_ℝ<0:=by
 classical
 by_contra hcon
 have hcon':∀p∈A,∀q∈A,dist p q=1→p∈S→q∉S→0≤ ⟪p-q,w⟫_ℝ:=by
  intro p hp q hq hpq hpS hqS
  by_contra hneg
  exact hcon ⟨p,hp,q,hq,hpq,hpS,hqS,not_le.mp hneg⟩
 obtain ⟨v,hv1,hv0⟩:∃v:ℝ²→ℝ²,(∀ x,x∈S→v x=w)∧(∀ x,x∉S→v x=0):=
  ⟨fun x=>if x∈S then w else 0,fun x hx=>if_pos hx,fun x hx=>if_neg hx⟩
 have hunit:∀p∈A,∀q∈A,dist p q=1→0≤ ⟪p-q,v p-v q⟫_ℝ:=by
  intro p hp q hq hpq
  by_cases hpS:p∈S
  ·by_cases hqS:q∈S
   ·exact le_of_eq (by rw [hv1 p hpS,hv1 q hqS,sub_self,inner_zero_right])
   ·rw [hv1 p hpS,hv0 q hqS,sub_zero]
    exact hcon' p hp q hq hpq hpS hqS
  ·by_cases hqS:q∈S
   ·have h:=hcon' q hq p hp (by rw [dist_comm];exact hpq) hqS hpS
    have h2: ⟪p-q,v p-v q⟫_ℝ= ⟪q-p,w⟫_ℝ:=by
     rw [hv0 p hpS,hv1 q hqS,zero_sub,inner_neg_right,←inner_neg_left,neg_sub]
    rw [h2]
    exact h
   ·exact le_of_eq (by rw [hv0 p hpS,hv0 q hqS,sub_self,inner_zero_right])
 have hdiam:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→v p=v q:=by
  intro p hp q hq hpq
  by_cases hpS:p∈S
  ·rw [hv1 p hpS,hv1 q ((hS p hp q hq hpq).mp hpS)]
  ·rw [hv0 p hpS,hv0 q (fun h=>hpS ((hS p hp q hq hpq).mpr h))]
 obtain ⟨p,hp,q,hq,hpq,hpS,hqS⟩:=hcross
 have h:=H7 hA v hunit hdiam p hp q hq hpq
 rw [hv1 p hpS,hv0 q hqS] at h
 exact hw h
theorem JX {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  {p:ℝ²} (hp:p∈A) (hpd:∀q∈A,dist p q≠diam (A:Set ℝ²))
  (hpu:∃q∈A,dist p q=1) (w:ℝ²) (hw:w≠0):
  ∃q∈A,dist p q=1∧0< ⟪q-p,w⟫_ℝ:=by
 have hS:∀a∈A,∀b∈A,dist a b=diam (A:Set ℝ²)→
   (a∈({p}:Set ℝ²)↔b∈({p}:Set ℝ²)):=by
  intro a ha b hb hab
  constructor
  ·intro h
   rw [Set.mem_singleton_iff] at h
   rw [h] at hab
   exact absurd hab (hpd b hb)
  ·intro h
   rw [Set.mem_singleton_iff] at h
   rw [h,dist_comm] at hab
   exact absurd hab (hpd a ha)
 obtain ⟨q,hq,hpq⟩:=hpu
 have hqp:q∉({p}:Set ℝ²):=by
  intro h
  rw [Set.mem_singleton_iff] at h
  rw [h,dist_self] at hpq
  norm_num at hpq
 obtain ⟨a,ha,b,hb,hab,haS,hbS,hneg⟩:=D5 hA {p} hS
  ⟨p,hp,q,hq,hpq,Set.mem_singleton p,hqp⟩ w hw
 rw [Set.mem_singleton_iff] at haS
 rw [haS] at hab hneg
 refine ⟨b,hb,hab,?_⟩
 have h2: ⟪b-p,w⟫_ℝ=-⟪p-b,w⟫_ℝ:=by
  rw [←inner_neg_left,neg_sub]
 linarith
lemma DL {u:ℝ²} (hu:u≠0):∃w:ℝ²,w≠0∧ ⟪u,w⟫_ℝ=0:=by
 refine ⟨WithLp.toLp 2 ![-u 1,u 0],fun h=>hu ?_,?_⟩
 ·have h0:-u 1=0:=by simpa using congrArg (fun x:ℝ²=>x 0) h
  have h1:u 0=0:=by simpa using congrArg (fun x:ℝ²=>x 1) h
  ext i
  fin_cases i
  ·simpa using h1
  ·simpa using h0
 ·rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_two,mul_comm]
end E99.A2
end
section
namespace E99.Ad
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
theorem Dx {ι V:Type*} [AddCommGroup V] [Module ℝ V] (s:Finset ι)
  (a:ι→V →ₗ[ℝ] ℝ) (b:V →ₗ[ℝ] ℝ)
  (h:∀v:V,(∀ e∈s,0≤a e v)→0≤b v):
  ∃c:ι→ℝ,(∀ e∈s,0≤ c e)∧∀v:V,b v=∑e∈s,c e*a e v:=by
 classical
 induction s using Finset.induction_on generalizing a b with
 | empty=>
   refine ⟨fun _=>0,fun _ _=>le_rfl,fun v=>?_⟩
   have h1:=h v (by simp)
   have h2:=h (-v) (by simp)
   rw [map_neg] at h2
   rw [Finset.sum_empty]
   linarith
 | insert i t hi ih=>
   by_cases hcase:∀v:V,(∀ e∈t,0≤a e v)→0≤b v
   ·obtain ⟨c,hc0,hc⟩:=ih a b hcase
    refine ⟨fun e=>if e=i then 0 else c e,fun e he=>?_,fun v=>?_⟩
    ·by_cases hei:e=i
     ·simp [hei]
     ·simp only [if_neg hei]
      exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
    ·rw [Finset.sum_insert hi]
     dsimp only
     rw [if_pos rfl,zero_mul,zero_add,hc v]
     refine Finset.sum_congr rfl fun e he=>?_
     rw [if_neg (fun h':e=i=>hi (h'▸he))]
   ·obtain ⟨x,hx,hbx⟩:∃x:V,(∀ e∈t,0≤a e x)∧b x<0:=by
     by_contra hne
     exact hcase fun v hv=>by
      by_contra hb
      exact hne ⟨v,hv,not_le.mp hb⟩
    have hα:a i x<0:=by
     by_contra hcon
     have :=h x ((Finset.forall_mem_insert _ _ _).mpr ⟨not_lt.mp hcon,hx⟩)
     linarith
    have hα0:a i x≠0:=ne_of_lt hα
    have hred:∀v:V,(∀ e∈t,0≤(a e-(a e x/a i x)•a i) v)→
      0≤(b-(b x/a i x)•a i) v:=by
     intro v hv
     have hy:∀e∈insert i t,0≤a e (v-(a i v/a i x)•x):=by
      refine (Finset.forall_mem_insert _ _ _).mpr ⟨?_,fun e he=>?_⟩
      ·have h0:a i (v-(a i v/a i x)•x)=0:=by
        rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hα0,sub_self]
       exact le_of_eq h0.symm
      ·have h1:=hv e he
       rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h1
       rw [map_sub,map_smul,smul_eq_mul]
       have e1:a e v-a i v/a i x*a e x=a e v-a e x/a i x*a i v:=by ring
       rw [e1]
       exact h1
     have key:=h _ hy
     rw [map_sub,map_smul,smul_eq_mul] at key
     rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
     have e2:b v-b x/a i x*a i v=b v-a i v/a i x*b x:=by ring
     rw [e2]
     exact key
    obtain ⟨c,hc0,hc⟩:=ih _ _ hred
    refine ⟨fun e=>if e=i then (b x-∑f∈t,c f*a f x)/a i x else c e,
     fun e he=>?_,fun v=>?_⟩
    ·by_cases hei:e=i
     ·simp only [if_pos hei]
      refine div_nonneg_of_nonpos ?_ (le_of_lt hα)
      have :0≤∑f∈t,c f*a f x:=
       Finset.sum_nonneg fun f hf=>mul_nonneg (hc0 f hf) (hx f hf)
      linarith
     ·simp only [if_neg hei]
      exact hc0 e ((Finset.mem_insert.mp he).resolve_left hei)
    ·have hv:=hc v
     simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hv
     have e1:∑e∈t,c e*(a e v-a e x/a i x*a i v)
       =∑e∈t,c e*a e v-(∑ e∈t,c e*a e x)/a i x*a i v:=by
      rw [Finset.sum_div,Finset.sum_mul,←Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _=>?_
      ring
     rw [e1] at hv
     rw [Finset.sum_insert hi]
     dsimp only
     rw [if_pos rfl]
     have e3:∑e∈t,(if e=i then (b x-∑f∈t,c f*a f x)/a i x else c e)*a e v
       =∑e∈t,c e*a e v:=by
      refine Finset.sum_congr rfl fun e he=>?_
      rw [if_neg (fun h':e=i=>hi (h'▸he))]
     rw [e3]
     linear_combination hv
theorem Il {ι V:Type*} [AddCommGroup V] [Module ℝ V] (s:Finset ι)
  (a:ι→V →ₗ[ℝ] ℝ)
  (h:∀v:V,(∀ e∈s,0≤a e v)→∀e∈s,a e v=0):
  ∃μ:ι→ℝ,(∀ e∈s,0<μ e)∧∀v:V,∑e∈s,μ e*a e v=0:=by
 classical
 have key:∀e∈s,∃c:ι→ℝ,(∀ f∈s,0≤ c f)∧
   ∀v:V,-(a e v)=∑f∈s,c f*a f v:=by
  intro e he
  obtain ⟨c,hc0,hc⟩:=Dx s a (-(a e)) (fun v hv=>by
   rw [LinearMap.neg_apply,h v hv e he,neg_zero])
  exact ⟨c,hc0,fun v=>by rw [←hc v,LinearMap.neg_apply]⟩
 choose! c hc0 hc using key
 refine ⟨fun f=>1+∑e∈s,c e f,fun f hf=>?_,fun v=>?_⟩
 ·have :0≤∑e∈s,c e f:=Finset.sum_nonneg fun e he=>hc0 e he f hf
  linarith
 ·have h1:∑f∈s,(1+∑e∈s,c e f)*a f v
    =∑f∈s,a f v+∑e∈s,∑f∈s,c e f*a f v:=by
   rw [Finset.sum_comm,←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun f _=>?_
   rw [add_mul,one_mul,Finset.sum_mul]
  have h2:∑e∈s,∑f∈s,c e f*a f v=∑e∈s,-(a e v):=
   Finset.sum_congr rfl fun e he=>(hc e he v).symm
  rw [h1,h2,Finset.sum_neg_distrib,add_neg_cancel]
open E99.A2
noncomputable def CN (p q:ℝ²):(ℝ²→ℝ²) →ₗ[ℝ] ℝ where
 toFun v:= ⟪p-q,v p-v q⟫_ℝ
 map_add' v w:=by
  rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm,inner_add_right]
 map_smul' c v:=by
  rw [Pi.smul_apply,Pi.smul_apply,←smul_sub,real_inner_smul_right,RingHom.id_apply,
   smul_eq_mul]
lemma CQ (p q:ℝ²) (v:ℝ²→ℝ²):CN p q v= ⟪p-q,v p-v q⟫_ℝ:=rfl
lemma CR (p q:ℝ²) (v:ℝ²→ℝ²):CN q p v=CN p q v:=by
 rw [CQ,CQ,←neg_sub p q,←neg_sub (v p) (v q),inner_neg_neg]
theorem E9 {ι V V':Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s:Finset ι)
  (a:ι→V →ₗ[ℝ] ℝ) (g:V →ₗ[ℝ] V')
  (hg:∀v:V,(∀ e∈s,a e v=0)→ g v=0→v=0):
  Module.finrank ℝ V≤Module.finrank ℝ V'+s.card:=by
 have hinj:Function.Injective ((LinearMap.pi fun e: ↥s=>a e.1).prod g):=by
  refine (injective_iff_map_eq_zero _).mpr fun v hv=>?_
  have h1:(LinearMap.pi fun e: ↥s=>a e.1) v=0:=congrArg Prod.fst hv
  exact hg v (fun e he=>congrFun h1 ⟨e,he⟩) (congrArg Prod.snd hv)
 have h1:=LinearMap.finrank_le_finrank_of_injective hinj
 rw [Module.finrank_prod,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at h1
 omega
lemma E5 (ι:Type*) [Finite ι] :
  Module.finrank ℝ (ι→ℝ²)=2*Nat.card ι:=by
 have :=Fintype.ofFinite ι
 rw [Module.finrank_pi_fintype ℝ,Finset.sum_const,Finset.card_univ,smul_eq_mul,
  finrank_euclideanSpace_fin,Nat.card_eq_fintype_card,mul_comm]
lemma exists_extension {ι M:Type*} [AddCommGroup M] [Module ℝ M] (S:Finset ℝ²)
  (c:S→ι):
  ∃L:(ι→M) →ₗ[ℝ] (ℝ²→M),
   (∀ (w:ι→M) (p:ℝ²) (hp:p∈S),L w p=w (c ⟨p,hp⟩))∧
   ∀(w:ι→M) (p:ℝ²),p∉S→L w p=0:=by
 classical
 exact ⟨{ toFun:=fun w p=>if h:p∈S then w (c ⟨p,h⟩) else 0
          map_add':=fun w w'=>funext fun p=>by by_cases h:p∈S<;>simp [h]
          map_smul':=fun a w=>funext fun p=>by by_cases h:p∈S<;>simp [h] },
  fun w p hp=>dif_pos hp,fun w p hp=>dif_neg hp⟩
theorem D6 {n:ℕ} {A S:Finset ℝ²} (hA:AI n A)
  (hSA:S⊆A) (hS:∀p∈S,∀q∈A,dist p q=1→q∈S)
  (hne:∃p∈S,∃q∈S,dist p q=1):
  ∃p∈S,∃q∈A,dist p q=diam (A:Set ℝ²):=by
 classical
 by_contra hcon
 obtain ⟨p₀,hp₀,q₀,hq₀,hpq₀⟩:=hne
 have hiff:∀p∈A,∀q∈A,dist p q=1→(p∈S↔q∈S):=fun p hp q hq h=>
  ⟨fun hpS=>hS p hpS q hq h,fun hqS=>hS q hqS p hp ((dist_comm q p).trans h)⟩
 have h1:(if p₀∈S then p₀ else 0)=(if q₀∈S then q₀ else 0):=
  H7 hA (fun p=>if p∈S then p else 0)
   (fun p hp q hq hpq=>by
     show 0≤ ⟪p-q,(if p∈S then p else 0)-(if q∈S then q else 0)⟫_ℝ
     by_cases hpS:p∈S
     ·rw [if_pos hpS,if_pos ((hiff p hp q hq hpq).mp hpS)]
      exact real_inner_self_nonneg
     ·have hqS:q∉S:=fun hqS=>hpS ((hiff p hp q hq hpq).mpr hqS)
      have h0: ⟪p-q,(0:ℝ²)-0⟫_ℝ=0:=by rw [sub_zero,inner_zero_right]
      rw [if_neg hpS,if_neg hqS]
      exact le_of_eq h0.symm)
   (fun p hp q hq hpq=>by
     have hpS:p∉S:=fun hpS=>hcon ⟨p,hpS,q,hq,hpq⟩
     have hqS:q∉S:=fun hqS=>hcon ⟨q,hqS,p,hp,(dist_comm q p).trans hpq⟩
     show (if p∈S then p else 0)=(if q∈S then q else 0)
     rw [if_neg hpS,if_neg hqS])
   p₀ (hSA hp₀) q₀ (hSA hq₀) hpq₀
 rw [if_pos hp₀,if_pos hq₀] at h1
 rw [h1,dist_self] at hpq₀
 exact zero_ne_one hpq₀
lemma Ev {A:Finset ℝ²} (hd:0<diam (A:Set ℝ²)) {p b r:ℝ²}
  (hb:b∈A) (hr:r∈A) (hpb:dist p b=diam (A:Set ℝ²))
  (hpr:dist p r=diam (A:Set ℝ²)):0< ⟪b-p,r-p⟫_ℝ:=by
 have h1:‖b-p‖=diam (A:Set ℝ²):=by
  rw [←dist_eq_norm,dist_comm]
  exact hpb
 have h2:‖r-p‖=diam (A:Set ℝ²):=by
  rw [←dist_eq_norm,dist_comm]
  exact hpr
 have h3:‖(b-p)-(r-p)‖≤diam (A:Set ℝ²):=by
  rw [sub_sub_sub_cancel_right,←dist_eq_norm]
  exact dist_le_diam_of_mem A.finite_toSet.isBounded hb hr
 have h4:=norm_sub_sq_real (b-p) (r-p)
 rw [h1,h2] at h4
 have h5:‖(b-p)-(r-p)‖^2≤diam (A:Set ℝ²)^2:=
  pow_le_pow_left₀ (norm_nonneg _) h3 2
 have h6:0<diam (A:Set ℝ²)^2:=pow_pos hd 2
 linarith
theorem DV {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hpq:dist p q=diam (A:Set ℝ²)):
  ∃r∈A,dist p r=1:=by
 classical
 by_contra hno
 have hno':∀r∈A,dist p r≠1:=fun r hr h=>hno ⟨r,hr,h⟩
 have hd:0<diam (A:Set ℝ²):=lt_of_lt_of_le zero_lt_one (Gu hA.1.2.1)
 have hne:∀b:ℝ²,dist p b=diam (A:Set ℝ²)→b≠p:=by
  intro b hb hbp
  rw [hbp,dist_self] at hb
  exact hd.ne hb
 obtain ⟨v,hv⟩:∃v:ℝ²→ℝ²,v=fun x=>if x=p then q-p else 0:=⟨_,rfl⟩
 have hvp:v p=q-p:=by
  rw [hv]
  exact if_pos rfl
 have hvn:∀x,x≠p→v x=0:=fun x hx=>by
  rw [hv]
  exact if_neg hx
 have hunit:∀a∈A,∀b∈A,dist a b=1→0≤ ⟪a-b,v a-v b⟫_ℝ:=by
  intro a ha b hb hab
  have hap:a≠p:=fun h=>hno' b hb (by rw [←h];exact hab)
  have hbp:b≠p:=fun h=>hno' a ha (by rw [←h,dist_comm];exact hab)
  simp only [hvn a hap,hvn b hbp,sub_zero,inner_zero_right,le_refl]
 have hdiam:∀a∈A,∀b∈A,dist a b=diam (A:Set ℝ²)→
   v a=v b∨ ⟪a-b,v a-v b⟫_ℝ<0:=by
  intro a ha b hb hab
  by_cases hap:a=p
  ·rw [hap] at hab⊢
   have h:=Ev hd hb hq hab hpq
   right
   rw [hvp,hvn b (hne b hab),sub_zero,←neg_sub b p,inner_neg_left]
   linarith
  ·by_cases hbp:b=p
   ·rw [hbp] at hab⊢
    have h:=Ev hd ha hq ((dist_comm _ _).trans hab) hpq
    right
    rw [hvn a hap,hvp,zero_sub,inner_neg_right]
    linarith
   ·left
    rw [hvn a hap,hvn b hbp]
 have key:=(H8 hA v hunit hdiam).2 p hp q hq hpq
 rw [hvp,hvn q (hne q hpq)] at key
 exact hne q hpq (sub_eq_zero.mp key)
end E99.Ad
end
section
namespace E99.AV
section EstablishedExternalResults
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section Winding
def K7 (x:ℂ):List ℂ→ℝ
 | u :: v :: l=>arg ((v-x)/(u-x))+K7 x (v :: l)
 | _=>0
def HZ:List ℂ→Set ℂ
 | u :: v :: l=>segment ℝ u v∪HZ (v :: l)
 | [u]=>{u}
 | []=>∅
lemma EV (u:ℂ) (l:List ℂ):u∈HZ (u :: l):=by
 cases l with
 | nil=>simp [HZ]
 | cons v l=>exact Or.inl (left_mem_segment ℝ u v)
def JT (x z:ℂ):ℂ:=(z-x)/(‖z-x‖:ℂ)
lemma DX (x:ℂ):∀(u:ℂ) (l:List ℂ),x∉HZ (u :: l)→
  cexp (K7 x (u :: l)*I)*JT x u=JT x ((u :: l).getLast (by simp))
 | u,[],_=>by simp [K7]
 | u,v :: l,h=>by
   have hu:u-x≠0:=by
    intro h0;apply h;left;rw [sub_eq_zero.mp h0];exact left_mem_segment ℝ x v
   have hv:v-x≠0:=by
    intro h0;apply h;left;rw [sub_eq_zero.mp h0];exact right_mem_segment ℝ u x
   have ih:=DX x v l (fun h'=>h (Or.inr h'))
   have key:cexp (arg ((v-x)/(u-x))*I)*JT x u=JT x v:=by
    have hq:=norm_mul_exp_arg_mul_I ((v-x)/(u-x))
    have hn:(‖(v-x)/(u-x)‖:ℂ)≠0:=by
     rw [ofReal_ne_zero,norm_ne_zero_iff];exact div_ne_zero hv hu
    have he:cexp (↑(arg ((v-x)/(u-x)))*I)=
      (v-x)/(u-x)/‖(v-x)/(u-x)‖:=by
     rw [eq_div_iff hn,mul_comm];exact hq
    rw [he]
    simp only [JT,norm_div]
    have h1:(‖u-x‖:ℂ)≠0:=by rw [ofReal_ne_zero,norm_ne_zero_iff];exact hu
    have h2:(‖v-x‖:ℂ)≠0:=by rw [ofReal_ne_zero,norm_ne_zero_iff];exact hv
    push_cast
    field_simp
   rw [List.getLast_cons_cons,←ih]
   simp only [K7]
   rw [ofReal_add,add_mul,Complex.exp_add,mul_comm (cexp _) (cexp _),mul_assoc,key]
lemma KC (x u:ℂ) (l:List ℂ) (hx:x∉HZ (u :: l))
  (hc:(u :: l).getLast (by simp)=u):∃n:ℤ,K7 x (u :: l)=2*π*n:=by
 have h:=DX x u l hx
 rw [hc] at h
 have hu:u-x≠0:=by
  intro h0;apply hx;rw [sub_eq_zero.mp h0];exact EV _ _
 have hd:JT x u≠0:=by
  rw [JT];refine div_ne_zero hu ?_
  rw [ofReal_ne_zero,norm_ne_zero_iff];exact hu
 have h1:cexp (K7 x (u :: l)*I)=1:=
  mul_right_cancel₀ hd (h.trans (one_mul _).symm)
 obtain ⟨n,hn⟩:=Complex.exp_eq_one_iff.mp h1
 refine ⟨n,?_⟩
 have :((K7 x (u :: l):ℝ):ℂ)=((2*π*n:ℝ):ℂ):=by
  have hI:(I:ℂ)≠0:=I_ne_zero
  apply mul_right_cancel₀ hI
  rw [hn];push_cast;ring
 exact_mod_cast this
lemma GM {u v x:ℂ} (h:x∉segment ℝ u v):
  (v-x)/(u-x)∈slitPlane:=by
 have hu:u-x≠0:=by
  intro h0;apply h;rw [sub_eq_zero.mp h0];exact left_mem_segment ℝ x v
 by_contra hq
 rw [mem_slitPlane_iff] at hq
 push_neg at hq
 obtain ⟨hre,him⟩:=hq
 set q:=(v-x)/(u-x) with hqdef
 have hqr:q=((q.re:ℝ):ℂ):=by apply Complex.ext<;>simp [him]
 have hvx:v-x=q*(u-x):=by rw [hqdef];field_simp
 set s:=-q.re with hs
 have hs0:0≤ s:=by linarith
 apply h
 rw [segment_eq_image]
 refine ⟨1/(1+s),⟨by positivity,?_⟩,?_⟩
 ·rw [div_le_one (by positivity)];linarith
 ·have h1s:(1+(s:ℂ))≠0:=by
   have :(0:ℝ)<1+s:=by linarith
   exact_mod_cast this.ne'
  rw [hqr] at hvx
  have hv:v=x+(-(s:ℂ))*(u-x):=by
   rw [hs];push_cast;linear_combination hvx
  simp only [Complex.real_smul]
  rw [hv]
  push_cast
  field_simp
  ring
lemma BD (x:ℂ):∀(u:ℂ) (l:List ℂ),x∉HZ (u :: l)→
  ContinuousAt (fun y=>K7 y (u :: l)) x
 | u,[],_=>by simp only [K7];exact continuousAt_const
 | u,v :: l,h=>by
   have hu:u-x≠0:=by
    intro h0;apply h;left;rw [sub_eq_zero.mp h0];exact left_mem_segment ℝ x v
   have ih:=BD x v l (fun h'=>h (Or.inr h'))
   simp only [K7]
   refine ContinuousAt.add ?_ ih
   exact ContinuousAt.comp (g:=arg) (f:=fun y=>(v-y)/(u-y))
    (continuousAt_arg (GM (fun h'=>h (Or.inl h'))))
    ((continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id) hu)
lemma K9 {C:Set ℂ} (hC:IsPreconnected C) (u:ℂ) (l:List ℂ)
  (hc:(u :: l).getLast (by simp)=u) (hCp:∀y∈C,y∉HZ (u :: l))
  {y z:ℂ} (hy:y∈C) (hz:z∈C):K7 y (u :: l)=K7 z (u :: l):=by
 have hd:IsDiscrete (range ((↑):ℤ→ℝ)):=
  IsEmbedding.isDiscrete_range Int.isClosedEmbedding_coe_real.isEmbedding.isInducing
 have hcont:ContinuousOn (fun w=>K7 w (u :: l)/(2*π)) C:=by
  intro w hw
  exact ((BD w u l (hCp w hw)).div_const _).continuousWithinAt
 have hmaps:MapsTo (fun w=>K7 w (u :: l)/(2*π)) C (range ((↑):ℤ→ℝ)):=by
  intro w hw
  obtain ⟨n,hn⟩:=KC w u l (hCp w hw) hc
  refine ⟨n,?_⟩
  simp only [hn]
  field_simp
 have :=hC.constant_of_mapsTo hd hcont hmaps hy hz
 have hpi:(2*π)≠0:=by positivity
 field_simp at this
 exact this
end Winding
section Sides
def wc (a b z:ℂ):ℂ:=(z-a)/(b-a)
variable {a b:ℂ}
lemma Ci (hab:a≠b) (z:ℂ):z=a+(b-a)*wc a b z:=by
 have :b-a≠0:=sub_ne_zero.mpr hab.symm
 simp only [wc];field_simp;ring
lemma K0 (z p:ℂ):wc a b z-wc a b p=(z-p)/(b-a):=by
 simp only [wc];ring
lemma Go (hab:a≠b) (z p:ℂ):
  ‖wc a b z-wc a b p‖*‖b-a‖=dist z p:=by
 have :b-a≠0:=sub_ne_zero.mpr hab.symm
 rw [K0,norm_div,dist_eq_norm,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr this)]
end Sides
section Cutting
variable {a b:ℂ}
lemma C9 (hab:a≠b) {w:ℂ} (hw:w≠0):
  (b-(a+(b-a)*w))/(a-(a+(b-a)*w))=(w-1)/w:=by
 have hba:b-a≠0:=sub_ne_zero.mpr hab.symm
 rw [div_eq_div_iff (by
  intro h;apply hw
  have :(b-a)*w=0:=by linear_combination -h
  exact (mul_eq_zero.mp this).resolve_left hba) hw]
 ring
end Cutting
end
end EstablishedExternalResults
section PlaneFaces
open scoped BigOperators Real
open Set Metric Complex
noncomputable section
open Classical
section UnitGraph
lemma IJ {X:Finset ℂ} (hX:∀x∈X,∀y∈X,x≠y→1≤dist x y)
  {a b c d:ℂ} (ha:a∈X) (hb:b∈X) (hc:c∈X) (hd:d∈X)
  (hab:dist a b=1) (hcd:dist c d=1)
  (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d) {p:ℂ}
  (hp1:p∈segment ℝ a b) (hp2:p∈segment ℝ c d):False:=by
 have e1:=dist_add_dist_of_mem_segment hp1
 have e2:=dist_add_dist_of_mem_segment hp2
 rw [dist_comm c p] at e2
 have h1:=hX a ha c hc hac
 have h2:=hX a ha d hd had
 have h3:=hX b hb c hc hbc
 have h4:=hX b hb d hd hbd
 have t1:=dist_triangle a p c
 have t2:=dist_triangle a p d
 have t3:=dist_triangle b p c
 have t4:=dist_triangle b p d
 rw [dist_comm b p] at t3 t4
 have s1:dist a p=1/2:=by linarith
 have s2:dist p b=1/2:=by linarith
 have s3:dist p c=1/2:=by linarith
 have hpb:p-a=b-p:=by
  have hr:SameRay ℝ (p-a) (b-p):=by
   rw [sameRay_iff_norm_add]
   simp only [sub_add_sub_cancel',←dist_eq_norm]
   rw [dist_comm p a,dist_comm b p,dist_comm b a];linarith
  exact hr.eq_of_norm_eq
   (by rw [←dist_eq_norm,←dist_eq_norm,dist_comm p a,dist_comm b p];linarith)
 have hpc:p-a=c-p:=by
  have hr:SameRay ℝ (p-a) (c-p):=by
   rw [sameRay_iff_norm_add]
   simp only [sub_add_sub_cancel',←dist_eq_norm]
   rw [dist_comm p a,dist_comm c p,dist_comm c a];linarith
  exact hr.eq_of_norm_eq
   (by rw [←dist_eq_norm,←dist_eq_norm,dist_comm p a,dist_comm c p];linarith)
 exact hbc (by rw [hpb] at hpc;linear_combination hpc)
end UnitGraph
end
end PlaneFaces
section Winding
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma Ar {z w:ℂ} (hz:0<z.re) (hw:0<w.re):
  arg (w/z)=arg w-arg z:=by
 have hz0:z≠0:=by rintro rfl;simp at hz
 have hw0:w≠0:=by rintro rfl;simp at hw
 have h1:=abs_arg_lt_pi_div_two_iff.2 (Or.inl hz)
 have h2:=abs_arg_lt_pi_div_two_iff.2 (Or.inl hw)
 have hzpi:arg z≠π:=by
  intro h;rw [h,abs_of_pos Real.pi_pos] at h1;linarith [Real.pi_pos]
 rw [div_eq_mul_inv,(arg_mul_eq_add_arg_iff hw0 (inv_ne_zero hz0)).2,arg_inv,if_neg hzpi]
 ·ring
 ·rw [arg_inv,if_neg hzpi]
  rw [abs_lt] at h1 h2
  constructor<;>linarith
lemma K8 {x ω:ℂ}:∀(u:ℂ) (l:List ℂ),
  (∀ v∈u :: l,0<((v-x)*conj ω).re)→
  K7 x (u :: l)=arg (((u :: l).getLast (by simp)-x)*conj ω)-arg ((u-x)*conj ω)
 | u,[],_=>by simp [K7]
 | u,v :: l,h=>by
   have ih:=K8 v l (fun y hy=>h y (List.mem_cons_of_mem _ hy))
   have hu:=h u (by simp)
   have hv:=h v (by simp)
   have hω:conj ω≠0:=by rintro h0;rw [h0,mul_zero] at hu;simp at hu
   have hq:(v-x)/(u-x)=((v-x)*conj ω)/((u-x)*conj ω):=by
    rw [mul_div_mul_right _ _ hω]
   simp only [K7]
   rw [ih,hq,Ar hu hv,List.getLast_cons_cons]
   ring
lemma KA {x ω:ℂ} (u:ℂ) (l:List ℂ)
  (hc:(u :: l).getLast (by simp)=u) (h:∀v∈u :: l,0<((v-x)*conj ω).re):
  K7 x (u :: l)=0:=by
 rw [K8 u l h,hc,sub_self]
lemma I8 (w:ℂ):
  ((w-1)/w).re=(w.re^2-w.re+w.im^2)/normSq w∧
    ((w-1)/w).im=w.im/normSq w:=by
 rw [div_re,div_im]
 simp only [sub_re,one_re,sub_im,one_im,sub_zero]
 constructor<;>ring
lemma I7 {w:ℂ} (hw:‖w-1/2‖<1/2):w.re^2-w.re+w.im^2<0:=by
 have h:=(sq_lt_sq₀ (norm_nonneg _) (by norm_num)).2 hw
 rw [←normSq_eq_norm_sq,normSq_apply] at h
 simp only [sub_re,sub_im] at h
 norm_num at h
 nlinarith
lemma Gk {w:ℂ} (hw:‖w-1/2‖<1/2):0<normSq w:=by
 rw [normSq_pos]
 rintro rfl
 norm_num at hw
lemma As {w:ℂ} (hw:‖w-1/2‖<1/2) (him:0<w.im):
  π/2<arg ((w-1)/w):=by
 obtain ⟨hre,hi⟩:=I8 w
 have hn:=Gk hw
 have h1:((w-1)/w).re<0:=by rw [hre];exact div_neg_of_neg_of_pos (I7 hw) hn
 have h2:0<((w-1)/w).im:=by rw [hi];exact div_pos him hn
 have h3:¬ |arg ((w-1)/w)| ≤π/2:=by rw [abs_arg_le_pi_div_two_iff];linarith
 rw [abs_of_nonneg (arg_nonneg_iff.2 h2.le)] at h3
 linarith
lemma At {w:ℂ} (hw:‖w-1/2‖<1/2) (him:w.im<0):
  arg ((w-1)/w)< -(π/2):=by
 obtain ⟨hre,hi⟩:=I8 w
 have hn:=Gk hw
 have h1:((w-1)/w).re<0:=by rw [hre];exact div_neg_of_neg_of_pos (I7 hw) hn
 have h2:((w-1)/w).im<0:=by rw [hi];exact div_neg_of_neg_of_pos him hn
 have h3:¬ |arg ((w-1)/w)| ≤π/2:=by rw [abs_arg_le_pi_div_two_iff];linarith
 rw [abs_of_neg (arg_neg_iff.2 h2)] at h3
 linarith
lemma KB {a b:ℂ} (hab:a≠b) (l:List ℂ)
  (hm:(a+b)/2∉HZ (b :: l)):
  ∃r>0,∀x y:ℂ,dist x ((a+b)/2)< r→dist y ((a+b)/2)< r→
   0<(wc a b x).im→(wc a b y).im<0→K7 x (a :: b :: l)≠K7 y (a :: b :: l):=by
 set m:=(a+b)/2 with hmdef
 have hgc:=BD m b l hm
 obtain ⟨δ,hδ,hδg⟩:=Metric.continuousAt_iff.mp hgc (π/2) (by positivity)
 have hba:0<‖b-a‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
 have hwm:wc a b m=1/2:=by
  have :b-a≠0:=sub_ne_zero.mpr hab.symm
  simp only [wc,hmdef];field_simp;ring
 refine ⟨min δ (‖b-a‖/2),lt_min hδ (by positivity),?_⟩
 have key:∀x:ℂ,dist x m< min δ (‖b-a‖/2)→
   ‖wc a b x-1/2‖<1/2∧K7 x (a :: b :: l)=
    arg ((wc a b x-1)/wc a b x)+K7 x (b :: l)∧
    |K7 x (b :: l)-K7 m (b :: l)| <π/2:=by
  intro x hx
  have hx1:=hx.trans_le (min_le_left _ _)
  have hx2:=hx.trans_le (min_le_right _ _)
  have hn:=Go hab x m
  rw [hwm] at hn
  have hw:‖wc a b x-1/2‖<1/2:=by
   by_contra hc;push_neg at hc
   have :‖b-a‖/2≤dist x m:=by rw [←hn];nlinarith
   linarith
  refine ⟨hw,?_,?_⟩
  ·have hw0:wc a b x≠0:=by rintro h0;rw [h0] at hw;norm_num at hw
   simp only [K7]
   congr 2
   conv_lhs=>rw [Ci hab x]
   exact C9 hab hw0
  ·have :=hδg hx1
   rwa [Real.dist_eq] at this
 intro x y hx hy hxi hyi heq
 obtain ⟨hwx,ex,gx⟩:=key x hx
 obtain ⟨hwy,ey,gy⟩:=key y hy
 have h1:=As hwx hxi
 have h2:=At hwy hyi
 rw [ex,ey] at heq
 rw [abs_lt] at gx gy
 linarith
lemma FE:∀(u:ℂ) (l:List ℂ),IsPreconnected (HZ (u :: l))
 | u,[]=>by simp only [HZ];exact isPreconnected_singleton
 | u,v :: l=>by
   simp only [HZ]
   exact IsPreconnected.union v (right_mem_segment ℝ u v) (EV v l)
    (convex_segment u v).isPreconnected (FE v l)
end
end Winding
section Crux
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
def ccr (u v:ℂ):ℝ:=(conj u*v).im
lemma BP (u v:ℂ):ccr u v=u.re*v.im-u.im*v.re:=by
 simp [ccr];ring
lemma IK {x y z:ℂ} (hz:z∈segment ℝ x y):
  ∃s:ℝ,0≤ s∧s≤1∧z=x+(s:ℂ)*(y-x):=by
 rw [segment_eq_image'] at hz
 obtain ⟨s,⟨hs0,hs1⟩,rfl⟩:=hz
 exact ⟨s,hs0,hs1,by simp only [Complex.real_smul]⟩
lemma GI:∀(u:ℂ) (l:List ℂ) (z:ℂ),z∈u :: l→z∈HZ (u :: l)
 | u,[],z,hz=>by simp only [List.mem_singleton] at hz;subst hz;simp [HZ]
 | u,v :: l,z,hz=>by
   rcases List.mem_cons.1 hz with rfl | hz
   ·exact EV _ _
   ·exact Or.inr (GI v l z hz)
lemma EL (u:ℂ) (l:List ℂ):
  (u :: l).getLast (by simp)∈HZ (u :: l):=
 GI u l _ (List.getLast_mem _)
lemma GH {R:ℂ→ℂ→Prop}:∀(u:ℂ) (l:List ℂ),(u :: l).IsChain R→
  ∀z∈HZ (u :: l),(l=[]∧z=u)∨∃x y,R x y∧z∈segment ℝ x y
 | u,[],_,z,hz=>by simp only [HZ,mem_singleton_iff] at hz;exact Or.inl ⟨rfl,hz⟩
 | u,v :: l,hc,z,hz=>by
   rw [List.isChain_cons_cons] at hc
   rcases hz with hz | hz
   ·exact Or.inr ⟨u,v,hc.1,hz⟩
   ·rcases GH v l hc.2 z hz with ⟨rfl,rfl⟩ | h
    ·exact Or.inr ⟨u,z,hc.1,right_mem_segment ℝ u z⟩
    ·exact Or.inr h
lemma F6:∀(u:ℂ) (l:List ℂ),
  (u :: l).IsChain (fun x y=>segment ℝ x y⊆HZ (u :: l))
 | u,[]=>List.isChain_singleton _
 | u,v :: l=>by
   rw [List.isChain_cons_cons]
   refine ⟨fun z hz=>Or.inl hz,?_⟩
   exact (F6 v l).imp fun x y h=>h.trans fun z hz=>Or.inr hz
lemma F4 {α:Type*} {R:α→α→Prop}:∀{l:List α},l.IsChain R→
  l.IsChain (fun x y=>R x y∧x∈l∧y∈l)
 | [],_=>List.isChain_nil
 | [a],_=>List.isChain_singleton a
 | a :: b :: l,h=>by
   rw [List.isChain_cons_cons] at h⊢
   refine ⟨⟨h.1,by simp,by simp⟩,?_⟩
   exact (F4 h.2).imp fun x y hxy=>
    ⟨hxy.1,List.mem_cons_of_mem _ hxy.2.1,List.mem_cons_of_mem _ hxy.2.2⟩
lemma Hb {Y:Finset ℂ} {c g:ℂ} (hY:∀y∈Y,0≤ ccr c (y-g)):
  ∀(u:ℂ) (l:List ℂ),(∀ v∈u :: l,v∈Y)→∀z∈HZ (u :: l),0≤ ccr c (z-g)
 | u,[],hv,z,hz=>by
   simp only [HZ,mem_singleton_iff] at hz;subst hz;exact hY z (hv z (by simp))
 | u,v :: l,hv,z,hz=>by
   rcases hz with hz | hz
   ·obtain ⟨s,hs0,hs1,rfl⟩:=IK hz
    have h1:=hY u (hv u (by simp))
    have h2:=hY v (hv v (by simp))
    have e:ccr c (u+(s:ℂ)*(v-u)-g)=(1-s)*ccr c (u-g)+s*ccr c (v-g):=by
     simp only [BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
     ring
    rw [e];nlinarith
   ·exact Hb hY v l (fun w hw=>hv w (List.mem_cons_of_mem _ hw)) z hz
lemma Hc {Y:Finset ℂ} {c g:ℂ} (hY:∀y∈Y,(conj c*(y-g)).re≤0):
  ∀(u:ℂ) (l:List ℂ),(∀ v∈u :: l,v∈Y)→∀z∈HZ (u :: l),
   (conj c*(z-g)).re≤0
 | u,[],hv,z,hz=>by
   simp only [HZ,mem_singleton_iff] at hz;subst hz;exact hY z (hv z (by simp))
 | u,v :: l,hv,z,hz=>by
   rcases hz with hz | hz
   ·obtain ⟨s,hs0,hs1,rfl⟩:=IK hz
    have h1:=hY u (hv u (by simp))
    have h2:=hY v (hv v (by simp))
    have e:(conj c*(u+(s:ℂ)*(v-u)-g)).re=
      (1-s)*(conj c*(u-g)).re+s*(conj c*(v-g)).re:=by
     simp only [add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,
      add_im,sub_im]
     ring
    rw [e];nlinarith
   ·exact Hc hY v l (fun w hw=>hv w (List.mem_cons_of_mem _ hw)) z hz
lemma Jz (a b z:ℂ):(wc a b z).im=ccr (b-a) (z-a)/normSq (b-a):=by
 simp only [wc,div_im,BP,normSq_apply]
 ring
lemma BS (e B H:ℂ):
  normSq e*ccr B H=(conj e*B).re*ccr e H-ccr e B*(conj e*H).re:=by
 simp only [BP,normSq_apply,mul_re,conj_re,conj_im]
 ring
lemma Cq {c d:ℝ} (hc:0<c):∀ᶠ ε in nhds (0:ℝ),0<c+ε*d:=by
 have hcont:Continuous (fun ε:ℝ=>c+ε*d):=by fun_prop
 have :=hcont.tendsto 0
 simp only [zero_mul,add_zero] at this
 exact this.eventually (lt_mem_nhds hc)
lemma I6 (c g o z:ℂ) (ε:ℝ):
  (conj c*(z+(ε:ℂ)*(z-o)-g)).re=
    (conj c*(z-g)).re+ε*(conj c*(z-o)).re:=by
 simp only [add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,add_im,
  sub_im];ring
lemma BW (c x y z:ℂ):ccr c (z-x)=ccr c (z-y)+ccr c (y-x):=by
 simp only [BP,sub_re,sub_im];ring
lemma BU (c:ℂ):ccr c c=0:=by simp only [BP];ring
lemma BV (c z:ℂ) (t:ℝ):ccr c ((t:ℂ)*z)=t*ccr c z:=by
 simp only [BP,mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma BX (c z:ℂ):ccr z c=-ccr c z:=by simp only [BP];ring
lemma BO {g g' o z:ℂ} {ε:ℝ}
  (hz:z∈segment ℝ (g+(ε:ℂ)*(g-o)) (g'+(ε:ℂ)*(g'-o))):
  ccr (g'-g) (z-g)=-ε*ccr (g'-g) (o-g):=by
 obtain ⟨s,-,-,rfl⟩:=IK hz
 simp only [BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
lemma I5 (z w:ℂ):(z*conj (-w)).re=-(conj w*z).re:=by
 simp only [mul_re,conj_re,conj_im,neg_re,neg_im];ring
lemma I4 (z c:ℂ):(z*conj (I*c)).re=ccr c z:=by
 simp only [BP,mul_re,mul_im,conj_re,conj_im,I_re,I_im];ring
lemma I0 {a o z:ℂ} {ε:ℝ} (hε:0≤ε)
  (hz:z∈segment ℝ (a+(ε:ℂ)*(a-o)) a):
  ∃t:ℝ,0≤t∧t≤ε∧z=a+(t:ℂ)*(a-o):=by
 obtain ⟨s,hs0,hs1,rfl⟩:=IK hz
 refine ⟨(1-s)*ε,by nlinarith,by nlinarith,?_⟩
 push_cast;ring
lemma I1 {a o z:ℂ} {ε:ℝ} (hε:0≤ε)
  (hz:z∈segment ℝ a (a+(ε:ℂ)*(a-o))):
  ∃t:ℝ,0≤t∧t≤ε∧z=a+(t:ℂ)*(a-o):=by
 obtain ⟨s,hs0,hs1,rfl⟩:=IK hz
 refine ⟨s*ε,by nlinarith,by nlinarith,?_⟩
 push_cast;ring
lemma Hz {a o g c:ℂ} {t ε:ℝ} (ht0:0≤t) (htε:t≤ε):
  ccr c (a-g)+ε*(-|ccr c (a-o)|)≤ ccr c (a+(t:ℂ)*(a-o)-g):=by
 have e:ccr c (a+(t:ℂ)*(a-o)-g)=ccr c (a-g)+t*ccr c (a-o):=by
  simp only [BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
 rw [e]
 have h1:=neg_abs_le (ccr c (a-o))
 have h2:=abs_nonneg (ccr c (a-o))
 nlinarith
lemma BQ {e B H:ℂ} (he:e≠0) (hB:ccr e B=0) (hH:ccr e H=0):
  ccr B H=0:=by
 have :=BS e B H
 rw [hB,hH,mul_zero,zero_mul,sub_zero] at this
 exact (mul_eq_zero.1 this).resolve_left (normSq_pos.2 he).ne'
lemma BM (b h p:ℂ):ccr (h-b) (p-b)=ccr (b-p) (h-p):=by
 simp only [BP,sub_re,sub_im];ring
lemma BT (c b x g:ℂ) (s:ℝ):
  ccr c (b+(s:ℂ)*(x-b)-g)=(1-s)*ccr c (b-g)+s*ccr c (x-g):=by
 simp only [BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
set_option maxHeartbeats 1000000 in
theorem H5 (Y:Finset ℂ) {a1 a2 b b' h o:ℂ} {P' Q' L1' L2':List ℂ}
  (hPY:∀z∈a1 :: P',z∈Y) (hPl:(a1 :: P').getLast (by simp)=a2)
  (hQY:∀z∈b :: Q',z∈Y) (hQl:(b :: Q').getLast (by simp)=b')
  (hPQ:Disjoint (HZ (a1 :: P')) (HZ (b :: Q')))
  (hAY:∀z∈(a2 :: L1') ++ (h :: L2'),z∈Y)
  (hnd:((a2 :: L1') ++ (h :: L2')).Nodup)
  (hL1:(a2 :: L1').getLast (by simp)=b) (hL2:(h :: L2').getLast (by simp)=a1)
  (hchain:((a2 :: L1') ++ (h :: L2')).IsChain
    (fun g g'=>(∀ y∈Y,0≤ ccr (g'-g) (y-g))∧0<ccr (g'-g) (o-g)))
  (hstrict:∀g∈(a2 :: L1') ++ (h :: L2'),g≠b→ g≠h→0<ccr (h-b) (g-b))
  {u1 u2 w':ℂ} (hu1:∀y∈Y,y≠a1→(conj u1*(y-a1)).re<0)
  (hu2:∀y∈Y,y≠a2→(conj u2*(y-a2)).re<0)
  (hw':∀y∈Y,y≠b'→(conj w'*(y-b')).re<0)
  (ho:o∈openSegment ℝ a1 a2) (hb':b'∉(a2 :: L1') ++ (h :: L2')):False:=by
 classical
 set A:=(a2 :: L1') ++ (h :: L2') with hA
 have hbA:b∈A:=by
  rw [hA,←hL1];exact List.mem_append_left _ (List.getLast_mem _)
 have hhA:h∈A:=List.mem_append_right _ (by simp)
 have ha1A:a1∈A:=by
  rw [hA,←hL2];exact List.mem_append_right _ (List.getLast_mem _)
 have ha2A:a2∈A:=by simp [hA]
 have hbY:=hAY b hbA
 have hhY:=hAY h hhA
 have ha1P:a1∈HZ (a1 :: P'):=EV _ _
 have ha2P:a2∈HZ (a1 :: P'):=hPl▸EL _ _
 have hbQ:b∈HZ (b :: Q'):=EV _ _
 have hb'Q:b'∈HZ (b :: Q'):=hQl▸EL _ _
 have hba1:b≠a1:=fun e=>hPQ.ne_of_mem ha1P hbQ e.symm
 have hba2:b≠a2:=fun e=>hPQ.ne_of_mem ha2P hbQ e.symm
 have hnd':=List.nodup_append.1 hnd
 have hbL2:b∉h :: L2':=fun hb=>hnd'.2.2 b (by rw [←hL1];exact List.getLast_mem _) b hb rfl
 have hhL1:h∉a2 :: L1':=fun hh=>hnd'.2.2 h hh h (by simp) rfl
 have ha2h:a2≠h:=fun e=>hhL1 (e▸by simp)
 have hjun:(∀ y∈Y,0≤ ccr (h-b) (y-b))∧0<ccr (h-b) (o-b):=by
  have hl:(a2 :: L1').getLast? =some b:=by
   rw [List.getLast?_eq_some_getLast (by simp),hL1]
  exact (List.isChain_append.1 hchain).2.2 b (by simp [hl]) h (by simp)
 set κ:=ccr (h-b) (o-b) with hκ
 have hκ0:0<κ:=hjun.2
 have hbh:b≠h:=by rintro rfl;rw [hκ,sub_self] at hκ0;simp [BP] at hκ0
 set supp:ℂ→ℂ→Prop:=
  fun g g'=>(∀ y∈Y,0≤ ccr (g'-g) (y-g))∧0<ccr (g'-g) (o-g) with hsupp
 have hc1:(a2 :: L1').IsChain supp:=(List.isChain_append.1 hchain).1
 have hc2:(h :: L2').IsChain supp:=(List.isChain_append.1 hchain).2.1
 obtain ⟨α,β,hα,hβ,hαβ,hoe⟩:=ho
 have hoe':o=(α:ℂ)*a1+(β:ℂ)*a2:=by rw [←hoe,Complex.real_smul,Complex.real_smul]
 have hαβ':(α:ℂ)+β=1:=by exact_mod_cast hαβ
 have ha12:a1≠a2:=fun e=>
  hnd'.2.2 a2 (by simp) a1 (by rw [←hL2];exact List.getLast_mem _) e.symm
 have hu1o:0<(conj u1*(a1-o)).re:=by
  have e:a1-o=(β:ℂ)*(a1-a2):=by rw [hoe'];linear_combination -a1*hαβ'
  have :=hu1 a2 (hAY a2 ha2A) ha12.symm
  rw [e]
  have e2:(conj u1*((β:ℂ)*(a1-a2))).re=-β*(conj u1*(a2-a1)).re:=by
   simp only [mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,sub_re,sub_im];ring
  rw [e2];nlinarith
 have hu2o:0<(conj u2*(a2-o)).re:=by
  have e:a2-o=(α:ℂ)*(a2-a1):=by rw [hoe'];linear_combination -a2*hαβ'
  have :=hu2 a1 (hAY a1 ha1A) ha12
  rw [e]
  have e2:(conj u2*((α:ℂ)*(a2-a1))).re=-α*(conj u2*(a1-a2)).re:=by
   simp only [mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,sub_re,sub_im];ring
  rw [e2];nlinarith
 obtain ⟨ε,hε,c1,c2,c3⟩:∃ε:ℝ,0<ε∧
   (∀ g∈A,(conj w'*(g-b')).re+ε*(conj w'*(g-o)).re<0)∧
   0<ccr (h-b) (a2-b)+ε*(-|ccr (h-b) (a2-o)|)∧
   (a1≠h→0<ccr (h-b) (a1-b)+ε*(-|ccr (h-b) (a1-o)|)):=by
  have e1:∀ᶠ ε in nhds (0:ℝ),
    ∀g∈A.toFinset,0< -(conj w'*(g-b')).re+ε*(-(conj w'*(g-o)).re):=by
   refine (Filter.eventually_all_finset _).2 fun g hg=>Cq ?_
   have hgA:=List.mem_toFinset.1 hg
   have :=hw' g (hAY g hgA) (fun e=>hb' (e▸hgA))
   linarith
  have e2:=Cq (d:=-|ccr (h-b) (a2-o)|)
   (hstrict a2 ha2A hba2.symm ha2h)
  have e3:∀ᶠ ε in nhds (0:ℝ),a1≠h→0<ccr (h-b) (a1-b)+ε*(-|ccr (h-b) (a1-o)|):=by
   by_cases ha1h:a1=h
   ·exact Filter.Eventually.of_forall fun _ h'=>absurd ha1h h'
   ·exact (Cq (hstrict a1 ha1A hba1.symm ha1h)).mono fun _ hx _=>hx
  have hall:=(e1.and (e2.and e3)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨ε,⟨h1,h2,h3⟩,hε⟩:=(hall.and self_mem_nhdsWithin).exists
  refine ⟨ε,hε,fun g hg=>?_,h2,h3⟩
  have :=h1 g (List.mem_toFinset.2 hg)
  linarith
 set dil:ℂ→ℂ:=fun z=>z+(ε:ℂ)*(z-o) with hdil
 set R:List ℂ:=L2'.map dil ++ (a1 :: P') ++ (a2 :: L1').map dil with hR
 have hRne:R≠[] :=by simp [hR]
 have hΓl:(dil b :: dil h :: R).getLast (by simp)=dil b:=by
  rw [List.getLast_cons (by simp),List.getLast_cons hRne]
  simp only [hR]
  rw [List.getLast_append_of_ne_nil _ (by simp),List.getLast_map (by simp),hL1]
 set Rel0:ℂ→ℂ→Prop:=fun x y=>
  (∃ g g',supp g g'∧((g∈a2 :: L1'∧g'∈a2 :: L1')∨(g∈h :: L2'∧g'∈h :: L2'))∧
    x=dil g∧y=dil g')∨(x=dil a1∧y=a1)∨
  (segment ℝ x y⊆HZ (a1 :: P')∧x∈Y∧y∈Y)∨(x=a2∧y=dil a2) with hRel0
 have hchR:(dil h :: R).IsChain Rel0:=by
  have hA2:((h :: L2').map dil).IsChain Rel0:=by
   rw [List.isChain_map]
   exact (F4 hc2).imp fun x y hxy=>
    Or.inl ⟨x,y,hxy.1,Or.inr ⟨hxy.2.1,hxy.2.2⟩,rfl,rfl⟩
  have hA1:((a2 :: L1').map dil).IsChain Rel0:=by
   rw [List.isChain_map]
   exact (F4 hc1).imp fun x y hxy=>
    Or.inl ⟨x,y,hxy.1,Or.inl ⟨hxy.2.1,hxy.2.2⟩,rfl,rfl⟩
  have hPc:(a1 :: P').IsChain Rel0:=
   (F4 (F6 a1 P')).imp fun x y hxy=>
     Or.inr (Or.inr (Or.inl ⟨hxy.1,hPY x hxy.2.1,hPY y hxy.2.2⟩))
  have hl2:((h :: L2').map dil).getLast? =some (dil a1):=by
   rw [List.getLast?_map,List.getLast?_eq_some_getLast (by simp),hL2];rfl
  have hlP:(((h :: L2').map dil) ++ (a1 :: P')).getLast? =some a2:=by
   rw [List.getLast?_append_of_ne_nil _ (by simp),List.getLast?_eq_some_getLast (by simp),hPl]
  show (((h :: L2').map dil ++ (a1 :: P')) ++ (a2 :: L1').map dil).IsChain Rel0
  rw [List.isChain_append,List.isChain_append]
  refine ⟨⟨hA2,hPc,?_⟩,hA1,?_⟩
  ·intro x hx y hy
   rw [hl2,Option.mem_some_iff] at hx
   simp only [List.head?_cons,Option.mem_some_iff] at hy
   exact Or.inr (Or.inl ⟨hx.symm,hy.symm⟩)
  ·intro x hx y hy
   rw [hlP,Option.mem_some_iff] at hx
   simp only [List.map_cons,List.head?_cons,Option.mem_some_iff] at hy
   exact Or.inr (Or.inr (Or.inr ⟨hx.symm,hy.symm⟩))
 have hvert:∀v∈dil b :: dil h :: R,(∃ g∈A,v=dil g)∨v∈a1 :: P':=by
  intro v hv
  simp only [hR,List.mem_cons,List.mem_append,List.mem_map] at hv
  rcases hv with rfl | rfl | ((⟨g,hg,rfl⟩ | rfl | hv) | ⟨g,hg,rfl⟩)
  ·exact Or.inl ⟨b,hbA,rfl⟩
  ·exact Or.inl ⟨h,hhA,rfl⟩
  ·exact Or.inl ⟨g,by simp [hA,hg],rfl⟩
  ·exact Or.inr (by simp)
  ·exact Or.inr (List.mem_cons_of_mem _ hv)
  ·refine Or.inl ⟨g,?_,rfl⟩
   rcases hg with rfl | hg
   ·exact ha2A
   ·simp [hA,hg]
 set ms:=(dil b+dil h)/2 with hms
 have hF2:∀g g':ℂ,ccr (g'-g) (ms-g)=(1+ε)*(ccr (g'-g) (b-g)+
   ccr (g'-g) (h-g))/2-ε*ccr (g'-g) (o-g):=by
  intro g g'
  simp only [hms,hdil,BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
   ofReal_im,div_ofNat_re,div_ofNat_im]
  ring
 have hF1:ccr (h-b) (ms-b)=-ε*κ:=by
  rw [hF2,hκ];simp only [BP,sub_re,sub_im];ring
 have hκ':ccr (h-o) (b-o)=-κ:=by
  rw [hκ];simp only [BP,sub_re,sub_im];ring
 have hF3:ccr (h-o) (ms-o)=-((1+ε)*κ/2):=by
  have e:κ=-ccr (h-o) (b-o):=by linarith [hκ']
  rw [e]
  simp only [hms,hdil,BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
   ofReal_im,div_ofNat_re,div_ofNat_im]
  ring
 have hA3:ms∉HZ (dil h :: R):=by
  intro hm
  rcases GH _ _ hchR ms hm with ⟨hR0,-⟩ | ⟨x,y,hxy,hz⟩
  ·exact hRne hR0
  rcases hxy with ⟨g,g',hs,hpart,hx,hy⟩ | ⟨hx,hy⟩ | ⟨hsub,-,-⟩ | ⟨hx,hy⟩<;>
   try rw [hx,hy] at hz
  ·
   have e1:=BO hz
   rw [hF2] at e1
   have hB:=hs.1 b hbY
   have hH:=hs.1 h hhY
   have hB0:ccr (g'-g) (b-g)=0:=by nlinarith
   have hH0:ccr (g'-g) (h-g)=0:=by nlinarith
   have hgg:g'-g≠0:=by
    intro e;have :=hs.2;rw [e] at this;simp [BP] at this
   have hgA:g∈A∧g'∈A:=by
    rcases hpart with ⟨h1,h2⟩ | ⟨h1,h2⟩
    ·exact ⟨List.mem_append_left _ h1,List.mem_append_left _ h2⟩
    ·exact ⟨List.mem_append_right _ h1,List.mem_append_right _ h2⟩
   have key:∀p∈A,p≠b→p≠h→ccr (g'-g) (b-p)=0→
     ccr (g'-g) (h-p)=0→False:=by
    intro p hp hpb hph h1 h2
    have :=hstrict p hp hpb hph
    rw [BM,BQ hgg h1 h2] at this
    exact lt_irrefl _ this
   by_cases hg:g=b∨g=h
   ·by_cases hg':g'=b∨g'=h
    ·have hne:g≠g':=fun e=>hgg (by rw [e,sub_self])
     rcases hg with rfl | rfl<;>rcases hg' with rfl | rfl
     ·exact hne rfl
     ·rcases hpart with ⟨-,h2⟩ | ⟨h1,-⟩
      ·exact hhL1 h2
      ·exact hbL2 h1
     ·rcases hpart with ⟨h1,-⟩ | ⟨-,h2⟩
      ·exact hhL1 h1
      ·exact hbL2 h2
     ·exact hne rfl
    ·push_neg at hg'
     refine key g' hgA.2 hg'.1 hg'.2 ?_ ?_
     ·rw [BW _ _ g,hB0];simp only [BP,sub_re,sub_im];ring
     ·rw [BW _ _ g,hH0];simp only [BP,sub_re,sub_im];ring
   ·push_neg at hg
    exact key g hgA.1 hg.1 hg.2 hB0 hH0
  ·
   obtain ⟨t,ht0,htε,hmz⟩:=I0 hε.le hz
   by_cases ha1h:a1=h
   ·have :ccr (h-o) (ms-o)=0:=by
     rw [hmz,ha1h]
     simp only [BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
     ring
    rw [this] at hF3
    nlinarith
   ·have h1:=Hz (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a1)
    have h2:=c3 ha1h
    rw [←hmz,hF1] at h1
    nlinarith
  ·
   have :=Hb hjun.1 a1 P' hPY ms (hsub hz)
   rw [hF1] at this
   nlinarith
  ·
   obtain ⟨t,ht0,htε,hmz⟩:=I1 hε.le hz
   have :=Hz (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a2)
   rw [←hmz,hF1] at this
   nlinarith
 have hcase:∀z∈HZ (dil b :: dil h :: R),
   (∃ g g',supp g g'∧ccr (g'-g) (z-g)=-ε*ccr (g'-g) (o-g))∨
   (∃ t:ℝ,0≤t∧t≤ε∧z=a1+(t:ℂ)*(a1-o))∨z∈HZ (a1 :: P')∨
   (∃ t:ℝ,0≤t∧t≤ε∧z=a2+(t:ℂ)*(a2-o)):=by
  intro z hz
  rcases hz with hz | hz
  ·exact Or.inl ⟨b,h,hjun,BO hz⟩
  rcases GH _ _ hchR z hz with ⟨hR0,-⟩ | ⟨x,y,hxy,hz⟩
  ·exact absurd hR0 hRne
  rcases hxy with ⟨g,g',hs,-,hx,hy⟩ | ⟨hx,hy⟩ | ⟨hsub,-,-⟩ | ⟨hx,hy⟩
  ·rw [hx,hy] at hz;exact Or.inl ⟨g,g',hs,BO hz⟩
  ·rw [hx,hy] at hz;exact Or.inr (Or.inl (I0 hε.le hz))
  ·exact Or.inr (Or.inr (Or.inl (hsub hz)))
  ·rw [hx,hy] at hz;exact Or.inr (Or.inr (Or.inr (I1 hε.le hz)))
 have hcr0:∀c:ℂ,ccr c (b-b)=0:=fun c=>by simp [BP]
 have hdd:dil h-dil b=((1+ε:ℝ):ℂ)*(h-b):=by
  simp only [hdil];push_cast;ring
 have hdbh:dil b≠dil h:=by
  intro e
  have h0:dil h-dil b=0:=by rw [e,sub_self]
  rw [hdd] at h0
  rcases mul_eq_zero.1 h0 with h0 | h0
  ·norm_cast at h0;linarith
  ·exact hbh (sub_eq_zero.1 h0).symm
 have hdilcr:∀x,ccr (dil h-dil b) (x-dil b)=(1+ε)*(ccr (h-b) (x-b)+ε*κ):=by
  intro x
  rw [hκ]
  simp only [hdil,BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
  ring
 have hnsq:0<normSq (dil h-dil b):=normSq_pos.2 (sub_ne_zero.2 hdbh.symm)
 obtain ⟨r,hr,hjump⟩:=KB hdbh R hA3
 set N:=‖b-ms‖ with hN
 have hN0:0≤N:=norm_nonneg _
 set τ:ℝ:=min (1/2) (r/(2*(N+1))) with hτ
 have hτ0:0<τ:=lt_min (by norm_num) (by positivity)
 have hτ1:τ≤1/2:=min_le_left _ _
 have hτr:τ*N< r:=by
  have h1:τ≤ r/(2*(N+1)):=min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith
 obtain ⟨xin,hxin⟩:∃x:ℂ,x=ms+(τ:ℂ)*(b-ms):=⟨_,rfl⟩
 obtain ⟨xout,hxout⟩:∃x:ℂ,x=ms+((-τ:ℝ):ℂ)*(b-ms):=⟨_,rfl⟩
 have hxin_cr:∀c g,ccr c (xin-g)=(1-τ)*ccr c (ms-g)+τ*ccr c (b-g):=by
  intro c g;rw [hxin,BT]
 have hxout_cr:∀c g,ccr c (xout-g)=(1- -τ)*ccr c (ms-g)+-τ*ccr c (b-g):=by
  intro c g;rw [hxout,BT]
 have hxinb:ccr (h-b) (xin-b)=-((1-τ)*ε*κ):=by
  rw [hxin_cr,hF1,hcr0];ring
 have hxoutb:ccr (h-b) (xout-b)=-((1+τ)*ε*κ):=by
  rw [hxout_cr,hF1,hcr0];ring
 have hdin:dist xin ms< r:=by
  rw [dist_eq_norm,hxin,add_sub_cancel_left,norm_mul,Complex.norm_real,
   Real.norm_of_nonneg hτ0.le]
  exact hτr
 have hdout:dist xout ms< r:=by
  rw [dist_eq_norm,hxout,add_sub_cancel_left,norm_mul,Complex.norm_real,norm_neg,
   Real.norm_of_nonneg hτ0.le]
  exact hτr
 have himin:0<(wc (dil b) (dil h) xin).im:=by
  rw [Jz,hdilcr,hxinb]
  apply div_pos _ hnsq
  rw [show (1+ε)*(-((1-τ)*ε*κ)+ε*κ)=(1+ε)*(τ*ε*κ) by ring]
  positivity
 have himout:(wc (dil b) (dil h) xout).im<0:=by
  rw [Jz,hdilcr,hxoutb]
  apply div_neg_of_neg_of_pos _ hnsq
  rw [show (1+ε)*(-((1+τ)*ε*κ)+ε*κ)=-((1+ε)*(τ*ε*κ)) by ring]
  have :0<(1+ε)*(τ*ε*κ):=by positivity
  linarith
 have hne:=hjump xin xout hdin hdout himin himout
 have hW_out:K7 xout (dil b :: dil h :: R)=0:=by
  refine KA (ω:=I*(h-b)) _ _ hΓl fun v hv=>?_
  rw [I4]
  have e:ccr (h-b) (v-xout)=ccr (h-b) (v-b)-ccr (h-b) (xout-b):=by
   simp only [BP,sub_re,sub_im];ring
  rw [e,hxoutb]
  have hpos:0<(1+τ)*ε*κ:=by positivity
  rcases hvert v hv with ⟨g,hg,rfl⟩ | hv
  ·have hG:=hjun.1 g (hAY g hg)
   have e2:ccr (h-b) (dil g-b)=(1+ε)*ccr (h-b) (g-b)-ε*κ:=by
    rw [hκ]
    simp only [hdil,BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,
     ofReal_im]
    ring
   rw [e2]
   have :0≤(1+ε)*ccr (h-b) (g-b):=by positivity
   have :0<τ*ε*κ:=by positivity
   nlinarith
  ·have :=hjun.1 v (hPY v hv)
   linarith
 have hW_b':K7 b' (dil b :: dil h :: R)=0:=by
  refine KA (ω:=-w') _ _ hΓl fun v hv=>?_
  rw [I5]
  rcases hvert v hv with ⟨g,hg,rfl⟩ | hv
  ·have e:=I6 w' b' o g ε
   have :=c1 g hg
   simp only [hdil]
   linarith
  ·have hvb':v≠b':=fun e=>hPQ.ne_of_mem (GI _ _ _ hv) hb'Q e
   have :=hw' v (hPY v hv) hvb'
   linarith
 have hA1:∀z∈segment ℝ b xin,z∉HZ (dil b :: dil h :: R):=by
  intro z hz hzΓ
  obtain ⟨s,hs0,hs1,hzs⟩:=IK hz
  have hzb:∀c g,ccr c (z-g)=(1-s)*ccr c (b-g)+s*ccr c (xin-g):=by
   intro c g;rw [hzs,BT]
  have hzb':ccr (h-b) (z-b)=-(s*((1-τ)*ε*κ)):=by
   rw [hzb,hxinb,hcr0];ring
  have hle:ccr (h-b) (z-b)≤0:=by
   rw [hzb']
   have :0<(1-τ)*ε*κ:=by
    have :0<1-τ:=by linarith
    positivity
   nlinarith
  rcases hcase z hzΓ with ⟨g,g',hs,he⟩ | ⟨t,ht0,htε,hzt⟩ | hzP | ⟨t,ht0,htε,hzt⟩
  ·have hB:=hs.1 b hbY
   have hH:=hs.1 h hhY
   have hK:=hs.2
   rw [hzb,hxin_cr,hF2] at he
   set B:=ccr (g'-g) (b-g)
   set H:=ccr (g'-g) (h-g)
   set K:=ccr (g'-g) (o-g)
   have h1:0≤(1-s)*B:=mul_nonneg (by linarith) hB
   have h2:0≤ s*(1-τ)*(1+ε)*(B+H):=by
    have :0≤1-τ:=by linarith
    positivity
   have h3:0≤ s*τ*B:=by positivity
   have h4:0<(1-s*(1-τ))*(ε*K):=by
    have :s*(1-τ)≤1*(1-τ):=mul_le_mul_of_nonneg_right hs1 (by linarith)
    have :0<1-s*(1-τ):=by linarith
    positivity
   nlinarith
  ·by_cases ha1h:a1=h
   ·have e0:ccr (h-o) (z-o)=0:=by
     rw [hzt,ha1h]
     simp only [BP,add_re,add_im,sub_re,sub_im,mul_re,mul_im,ofReal_re,ofReal_im]
     ring
    rw [hzb,hxin_cr,hF3,hκ'] at e0
    have q1:0≤(1-s)*(1-τ)*κ:=
     mul_nonneg (mul_nonneg (by linarith) (by linarith)) hκ0.le
    have q2:0≤ s*(1-τ)*(1+ε)*κ:=
     mul_nonneg (mul_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)) hκ0.le
    have q3:0<τ*κ:=mul_pos hτ0 hκ0
    nlinarith
   ·have h1:=Hz (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a1)
    have h2:=c3 ha1h
    rw [←hzt] at h1
    linarith
  ·have hnn:=Hb hjun.1 a1 P' hPY z hzP
   have hs0':s=0:=by
    have :0<(1-τ)*ε*κ:=by
     have :0<1-τ:=by linarith
     positivity
    rw [hzb'] at hnn
    nlinarith
   rw [hzs,hs0'] at hzP
   simp only [ofReal_zero,zero_mul,add_zero] at hzP
   exact hPQ.ne_of_mem hzP hbQ rfl
  ·have h1:=Hz (c:=h-b) (g:=b) (o:=o) ht0 htε (a:=a2)
   rw [←hzt] at h1
   linarith
 have hA2:∀z∈HZ (b :: Q'),z∉HZ (dil b :: dil h :: R):=by
  intro z hzQ hzΓ
  have hzP:z∉HZ (a1 :: P'):=fun hzP=>hPQ.ne_of_mem hzP hzQ rfl
  have hrad:∀(a u:ℂ),a∈HZ (a1 :: P')→(∀ y∈Y,y≠a→(conj u*(y-a)).re<0)→
    0<(conj u*(a-o)).re→∀t:ℝ,0≤t→z=a+(t:ℂ)*(a-o)→False:=by
   intro a u haP hu huo t ht0 hzt
   have hY:∀y∈Y,(conj u*(y-a)).re≤0:=by
    intro y hy
    by_cases hya:y=a
    ·simp [hya]
    ·exact (hu y hy hya).le
   have :=Hc hY b Q' hQY z hzQ
   have e:(conj u*(z-a)).re=t*(conj u*(a-o)).re:=by
    rw [hzt]
    simp only [add_re,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,conj_re,conj_im,
     add_im,sub_im]
    ring
   rw [e] at this
   have ht:t=0:=by nlinarith
   rw [hzt,ht] at hzP
   simp only [ofReal_zero,zero_mul,add_zero] at hzP
   exact hzP haP
  rcases hcase z hzΓ with ⟨g,g',hs,he⟩ | ⟨t,ht0,-,hzt⟩ | hzP' | ⟨t,ht0,-,hzt⟩
  ·have :=Hb hs.1 b Q' hQY z hzQ
   have :0<ε*ccr (g'-g) (o-g):=mul_pos hε hs.2
   linarith
  ·exact hrad a1 u1 ha1P hu1 hu1o t ht0 hzt
  ·exact hzP hzP'
  ·exact hrad a2 u2 ha2P hu2 hu2o t ht0 hzt
 have hW1:=K9 (convex_segment b xin).isPreconnected _ _ hΓl hA1
  (left_mem_segment ℝ b xin) (right_mem_segment ℝ b xin)
 have hW2:=K9 (FE b Q') _ _ hΓl hA2 hbQ hb'Q
 exact hne (by rw [←hW1,hW2,hW_b',hW_out])
end
end Crux
section Arc
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
abbrev AL (Y:Finset ℂ) (z:ℂ):Prop:=z∈extremePoints ℝ (convexHull ℝ (Y:Set ℂ))
lemma AL.mem {Y:Finset ℂ} {z:ℂ} (h:AL Y z):z∈Y:=by
 have :=extremePoints_convexHull_subset h
 exact_mod_cast this
lemma B4 (f:ℂ →L[ℝ] ℝ) (z:ℂ):f z=z.re*f 1+z.im*f I:=by
 have e:z=z.re•(1:ℂ)+z.im•I:=by
  apply Complex.ext<;>simp
 conv_lhs=>rw [e]
 rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
lemma DY {Y:Finset ℂ} {v:ℂ} (hv:AL Y v):
  ∃u:ℂ,∀y∈Y,y≠v→(conj u*(y-v)).re<0:=by
 set t:=convexHull ℝ ((Y:Set ℂ) \ {v})
 have hvt:v∉t:=by
  intro h
  have h1:v∈extremePoints ℝ t:=
   inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono diff_subset) ⟨h,hv⟩
  exact (extremePoints_convexHull_subset h1).2 rfl
 obtain ⟨f,u,hfu,hb⟩:=geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
  ((Y.finite_toSet.diff).isCompact_convexHull ℝ |>.isClosed) hvt
 refine ⟨-⟨f 1,f I⟩,fun y hy hyv=>?_⟩
 have :=hb y (subset_convexHull ℝ _ ⟨hy,hyv⟩)
 rw [B4] at this hfu
 simp only [mul_re,conj_re,conj_im,neg_re,neg_im,sub_re,sub_im]
 nlinarith
lemma D9 {Y:Finset ℂ} {c g y:ℂ} (hy:y∈Y) (hneg:ccr c (y-g)<0):
  ∃v∈Y,AL Y v∧ccr c (v-g)<0:=by
 by_contra hcon
 push_neg at hcon
 set K:={z:ℂ | 0≤ ccr c (z-g)} with hKdef
 have hKc:IsClosed K:=by
  have :Continuous (fun z:ℂ=>ccr c (z-g)):=by
   simp only [BP];fun_prop
  exact isClosed_le continuous_const this
 have hKv:Convex ℝ K:=by
  intro x hx z hz a b ha hb hab
  obtain rfl:b=1-a:=by linarith
  simp only [hKdef,mem_setOf_eq,BP,add_re,add_im,sub_re,sub_im,smul_re,smul_im,
   smul_eq_mul] at hx hz⊢
  have h1:=mul_nonneg ha hx
  have h2:=mul_nonneg hb hz
  nlinarith
 have hsub:extremePoints ℝ (convexHull ℝ (Y:Set ℂ))⊆K:=fun v hv=>
  hcon v (AL.mem hv) hv
 have hcomp:IsCompact (convexHull ℝ (Y:Set ℂ)):=Y.finite_toSet.isCompact_convexHull ℝ
 have hcl:=closure_convexHull_extremePoints hcomp (convex_convexHull ℝ _)
 have hy':y∈convexHull ℝ (Y:Set ℂ):=subset_convexHull ℝ _ (by exact_mod_cast hy)
 rw [←hcl] at hy'
 have hyK:y∈K:=(closure_minimal (convexHull_min hsub hKv) hKc) hy'
 exact absurd hyK (not_le.2 hneg)
lemma Gq {K:Set ℂ} (hK:Convex ℝ K) {x p q r:ℂ} (hp:p∈K) (hq:q∈K)
  (hr:r∈K) {a b c:ℝ} (ha:0<a) (hb:0<b) (hc:0≤ c) (habc:a+b+c=1)
  (hx:x=(a:ℂ)*p+(b:ℂ)*q+(c:ℂ)*r) (hpx:p≠x):
  x∉extremePoints ℝ K:=by
 intro hxe
 have hbc:0<b+c:=by linarith
 have hbc':(b:ℂ)+c≠0:=by exact_mod_cast hbc.ne'
 set w:=((b/(b+c):ℝ):ℂ)*q+((c/(b+c):ℝ):ℂ)*r with hw
 have hwK:w∈K:=by
  have :=hK hq hr (div_nonneg hb.le hbc.le) (div_nonneg hc hbc.le)
   (by field_simp)
  simpa only [hw,Complex.real_smul] using this
 have hseg:x∈openSegment ℝ p w:=by
  refine ⟨a,b+c,ha,hbc,by linarith,?_⟩
  rw [hx,Complex.real_smul,Complex.real_smul,hw]
  push_cast
  field_simp
  ring
 exact hpx ((mem_extremePoints.1 hxe).2 p hp w hwK hseg).1
lemma cramer (e1 e2 w:ℂ):
  (ccr e1 e2:ℂ)*w=(ccr w e2:ℂ)*e1+(ccr e1 w:ℂ)*e2:=by
 apply Complex.ext<;>simp [BP]<;>ring
lemma BR (e B H:ℂ):
  (ccr B H:ℂ)*e+(ccr H e:ℂ)*B+(ccr e B:ℂ)*H=0:=by
 apply Complex.ext<;>simp [BP]<;>ring
lemma JG {Y:Finset ℂ} {o g g':ℂ} (ho:o∈convexHull ℝ (Y:Set ℂ))
  (hg:AL Y g) (hg':AL Y g') (hgg':0<ccr (g-o) (g'-o))
  (hno:∀v∈Y,AL Y v→¬(0<ccr (g-o) (v-o)∧0<ccr (v-o) (g'-o))):
  (∀ y∈Y,0≤ ccr (g'-g) (y-g))∧0<ccr (g'-g) (o-g):=by
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 have hgK:=hg.1
 have hg'K:=hg'.1
 have hκ:ccr (g'-g) (o-g)=ccr (g-o) (g'-o):=by
  simp only [BP,sub_re,sub_im];ring
 have hog':o≠g':=by rintro rfl;rw [sub_self] at hgg';simp [BP] at hgg'
 have hog:o≠g:=by rintro rfl;rw [sub_self] at hgg';simp [BP] at hgg'
 refine ⟨fun y hy=>?_,hκ▸hgg'⟩
 by_contra hneg
 push_neg at hneg
 obtain ⟨v,hvY,hv,hvneg⟩:=D9 hy hneg
 have hvK:=hv.1
 set c:=ccr (g-o) (g'-o) with hc
 set A:=ccr (v-o) (g'-o) with hA
 set B:=ccr (g-o) (v-o) with hB
 have hsum:ccr (g'-g) (v-g)=c-A-B:=by
  rw [hc,hA,hB];simp only [BP,sub_re,sub_im];ring
 have hcr:=cramer (g-o) (g'-o) (v-o)
 rw [←hc,←hA,←hB] at hcr
 by_cases hA0:A≤0
 ·have hB0:0<B:=by linarith
  have key:(B:ℂ)*g'=((B-c+A:ℝ):ℂ)*o+(c:ℂ)*v+((-A:ℝ):ℂ)*g:=by
   push_cast;linear_combination -hcr
  have hB':(B:ℂ)≠0:=by exact_mod_cast hB0.ne'
  refine Gq hK ho hvK hgK (a:=(B-c+A)/B) (b:=c/B) (c:=-A/B)
   (div_pos (by linarith) hB0) (div_pos hgg' hB0) (div_nonneg (by linarith) hB0.le)
   (by field_simp;ring) ?_ ?_ hg'
  ·calc g'=(B:ℂ)⁻¹*((B:ℂ)*g'):=by field_simp
    _=_:=by rw [key];push_cast;ring
  ·exact hog'
 ·push_neg at hA0
  by_cases hB0:B≤0
  ·have key:(A:ℂ)*g=((A-c+B:ℝ):ℂ)*o+(c:ℂ)*v+((-B:ℝ):ℂ)*g':=by
    push_cast;linear_combination -hcr
   have hA':(A:ℂ)≠0:=by exact_mod_cast hA0.ne'
   refine Gq hK ho hvK hg'K (a:=(A-c+B)/A) (b:=c/A) (c:=-B/A)
    (div_pos (by linarith) hA0) (div_pos hgg' hA0) (div_nonneg (by linarith) hA0.le)
    (by field_simp;ring) ?_ ?_ hg
   ·calc g=(A:ℂ)⁻¹*((A:ℂ)*g):=by field_simp
     _=_:=by rw [key];push_cast;ring
   ·exact hog
  ·push_neg at hB0
   exact hno v hvY hv ⟨hB0,hA0⟩
lemma Cg {Y:Finset ℂ} {o b h g:ℂ} (hb:AL Y b) (hh:AL Y h)
  (hg:AL Y g) (hκ:0<ccr (h-b) (o-b)) (hz:ccr (h-b) (g-b)=0):
  g=b∨g=h:=by
 by_contra hne
 push_neg at hne
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 set c:=ccr (b-o) (h-o) with hc
 have hc':c=ccr (h-b) (o-b):=by rw [hc];simp only [BP,sub_re,sub_im];ring
 have hc0:0<c:=hc'▸hκ
 set A:=ccr (g-o) (h-o) with hA
 set B:=ccr (b-o) (g-o) with hB
 have hsum:c-A-B=0:=by
  rw [←hz,hc,hA,hB];simp only [BP,sub_re,sub_im];ring
 have hcr:=cramer (b-o) (h-o) (g-o)
 rw [←hc,←hA,←hB] at hcr
 by_cases hA0:0<A
 ·by_cases hB0:0<B
  ·have key:(c:ℂ)*g=(A:ℂ)*b+(B:ℂ)*h:=by
    have :(c:ℂ)-A-B=0:=by exact_mod_cast hsum
    linear_combination hcr+o*this
   have hc'':(c:ℂ)≠0:=by exact_mod_cast hc0.ne'
   refine Gq hK hb.1 hh.1 hh.1 (a:=A/c) (b:=B/c) (c:=0)
    (div_pos hA0 hc0) (div_pos hB0 hc0) le_rfl (by field_simp;linarith) ?_ hne.1.symm hg
   calc g=(c:ℂ)⁻¹*((c:ℂ)*g):=by field_simp
    _=_:=by rw [key];push_cast;ring
  ·push_neg at hB0
   have hA1:0<A-c:=by
    rcases hB0.lt_or_eq with h1 | h1
    ·linarith
    ·exfalso
     have :(A:ℂ)*(b-g)=0:=by
      have e1:(c:ℂ)=A:=by exact_mod_cast (by linarith:c=A)
      have e2:(B:ℂ)=0:=by exact_mod_cast h1
      linear_combination -hcr+(g-o)*e1-(h-o)*e2
     rcases mul_eq_zero.1 this with h2 | h2
     ·exact hA0.ne' (by exact_mod_cast h2)
     ·exact hne.1 (sub_eq_zero.1 h2).symm
   have key:(A:ℂ)*b=(c:ℂ)*g+((-B:ℝ):ℂ)*h:=by
    have :(c:ℂ)-A-B=0:=by exact_mod_cast hsum
    push_cast;linear_combination -hcr-o*this
   refine Gq hK hg.1 hh.1 hh.1 (a:=c/A) (b:=-B/A) (c:=0)
    (div_pos hc0 hA0) (div_pos (by linarith) hA0) le_rfl (by field_simp;linarith) ?_
    hne.1 hb
   have hA':(A:ℂ)≠0:=by exact_mod_cast hA0.ne'
   calc b=(A:ℂ)⁻¹*((A:ℂ)*b):=by field_simp
    _=_:=by rw [key];push_cast;ring
 ·push_neg at hA0
  have hB0:0<B:=by linarith
  have hB1:0<B-c:=by
   rcases hA0.lt_or_eq with h1 | h1
   ·linarith
   ·exfalso
    have :(B:ℂ)*(h-g)=0:=by
     have e1:(c:ℂ)=B:=by exact_mod_cast (by linarith:c=B)
     have e2:(A:ℂ)=0:=by exact_mod_cast h1
     linear_combination -hcr+(g-o)*e1-(b-o)*e2
    rcases mul_eq_zero.1 this with h2 | h2
    ·exact hB0.ne' (by exact_mod_cast h2)
    ·exact hne.2 (sub_eq_zero.1 h2).symm
  have key:(B:ℂ)*h=(c:ℂ)*g+((-A:ℝ):ℂ)*b:=by
   have :(c:ℂ)-A-B=0:=by exact_mod_cast hsum
   push_cast;linear_combination -hcr-o*this
  refine Gq hK hg.1 hb.1 hb.1 (a:=c/B) (b:=-A/B) (c:=0)
   (div_pos hc0 hB0) (div_pos (by linarith) hB0) le_rfl (by field_simp;linarith) ?_
   hne.2 hh
  have hB':(B:ℂ)≠0:=by exact_mod_cast hB0.ne'
  calc h=(B:ℂ)⁻¹*((B:ℂ)*h):=by field_simp
   _=_:=by rw [key];push_cast;ring
lemma F5 {α:Type*} (f:α→ℝ):∀l:List α,l.Pairwise (fun x y=>f x<f y)→
  l.IsChain (fun x y=>f x<f y∧∀v∈l,f v≤f x∨f y≤f v)
 | [],_=>List.isChain_nil
 | [a],_=>List.isChain_singleton a
 | x :: y :: l,hp=>by
   rw [List.isChain_cons_cons]
   have hp':=List.pairwise_cons.1 hp
   refine ⟨⟨hp'.1 y (by simp),fun v hv=>?_⟩,?_⟩
   ·rcases List.mem_cons.1 hv with rfl | hv
    ·exact Or.inl le_rfl
    rcases List.mem_cons.1 hv with rfl | hv
    ·exact Or.inr le_rfl
    ·exact Or.inr (List.pairwise_cons.1 hp'.2 |>.1 v hv).le
   ·refine (F4 (F5 f (y :: l) hp'.2)).imp fun a b hab=>⟨hab.1.1,?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    ·exact Or.inl (hp'.1 a hab.2.1).le
    ·exact hab.1.2 v hv
lemma B9 {e B H W:ℂ} (hB:0<ccr e B) (hH:0<ccr e H) (hBH:0<ccr B H)
  (h1:0<ccr B W) (h2:0<ccr W H):0<ccr e W:=by
 have key:ccr B H*ccr e W=ccr W H*ccr e B+ccr B W*ccr e H:=by
  simp only [BP];ring
 have :0<ccr B H*ccr e W:=by rw [key];positivity
 exact pos_of_mul_pos_right this hBH.le
lemma H9 {e B H:ℂ} (hB:0<ccr e B) (hH:0<ccr e H):
  -(conj e*B).re/ccr e B< -(conj e*H).re/ccr e H↔0<ccr B H:=by
 rw [div_lt_div_iff₀ hB hH]
 have hl:=BS e B H
 have he:0<normSq e:=by
  rw [normSq_pos];rintro rfl;simp [BP] at hB
 constructor
 ·intro hlt
  have :0<normSq e*ccr B H:=by rw [hl];linarith
  exact pos_of_mul_pos_right this he.le
 ·intro h
  have :0<normSq e*ccr B H:=mul_pos he h
  rw [hl] at this
  linarith
lemma Ch {Y:Finset ℂ} {o e x y:ℂ} (hoH:o∈convexHull ℝ (Y:Set ℂ))
  (hxe:AL Y x) (hye:AL Y y) (hs:0<ccr e (x-o)) (ht:0<ccr e (y-o))
  (h0:ccr (x-o) (y-o)=0):x=y:=by
 have hox:o≠x:=by rintro rfl;rw [sub_self] at hs;simp [BP] at hs
 have hoy:o≠y:=by rintro rfl;rw [sub_self] at ht;simp [BP] at ht
 set s:=ccr e (x-o)
 set t:=ccr e (y-o)
 have hj:=BR e (x-o) (y-o)
 rw [h0] at hj
 have hj':(t:ℂ)*(x-o)=(s:ℂ)*(y-o):=by
  have :ccr (y-o) e=-t:=by rw [BX]
  rw [this] at hj;push_cast at hj;linear_combination -hj
 have hK:=convex_convexHull ℝ (Y:Set ℂ)
 rcases lt_trichotomy s t with hst | hst | hst
 ·exfalso
  refine Gq hK hoH hye.1 hye.1 (a:=1-s/t) (b:=s/t) (c:=0)
   (by rw [sub_pos,div_lt_one ht];exact hst) (div_pos hs ht) le_rfl (by ring) ?_ hox hxe
  have ht':(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  calc x=(t:ℂ)⁻¹*((t:ℂ)*(x-o))+o:=by field_simp;ring
   _=_:=by rw [hj'];push_cast;field_simp;ring
 ·rw [hst] at hj'
  have ht':(t:ℂ)≠0:=by exact_mod_cast ht.ne'
  have :=mul_left_cancel₀ ht' hj'
  exact sub_left_injective this
 ·exfalso
  refine Gq hK hoH hxe.1 hxe.1 (a:=1-t/s) (b:=t/s) (c:=0)
   (by rw [sub_pos,div_lt_one hs];exact hst) (div_pos ht hs) le_rfl (by ring) ?_ hoy hye
  have hs':(s:ℂ)≠0:=by exact_mod_cast hs.ne'
  calc y=(s:ℂ)⁻¹*((s:ℂ)*(y-o))+o:=by field_simp;ring
   _=_:=by rw [←hj'];push_cast;field_simp;ring
theorem Cx (Y:Finset ℂ) {a1 a2 b o:ℂ} (ha1:AL Y a1) (ha2:AL Y a2)
  (hb:AL Y b) (ho:o∈openSegment ℝ a1 a2) (hbp:0<ccr (a2-o) (b-o)):
  ∃h:ℂ,∃L1' L2':List ℂ,
   (∀ z∈(a2 :: L1') ++ (h :: L2'),z∈Y)∧((a2 :: L1') ++ (h :: L2')).Nodup∧
   (a2 :: L1').getLast (by simp)=b∧(h :: L2').getLast (by simp)=a1∧
   ((a2 :: L1') ++ (h :: L2')).IsChain
     (fun g g'=>(∀ y∈Y,0≤ ccr (g'-g) (y-g))∧0<ccr (g'-g) (o-g))∧
   (∀ g∈(a2 :: L1') ++ (h :: L2'),g≠b→ g≠h→0<ccr (h-b) (g-b))∧
   (∀ g∈(a2 :: L1') ++ (h :: L2'),g=a1∨g=a2∨0<ccr (a2-o) (g-o)):=by
 classical
 have hoH:o∈convexHull ℝ (Y:Set ℂ):=
  (convex_convexHull ℝ _).openSegment_subset ha1.1 ha2.1 ho
 obtain ⟨α,β,hα,hβ,hαβ,hoe⟩:=ho
 have hoe':o=(α:ℂ)*a1+(β:ℂ)*a2:=by
  rw [←hoe,Complex.real_smul,Complex.real_smul]
 have hαβ':(α:ℂ)+β=1:=by exact_mod_cast hαβ
 set e:=a2-o with he
 have hαe:(α:ℂ)*(a1-o)=-((β:ℂ)*e):=by
  rw [he,hoe'];linear_combination (-((α:ℂ)*a1+(β:ℂ)*a2))*hαβ'
 have hcra1:∀z,α*ccr z (a1-o)=β*ccr e z:=by
  intro z
  rw [←BV,hαe]
  simp only [BP,neg_re,neg_im,mul_re,mul_im,ofReal_re,ofReal_im];ring
 have hea1:ccr e (a1-o)=0:=by
  have :=hcra1 e
  rw [BU] at this
  have h0:α*ccr e (a1-o)=0:=by rw [this,mul_zero]
  exact (mul_eq_zero.1 h0).resolve_left hα.ne'
 have hea2:ccr e (a2-o)=0:=BU e
 have ha12:a1≠a2:=by
  rintro rfl
  have :e=0:=by
   have h1:(α:ℂ)*e=-((β:ℂ)*e):=hαe
   have h2:((α:ℂ)+β)*e=0:=by linear_combination h1
   rwa [hαβ',one_mul] at h2
  rw [this] at hbp;simp [BP] at hbp
 set φ:ℂ→ℝ:=fun z=>-(conj e*(z-o)).re/ccr e (z-o) with hφ
 set V:=Y.filter (fun z=>AL Y z∧0<ccr e (z-o)) with hVdef
 have hV:∀z,z∈V↔z∈Y∧AL Y z∧0<ccr e (z-o):=fun z=>by
  rw [hVdef,Finset.mem_filter]
 have hbV:b∈V:=(hV b).2 ⟨hb.mem,hb,hbp⟩
 have hφlt:∀x∈V,∀y∈V,φ x<φ y↔0<ccr (x-o) (y-o):=fun x hx y hy=>
  H9 ((hV x).1 hx).2.2 ((hV y).1 hy).2.2
 have hinj:∀x∈V,∀y∈V,ccr (x-o) (y-o)=0→x=y:=fun x hx y hy h0=>
  Ch hoH ((hV x).1 hx).2.1 ((hV y).1 hy).2.1 ((hV x).1 hx).2.2
   ((hV y).1 hy).2.2 h0
 set l:=V.toList.mergeSort (fun x y=>decide (φ x≤φ y)) with hl
 have hlmem:∀z,z∈l↔z∈V:=fun z=>by
  rw [(List.mergeSort_perm _ _).mem_iff,Finset.mem_toList]
 have hlnd:l.Nodup:=(List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList V)
 have hlsort:l.Pairwise (fun x y=>φ x<φ y):=by
  have hp:=List.pairwise_mergeSort (le:=fun x y=>decide (φ x≤φ y))
   (fun a b c hab hbc=>by simp only [decide_eq_true_eq] at *;linarith)
   (fun a b=>by simp only [Bool.or_eq_true,decide_eq_true_eq];exact le_total _ _) V.toList
  refine (hp.and hlnd).imp_of_mem fun {x y} hx hy hxy=>?_
  simp only [decide_eq_true_eq] at hxy
  rcases hxy.1.lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso
   have hx':=(hlmem x).1 hx
   have hy':=(hlmem y).1 hy
   apply hxy.2
   apply hinj x hx' y hy'
   have hl1:=BS e (x-o) (y-o)
   have hφx:φ x=-(conj e*(x-o)).re/ccr e (x-o):=rfl
   have hφy:φ y=-(conj e*(y-o)).re/ccr e (y-o):=rfl
   rw [hφx,hφy,div_eq_div_iff ((hV x).1 hx').2.2.ne' ((hV y).1 hy').2.2.ne'] at h1
   have he0:0<normSq e:=by
    rw [normSq_pos];rintro h0;rw [h0] at hbp;simp [BP] at hbp
   have :normSq e*ccr (x-o) (y-o)=0:=by rw [hl1];linarith
   exact (mul_eq_zero.1 this).resolve_left he0.ne'
 have hlne:l≠[] :=fun h0=>by
  have :=(hlmem b).2 hbV
  rw [h0] at this;simp at this
 set Rel:ℂ→ℂ→Prop:=fun g g'=>AL Y g∧AL Y g'∧0<ccr (g-o) (g'-o)∧
  ∀v∈Y,AL Y v→¬(0<ccr (g-o) (v-o)∧0<ccr (v-o) (g'-o)) with hRel
 have hVpos:∀x∈V,0<ccr e (x-o):=fun x hx=>((hV x).1 hx).2.2
 have hVhv:∀x∈V,AL Y x:=fun x hx=>((hV x).1 hx).2.1
 have hchl:l.IsChain Rel:=by
  refine (F4 (F5 φ l hlsort)).imp fun x y hxy=>?_
  obtain ⟨⟨hlt,hgap⟩,hx,hy⟩:=hxy
  have hx':=(hlmem x).1 hx
  have hy':=(hlmem y).1 hy
  have hcxy:=(hφlt x hx' y hy').1 hlt
  refine ⟨hVhv x hx',hVhv y hy',hcxy,fun v hvY hv ⟨h1,h2⟩=>?_⟩
  have hvV:v∈V:=(hV v).2 ⟨hvY,hv,B9 (hVpos x hx') (hVpos y hy') hcxy h1 h2⟩
  have :=hgap v ((hlmem v).2 hvV)
  have c1:=(hφlt x hx' v hvV).2 h1
  have c2:=(hφlt v hvV y hy').2 h2
  rcases this with h | h<;>linarith
 obtain ⟨hd,t,hlht⟩:=List.exists_cons_of_ne_nil hlne
 have hfirst:Rel a2 hd:=by
  have hdl:hd∈l:=by rw [hlht];simp
  have hd':=(hlmem hd).1 hdl
  refine ⟨ha2,hVhv hd hd',hVpos hd hd',fun v hvY hv ⟨h1,h2⟩=>?_⟩
  have hvV:v∈V:=(hV v).2 ⟨hvY,hv,h1⟩
  have hvl:=(hlmem v).2 hvV
  rw [hlht] at hvl
  rcases List.mem_cons.1 hvl with rfl | hvt
  ·rw [BU] at h2;exact lt_irrefl _ h2
  ·have hs':=hlsort
   rw [hlht] at hs'
   have c1:=(List.pairwise_cons.1 hs').1 v hvt
   have c2:=(hφlt v hvV hd hd').2 h2
   linarith
 have hpos1:∀z,0<ccr e (z-o)↔0<ccr (z-o) (a1-o):=by
  intro z
  have hz:=hcra1 (z-o)
  constructor
  ·intro h
   have :0<α*ccr (z-o) (a1-o):=by rw [hz];positivity
   exact pos_of_mul_pos_right this hα.le
  ·intro h
   have :0<β*ccr e (z-o):=by rw [←hz];positivity
   exact pos_of_mul_pos_right this hβ.le
 have hlast:Rel (l.getLast hlne) a1:=by
  have hltl:l.getLast hlne∈l:=List.getLast_mem hlne
  have hlt':=(hlmem _).1 hltl
  refine ⟨hVhv _ hlt',ha1,(hpos1 _).1 (hVpos _ hlt'),fun v hvY hv ⟨h1,h2⟩=>?_⟩
  have hvV:v∈V:=(hV v).2 ⟨hvY,hv,(hpos1 v).2 h2⟩
  have hvl:=(hlmem v).2 hvV
  have hsplit:=List.dropLast_append_getLast hlne
  have hs':=hlsort
  rw [←hsplit] at hvl hs'
  rcases List.mem_append.1 hvl with hvd | hvd
  ·have c1:=(List.pairwise_append.1 hs').2.2 v hvd (l.getLast hlne) (by simp)
   have c2:=(hφlt _ hlt' v hvV).2 h1
   linarith
  ·simp only [List.mem_singleton] at hvd
   rw [hvd,BU] at h1;exact lt_irrefl _ h1
 have hchA:(a2 :: (l ++ [a1])).IsChain Rel:=by
  rw [←List.cons_append,List.isChain_append]
  refine ⟨?_,List.isChain_singleton _,?_⟩
  ·rw [List.isChain_cons]
   refine ⟨fun y hy=>?_,hchl⟩
   rw [hlht] at hy
   simp only [List.head?_cons,Option.mem_some_iff] at hy
   exact hy▸hfirst
  ·intro x hx y hy
   rw [List.getLast?_eq_some_getLast (by simp),List.getLast_cons hlne,
    Option.mem_some_iff] at hx
   simp only [List.head?_cons,Option.mem_some_iff] at hy
   rw [←hx,←hy];exact hlast
 have hA0mem:∀g∈a2 :: (l ++ [a1]),g=a1∨g=a2∨g∈V:=by
  intro g hg
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hg
  rcases hg with hg | hg | hg
  ·exact Or.inr (Or.inl hg)
  ·exact Or.inr (Or.inr ((hlmem g).1 hg))
  ·exact Or.inl hg
 have hndA:(a2 :: (l ++ [a1])).Nodup:=by
  rw [List.nodup_cons,List.nodup_append]
  refine ⟨?_,hlnd,List.nodup_singleton _,?_⟩
  ·intro hm
   rcases List.mem_append.1 hm with hm | hm
   ·have :=hVpos a2 ((hlmem a2).1 hm);rw [hea2] at this;exact lt_irrefl _ this
   ·simp only [List.mem_singleton] at hm;exact ha12 hm.symm
  ·intro x hx y hy hxy
   simp only [List.mem_singleton] at hy
   rw [hxy,hy] at hx
   have :=hVpos a1 ((hlmem a1).1 hx);rw [hea1] at this;exact lt_irrefl _ this
 obtain ⟨s,t',hst⟩:=List.append_of_mem ((hlmem b).2 hbV)
 have hne':t' ++ [a1]≠[] :=by simp
 obtain ⟨h,L2',hL2⟩:=List.exists_cons_of_ne_nil hne'
 have hA0:(a2 :: (s ++ [b])) ++ (h :: L2')=a2 :: (l ++ [a1]):=by
  rw [←hL2,hst];simp
 have hbh:Rel b h:=by
  have :=hchA
  rw [←hA0,List.isChain_append] at this
  refine this.2.2 b ?_ h (by simp)
  rw [←List.cons_append,List.getLast?_append_of_ne_nil _ (by simp)];simp
 have hsbh:=JG hoH hbh.1 hbh.2.1 hbh.2.2.1 hbh.2.2.2
 refine ⟨h,s ++ [b],L2',?_,?_,?_,?_,?_,?_,?_⟩
 ·rw [hA0]
  intro z hz
  rcases hA0mem z hz with rfl | rfl | hz
  exacts [ha1.mem,ha2.mem,((hV z).1 hz).1]
 ·rw [hA0];exact hndA
 ·simp
 ·have h1:(h :: L2').getLast? =some a1:=by rw [←hL2];simp
  rw [List.getLast?_eq_some_getLast (by simp)] at h1
  exact Option.some_injective _ h1
 ·rw [hA0]
  exact hchA.imp fun {g g'} hr=>JG hoH hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
 ·intro g hg hgb hgh
  rw [hA0] at hg
  have hgHV:AL Y g:=by
   rcases hA0mem g hg with rfl | rfl | hg
   exacts [ha1,ha2,hVhv g hg]
  rcases (hsbh.1 g hgHV.mem).lt_or_eq with h1 | h1
  ·exact h1
  ·exfalso
   rcases Cg hbh.1 hbh.2.1 hgHV hsbh.2 h1.symm with h2 | h2
   exacts [hgb h2,hgh h2]
 ·rw [hA0]
  intro g hg
  rcases hA0mem g hg with rfl | rfl | hg
  exacts [Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr (hVpos g hg))]
lemma BN {a1 a2 o:ℂ} (ho:o∈openSegment ℝ a1 a2):ccr (a2-o) (a1-o)=0:=by
 obtain ⟨α,β,-,-,hαβ,hoe⟩:=ho
 rw [←hoe,Complex.real_smul,Complex.real_smul]
 have hb:β=1-α:=by linarith
 subst hb
 simp only [BP,sub_re,sub_im,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im]
 ring
theorem JY (Y:Finset ℂ) (hsep:∀x∈Y,∀y∈Y,x≠y→1≤dist x y)
  {a1 a2 b b' o:ℂ} (ha1:AL Y a1) (ha2:AL Y a2) (hb:AL Y b) (hb'h:AL Y b')
  (ho:o∈openSegment ℝ a1 a2)
  (hbp:0<ccr (a2-o) (b-o)) (hb'n:ccr (a2-o) (b'-o)<0)
  {P' Q':List ℂ} (hPY:∀z∈a1 :: P',z∈Y) (hPl:(a1 :: P').getLast (by simp)=a2)
  (hQY:∀z∈b :: Q',z∈Y) (hQl:(b :: Q').getLast (by simp)=b')
  (hPc:(a1 :: P').IsChain (fun x y=>dist x y=1))
  (hQc:(b :: Q').IsChain (fun x y=>dist x y=1))
  (hdisj:∀x∈a1 :: P',∀y∈b :: Q',x≠y):False:=by
 obtain ⟨h,L1',L2',hAY,hnd,hL1,hL2,hchain,hstrict,hside⟩:=
  Cx Y ha1 ha2 hb ho hbp
 obtain ⟨u1,hu1⟩:=DY ha1
 obtain ⟨u2,hu2⟩:=DY ha2
 obtain ⟨w',hw'⟩:=DY hb'h
 have hchord:=BN ho
 refine H5 Y hPY hPl hQY hQl ?_ hAY hnd hL1 hL2 hchain hstrict hu1 hu2 hw' ho ?_
 ·have hP':P'≠[] :=by
   rintro rfl
   simp only [List.getLast_singleton] at hPl
   subst hPl
   rw [openSegment_same,mem_singleton_iff] at ho
   subst ho
   rw [sub_self] at hbp;simp [BP] at hbp
  have hQ':Q'≠[] :=by
   rintro rfl
   simp only [List.getLast_singleton] at hQl
   subst hQl
   linarith
  rw [Set.disjoint_left]
  intro z hzP hzQ
  rcases GH _ _ (F4 hPc) z hzP with
   ⟨hn,-⟩ | ⟨x,y,⟨hxy,hx,hy⟩,hz1⟩
  ·exact hP' hn
  rcases GH _ _ (F4 hQc) z hzQ with
   ⟨hn,-⟩ | ⟨x',y',⟨hxy',hx',hy'⟩,hz2⟩
  ·exact hQ' hn
  exact IJ hsep (hPY x hx) (hPY y hy) (hQY x' hx') (hQY y' hy') hxy hxy'
   (hdisj x hx x' hx') (hdisj x hx y' hy') (hdisj y hy x' hx') (hdisj y hy y' hy') hz1 hz2
 ·intro hm
  rcases hside b' hm with h1 | h1 | h1
  ·rw [h1,hchord] at hb'n;exact lt_irrefl _ hb'n
  ·rw [h1,BU] at hb'n;exact lt_irrefl _ hb'n
  ·linarith
end
end Arc
section ContactRelease
open scoped Real ComplexConjugate
open Complex Set Metric
noncomputable section
lemma Gr {K:Set ℂ} (hK:Convex ℝ K) {x p q r:ℂ} (hp:p∈K) (hq:q∈K)
  (hr:r∈K) {a b c:ℝ} (ha:0<a) (hb:0≤b) (hc:0≤ c) (hbc:0<b+c)
  (habc:a+b+c=1) (hx:x=(a:ℂ)*p+(b:ℂ)*q+(c:ℂ)*r) (hpx:p≠x):
  x∉extremePoints ℝ K:=by
 rcases hb.lt_or_eq with hb | hb
 ·exact Gq hK hp hq hr ha hb hc habc hx hpx
 ·subst hb
  refine Gq hK hp hr hq ha (by linarith) le_rfl (by linarith) ?_ hpx
  rw [hx];push_cast;ring
theorem DO (Y : Finset ℂ) (hsep : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → 1 ≤ dist x y)
  (R : ℂ → ℂ → Prop) (hRr : ∀ x, R x x) (hRs : ∀ x y, R x y → R y x)
  (hRt : ∀ x y z, R x y → R y z → R x z)
  (hpath : ∀ x ∈ Y, ∀ y ∈ Y, R x y → ∃ P' : List ℂ, (∀ z ∈ x :: P', z ∈ Y ∧ R x z) ∧
    (x :: P').getLast (by simp) = y ∧ (x :: P').IsChain (fun a b => dist a b = 1))
  (hdis : ∃ x ∈ Y, ∃ y ∈ Y, ¬ R x y) :
  ∃ S : Finset ℂ, S ⊆ Y ∧ (∀ p ∈ S, ∀ q ∈ Y, R p q → q ∈ S) ∧ S.Nonempty ∧
    (∃ q ∈ Y, q ∉ S) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ p ∈ S, ∀ q ∈ Y, q ∉ S → AL Y p → AL Y q → (conj (p - q) * c).re < 0 := by
 classical
 obtain ⟨x, hx, y, hy, hxy⟩ := hdis
 by_cases hI : ∃ x0 ∈ Y, ∀ p ∈ Y, ∀ p' ∈ Y, R x0 p → R x0 p' → AL Y p → AL Y p' → p = p'
 ·
  obtain ⟨x0, hx0, huniq⟩ := hI
  have hmiss : ∃ q ∈ Y, ¬ R x0 q := by
   by_cases h1 : R x0 x
   ·exact ⟨y, hy, fun h2 => hxy (hRt _ _ _ (hRs _ _ h1) h2)⟩
   ·exact ⟨x, hx, h1⟩
  obtain ⟨q0, hq0, hq0n⟩ := hmiss
  have hS : ∀ z, z ∈ Y.filter (R x0) ↔ z ∈ Y ∧ R x0 z := fun z => Finset.mem_filter
  refine ⟨Y.filter (R x0), Finset.filter_subset _ _, fun p hp q hq hpq =>
   (hS q).2 ⟨hq, hRt _ _ _ ((hS p).1 hp).2 hpq⟩, ⟨x0, (hS x0).2 ⟨hx0, hRr x0⟩⟩,
   ⟨q0, hq0, fun h => hq0n ((hS q0).1 h).2⟩, ?_⟩
  by_cases hT : ∃ t ∈ Y.filter (R x0), AL Y t
  ·obtain ⟨t, htS, htH⟩ := hT
   obtain ⟨u, hu⟩ := DY htH
   have hq0t : q0 ≠ t := fun h => hq0n (h ▸ ((hS t).1 htS).2)
   refine ⟨-u, fun hu0 => ?_, fun p hp q hq hqS hpH hqH => ?_⟩
   ·rw [neg_eq_zero] at hu0
    have := hu q0 hq0 hq0t
    rw [hu0] at this; simp at this
   ·have hpt : p = t := huniq p ((hS p).1 hp).1 t ((hS t).1 htS).1 ((hS p).1 hp).2
     ((hS t).1 htS).2 hpH htH
    subst hpt
    have := hu q hq (fun h => hqS (h ▸ hp))
    have e : (conj (p - q) * -u).re = (conj u * (q - p)).re := by
     simp only [mul_re, conj_re, conj_im, neg_re, neg_im, sub_re, sub_im]; ring
    rw [e]; exact this
  ·push_neg at hT
   exact ⟨1, one_ne_zero, fun p hp q hq hqS hpH hqH => absurd hpH (hT p hp)⟩
 push_neg at hI
 obtain ⟨t, htY, -, -, hyt, -, htH, -, -⟩ := hI y hy
 have hxt : ¬ R x t := fun h => hxy (hRt _ _ _ h (hRs _ _ hyt))
 obtain ⟨u, hu⟩ := DY htH
 set e := I * u with he
 have hepos : ∀ z ∈ Y, z ≠ t → 0 < ccr e (z - t) := by
  intro z hz hzt
  have := hu z hz hzt
  have e1 : ccr e (z - t) = -(conj u * (z - t)).re := by
   rw [he]; simp only [BP, mul_re, mul_im, I_re, I_im, conj_re, conj_im, sub_re, sub_im]
   ring
  rw [e1]; linarith
 set ψ : ℂ → ℝ := fun z => -(conj e * (z - t)).re / ccr e (z - t) with hψdef
 set K := Y.filter (fun z => R x z ∧ AL Y z) with hKdef
 have hK : ∀ z, z ∈ K ↔ z ∈ Y ∧ R x z ∧ AL Y z := fun z => by rw [hKdef, Finset.mem_filter]
 have hKt : ∀ z ∈ K, z ≠ t := fun z hz h => hxt (h ▸ ((hK z).1 hz).2.1)
 have hKpos : ∀ z ∈ K, 0 < ccr e (z - t) := fun z hz => hepos z ((hK z).1 hz).1 (hKt z hz)
 obtain ⟨p1, hp1Y, p2, hp2Y, hxp1, hxp2, hp1H, hp2H, hp12⟩ := hI x hx
 have hp1K : p1 ∈ K := (hK p1).2 ⟨hp1Y, hxp1, hp1H⟩
 have hp2K : p2 ∈ K := (hK p2).2 ⟨hp2Y, hxp2, hp2H⟩
 obtain ⟨a1, ha1K, hmax⟩ := K.exists_max_image ψ ⟨p1, hp1K⟩
 obtain ⟨a2, ha2K, hmin⟩ := K.exists_min_image ψ ⟨p1, hp1K⟩
 have hψ : ∀ z ∈ K, ∀ w ∈ K, ψ z < ψ w ↔ 0 < ccr (z - t) (w - t) := fun z hz w hw =>
  H9 (hKpos z hz) (hKpos w hw)
 have htH' : t ∈ convexHull ℝ (Y : Set ℂ) := htH.1
 obtain ⟨ha1Y, ha1R, ha1H⟩ := (hK a1).1 ha1K
 obtain ⟨ha2Y, ha2R, ha2H⟩ := (hK a2).1 ha2K
 have hc0 : 0 < ccr (a2 - t) (a1 - t) := by
  rcases (hmin a1 ha1K).lt_or_eq with h | h
  ·exact (hψ a2 ha2K a1 ha1K).1 h
  ·exfalso
   have e1 : ψ p1 = ψ p2 := by
    have := hmax p1 hp1K; have := hmin p1 hp1K
    have := hmax p2 hp2K; have := hmin p2 hp2K
    linarith
   have h1 : ¬ 0 < ccr (p1 - t) (p2 - t) := fun h' => by
    have := (hψ p1 hp1K p2 hp2K).2 h'; linarith
   have h2 : ¬ 0 < ccr (p2 - t) (p1 - t) := fun h' => by
    have := (hψ p2 hp2K p1 hp1K).2 h'; linarith
   rw [BX] at h2
   have h0 : ccr (p1 - t) (p2 - t) = 0 := by linarith [not_lt.1 h1, not_lt.1 h2]
   exact hp12 (Ch htH' hp1H hp2H (hKpos p1 hp1K) (hKpos p2 hp2K) h0)
 have ha12 : a1 ≠ a2 := by
  rintro h; rw [h, BX] at hc0
  have : ccr (a2 - t) (a2 - t) = 0 := BU _
  linarith
 set σ : ℂ → ℝ := fun z => ccr (a1 - a2) (z - a2) with hσdef
 have hσt : σ t = ccr (a2 - t) (a1 - t) := by
  rw [hσdef]; simp only [BP, sub_re, sub_im]; ring
 have hfar : ∀ z ∈ K, σ z ≤ 0 := by
  intro z hz
  by_contra hpos
  push_neg at hpos
  obtain ⟨hzY, -, hzH⟩ := (hK z).1 hz
  set c0 := ccr (a2 - t) (a1 - t) with hc0def
  set A := ccr (z - t) (a1 - t) with hA
  set B := ccr (a2 - t) (z - t) with hB
  have hA0 : 0 ≤ A := by
   by_contra h; push_neg at h
   have : 0 < ccr (a1 - t) (z - t) := by rw [BX]; linarith
   have := (hψ a1 ha1K z hz).2 this
   linarith [hmax z hz]
  have hB0 : 0 ≤ B := by
   by_contra h; push_neg at h
   have : 0 < ccr (z - t) (a2 - t) := by rw [BX]; linarith
   have := (hψ z hz a2 ha2K).2 this
   linarith [hmin z hz]
  have hσz : σ z = c0 - A - B := by
   rw [hσdef, hc0def, hA, hB]; simp only [BP, sub_re, sub_im]; ring
  have hcr := cramer (a2 - t) (a1 - t) (z - t)
  rw [← hc0def, ← hA, ← hB] at hcr
  have hAB : 0 < A + B := by
   rcases (add_nonneg hA0 hB0).lt_or_eq with h | h
   ·exact h
   ·exfalso
    have hA' : A = 0 := by linarith
    have hB' : B = 0 := by linarith
    rw [hA', hB'] at hcr
    push_cast at hcr
    have : (c0 : ℂ) * (z - t) = 0 := by rw [hcr]; ring
    rcases mul_eq_zero.1 this with h1 | h1
    ·exact hc0.ne' (by exact_mod_cast h1)
    ·exact hKt z hz (sub_eq_zero.1 h1)
  have hc0' : (c0 : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
  refine Gr (convex_convexHull ℝ (Y : Set ℂ)) htH' ha2H.1 ha1H.1
   (a := 1 - (A + B) / c0) (b := A / c0) (c := B / c0)
   (by rw [sub_pos, div_lt_one hc0]; linarith) (div_nonneg hA0 hc0.le)
   (div_nonneg hB0 hc0.le) (by rw [← add_div]; exact div_pos hAB hc0) (by ring) ?_
   (fun h => hKt z hz h.symm) hzH
  calc z = (c0 : ℂ)⁻¹ * ((c0 : ℂ) * (z - t)) + t := by field_simp; ring
   _ = _ := by rw [hcr]; push_cast; field_simp; ring
 set o := (a1 + a2) / 2 with ho
 have hoseg : o ∈ openSegment ℝ a2 a1 :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    rw [ho, Complex.real_smul, Complex.real_smul]; push_cast; ring⟩
 have hside : ∀ z, ccr (a1 - o) (z - o) = σ z / 2 := by
  intro z; rw [ho, hσdef]
  simp only [BP, sub_re, sub_im, add_re, add_im, div_ofNat_re, div_ofNat_im]; ring
 have hnotS : ∀ w ∈ Y, AL Y w → 0 < σ w → ¬ R x w := fun w hwY hwH hwσ hRw => by
  have := hfar w ((hK w).2 ⟨hwY, hRw, hwH⟩); linarith
 set S := Y.filter (fun z => ∃ w ∈ Y, AL Y w ∧ 0 < σ w ∧ R w z) with hSdef
 have hS : ∀ z, z ∈ S ↔ z ∈ Y ∧ ∃ w ∈ Y, AL Y w ∧ 0 < σ w ∧ R w z := fun z => by
  rw [hSdef, Finset.mem_filter]
 refine ⟨S, Finset.filter_subset _ _, fun p hp q hq hpq => ?_, ⟨t, (hS t).2 ⟨htY, t, htY, htH,
  hσt ▸ hc0, hRr t⟩⟩, ⟨a1, ha1Y, fun h => ?_⟩, -(I * (a1 - a2)), ?_, ?_⟩
 ·obtain ⟨-, w, hwY, hwH, hwσ, hRw⟩ := (hS p).1 hp
  exact (hS q).2 ⟨hq, w, hwY, hwH, hwσ, hRt _ _ _ hRw hpq⟩
 ·obtain ⟨-, w, hwY, hwH, hwσ, hRw⟩ := (hS a1).1 h
  exact hnotS w hwY hwH hwσ (hRt _ _ _ ha1R (hRs _ _ hRw))
 ·intro h0
  rw [neg_eq_zero, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  ·exact I_ne_zero h0
  ·exact ha12 (sub_eq_zero.1 h0)
 ·intro p hp q hq hqS hpH hqH
  have hσq : σ q ≤ 0 := by
   by_contra h; push_neg at h
   exact hqS ((hS q).2 ⟨hq, q, hq, hqH, h, hRr q⟩)
  obtain ⟨hpY, w, hwY, hwH, hwσ, hRwp⟩ := (hS p).1 hp
  have hσp : 0 < σ p := by
   by_contra hle
   push_neg at hle
   rcases hle.lt_or_eq with hlt | heq
   ·obtain ⟨P', hPmem, hPl, hPc⟩ := hpath a2 ha2Y a1 ha1Y (hRt _ _ _ (hRs _ _ ha2R) ha1R)
    obtain ⟨Q', hQmem, hQl, hQc⟩ := hpath w hwY p hpY hRwp
    refine JY Y hsep ha2H ha1H hwH hpH hoseg (by rw [hside]; linarith)
     (by rw [hside]; linarith) (fun z hz => (hPmem z hz).1) hPl
     (fun z hz => (hQmem z hz).1) hQl hPc hQc ?_
    intro z hz z' hz' hzz
    apply hnotS w hwY hwH hwσ
    have h1 := (hPmem z hz).2
    have h2 := (hQmem z' hz').2
    rw [← hzz] at h2
    exact hRt _ _ _ ha2R (hRt _ _ _ h1 (hRs _ _ h2))
   ·have hκ : 0 < ccr (a1 - a2) (t - a2) := by
     have := hc0; rw [← hσt] at this; exact this
    rcases Cg ha2H ha1H hpH hκ heq with h | h
    ·exact hnotS w hwY hwH hwσ (hRt _ _ _ ha2R (h ▸ hRs _ _ hRwp))
    ·exact hnotS w hwY hwH hwσ (hRt _ _ _ ha1R (h ▸ hRs _ _ hRwp))
  have e1 : (conj (p - q) * -(I * (a1 - a2))).re = -(σ p - σ q) := by
   rw [hσdef]
   simp only [BP, mul_re, mul_im, neg_re, neg_im, I_re, I_im, conj_re, conj_im, sub_re,
    sub_im]
   ring
  rw [e1]; linarith
end
end ContactRelease
end E99.AV
end
section
namespace E99.Skeleton
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.A2 E99.Ad
noncomputable def skeleton (A:Finset ℝ²):Finset ℝ²:=
 A.filter (fun p=>∃q∈A,dist p q=1)
lemma mem_skeleton {A:Finset ℝ²} {p:ℝ²}:
  p∈skeleton A↔p∈A∧∃q∈A,dist p q=1:=
 Finset.mem_filter
lemma Ih (A:Finset ℝ²):skeleton A⊆A:=
 Finset.filter_subset _ _
lemma GK {A:Finset ℝ²} {p q:ℝ²} (hp:p∈A) (hq:q∈A)
  (hpq:dist p q=1):p∈skeleton A∧q∈skeleton A:=
 ⟨mem_skeleton.mpr ⟨hp,q,hq,hpq⟩,mem_skeleton.mpr ⟨hq,p,hp,(dist_comm q p).trans hpq⟩⟩
lemma DW {A:Finset ℝ²} {p:ℝ²} (hp:p∈skeleton A):
  ∃q∈skeleton A,dist p q=1:=by
 obtain ⟨hpA,q,hq,hpq⟩:=mem_skeleton.mp hp
 exact ⟨q,(GK hpA hq hpq).2,hpq⟩
lemma exists_dist_eq_diam {A:Finset ℝ²} (hA:A.Nonempty):
  ∃p∈A,∃q∈A,dist p q=diam (A:Set ℝ²):=by
 obtain ⟨z,hz,hmax⟩:=Finset.exists_max_image (A ×ˢ A) (fun w:ℝ²×ℝ²=>dist w.1 w.2)
  (hA.product hA)
 obtain ⟨hz1,hz2⟩:=Finset.mem_product.mp hz
 refine ⟨z.1,hz1,z.2,hz2,le_antisymm
  (dist_le_diam_of_mem A.finite_toSet.isBounded hz1 hz2) ?_⟩
 refine diam_le_of_forall_dist_le dist_nonneg fun x hx y hy=>?_
 exact hmax (x,y) (Finset.mem_product.mpr ⟨Finset.mem_coe.mp hx,Finset.mem_coe.mp hy⟩)
theorem GJ {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hpq:dist p q=diam (A:Set ℝ²)):
  p∈skeleton A∧q∈skeleton A:=
 ⟨mem_skeleton.mpr ⟨hp,DV hA hp hq hpq⟩,
   mem_skeleton.mpr ⟨hq,DV hA hq hp ((dist_comm q p).trans hpq)⟩⟩
theorem Bz {n:ℕ} {A:Finset ℝ²} (hA:AI n A):
  diam (skeleton A:Set ℝ²)=diam (A:Set ℝ²):=by
 refine le_antisymm
  (diam_mono (Finset.coe_subset.mpr (Ih A)) A.finite_toSet.isBounded) ?_
 obtain ⟨p0,hp0,-⟩:=hA.1.2.1.2
 obtain ⟨p,hp,q,hq,hpq⟩:=exists_dist_eq_diam ⟨p0,hp0⟩
 obtain ⟨hpS,hqS⟩:=GJ hA hp hq hpq
 rw [←hpq]
 exact dist_le_diam_of_mem (skeleton A).finite_toSet.isBounded hpS hqS
theorem IZ {n:ℕ} {A:Finset ℝ²} (hA:Ag n A):
  Erdos99.IsSeparated (skeleton A):=fun x hx y hy hxy=>
 hA.2.1.1 x (Ih A hx) y (Ih A hy) hxy
theorem Cd {n:ℕ} {A:Finset ℝ²} (hA:AI n A):
  Erdos99.diam (skeleton A)=diam (A:Set ℝ²):=
 Bz hA
theorem JV (A:Finset ℝ²):
  Erdos99.JU (skeleton A)=Erdos99.JU A:=by
 ext e
 simp only [Erdos99.JU,Finset.mem_image,Finset.mem_filter,Finset.mem_product]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,rfl⟩
  exact ⟨z,⟨⟨Ih A h1,Ih A h2⟩,h3⟩,rfl⟩
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,rfl⟩
  exact ⟨z,⟨GK h1 h2 h3,h3⟩,rfl⟩
theorem Bv {n:ℕ} {A:Finset ℝ²} (hA:AI n A):
  Erdos99.Bu (skeleton A)=Erdos99.Bu A:=by
 have hd:Erdos99.diam (skeleton A)=Erdos99.diam A:=Bz hA
 ext e
 simp only [Erdos99.Bu,Finset.mem_image,Finset.mem_filter,Finset.mem_product,hd]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
  exact ⟨z,⟨⟨Ih A h1,Ih A h2⟩,h3,h4⟩,rfl⟩
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3,h4⟩,rfl⟩
  exact ⟨z,⟨GJ hA h1 h2 h4,h3,h4⟩,rfl⟩
lemma GB {X:Finset ℝ²} {x:ℝ²}:
  x∈Erdos99.EY X↔
   x∈X∧x∈extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=by
 simp only [Erdos99.EY,Finset.mem_filter]
lemma G9 {X:Finset ℝ²} {a b:ℝ²} (ha:a∈X) (hb:b∈X)
  (hab:dist a b=diam (X:Set ℝ²)) (hne:a≠b):
  a∈extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=by
 have hD:diam (X:Set ℝ²)≠0:=by
  rw [←hab]
  exact (dist_pos.mpr hne).ne'
 have hsub:convexHull ℝ (X:Set ℝ²)⊆closedBall b (diam (X:Set ℝ²)):=by
  refine convexHull_min (fun x hx=>?_) (convex_closedBall b _)
  exact mem_closedBall.mpr
   (dist_le_diam_of_mem X.finite_toSet.isBounded hx (Finset.mem_coe.mpr hb))
 have hmem:a∈convexHull ℝ (X:Set ℝ²):=subset_convexHull ℝ _ (Finset.mem_coe.mpr ha)
 refine ⟨hmem,fun x₁ hx₁ x₂ hx₂ hx=>?_⟩
 by_contra h1
 have h12:x₁≠x₂:=by
  rintro rfl
  rw [openSegment_same,Set.mem_singleton_iff] at hx
  exact h1 hx.symm
 have hint:=(strictConvex_closedBall ℝ b (diam (X:Set ℝ²))).openSegment_subset
  (hsub hx₁) (hsub hx₂) h12 hx
 rw [interior_closedBall b hD,mem_ball,hab] at hint
 exact lt_irrefl _ hint
lemma DS {X:Finset ℝ²} {x:ℝ²}
  (hx:x∈frontier (convexHull ℝ (X:Set ℝ²))):
  ∃w:ℝ²,w≠0∧∀y∈X, ⟪y-x,w⟫_ℝ≤0:=by
 have hxi:x∉interior (convexHull ℝ (X:Set ℝ²)):=hx.2
 have hxh:x∈convexHull ℝ (X:Set ℝ²):=by
  have h:=hx.1
  rwa [(X.finite_toSet.isCompact_convexHull ℝ).isClosed.closure_eq] at h
 by_cases hint:(interior (convexHull ℝ (X:Set ℝ²))).Nonempty
 ·obtain ⟨f,hf0,hf⟩:=geometric_hahn_banach_of_nonempty_interior_point
   (convex_convexHull ℝ (X:Set ℝ²)) hxi hint
  obtain ⟨g,hg⟩:∃g:ℝ²,∀z:ℝ², ⟪g,z⟫_ℝ=f z:=
   ⟨(InnerProductSpace.toDual ℝ ℝ²).symm f,fun z=>
     InnerProductSpace.toDual_symm_apply⟩
  refine ⟨g,fun h0=>hf0 ?_,fun y hy=>?_⟩
  ·ext z
   rw [←hg z,h0,inner_zero_left]
   rfl
  ·have h1:=hf y (subset_convexHull ℝ _ (Finset.mem_coe.mpr hy))
   rw [real_inner_comm,inner_sub_right,hg,hg]
   linarith
 ·have hspan:affineSpan ℝ (X:Set ℝ²)≠⊤:=fun h=>
   hint (interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr h)
  have hxs:x∈affineSpan ℝ (X:Set ℝ²):=convexHull_subset_affineSpan _ hxh
  have hdir:(affineSpan ℝ (X:Set ℝ²)).direction≠⊤:=fun h=>
   hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x,hxs⟩).mp h)
  have hperp:(affineSpan ℝ (X:Set ℝ²)).directionᗮ≠⊥:=fun h=>
   hdir (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨w,hw,hw0⟩:=(Submodule.ne_bot_iff _).mp hperp
  refine ⟨w,hw0,fun y hy=>le_of_eq ?_⟩
  have hmem:y-x∈(affineSpan ℝ (X:Set ℝ²)).direction:=
   AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (Finset.mem_coe.mpr hy)) hxs
  exact Submodule.inner_right_of_mem_orthogonal hmem hw
theorem IY {n:ℕ} {A:Finset ℝ²} (hA:AI n A) {x:ℝ²}
  (hx:x∈skeleton A) (hxd:∀q∈A,dist x q≠diam (A:Set ℝ²)) (w:ℝ²) (hw:w≠0):
  ∃y∈skeleton A,dist x y=1∧0< ⟪y-x,w⟫_ℝ:=by
 obtain ⟨hxA,hxu⟩:=mem_skeleton.mp hx
 obtain ⟨q,hq,hxq,hpos⟩:=JX hA hxA hxd hxu w hw
 exact ⟨q,(GK hxA hq hxq).2,hxq,hpos⟩
theorem IV {n:ℕ} {A:Finset ℝ²} (hA:AI n A):
  ∀x∈skeleton A,x∈frontier (convexHull ℝ ((skeleton A:Finset ℝ²):Set ℝ²))→
   ∃y∈skeleton A,dist x y=Erdos99.diam (skeleton A):=by
 intro x hx hfr
 rw [Cd hA]
 by_contra hno
 have hxd:∀q∈A,dist x q≠diam (A:Set ℝ²):=fun q hq h=>
  hno ⟨q,(GJ hA (Ih A hx) hq h).2,h⟩
 obtain ⟨w,hw,hsupp⟩:=DS hfr
 obtain ⟨y,hy,-,hpos⟩:=IY hA hx hxd w hw
 exact absurd (hsupp y hy) (not_le.mpr hpos)
theorem GD {n:ℕ} {A:Finset ℝ²}
  (hA:AI n A) {x y:ℝ²} (hx:x∈A) (hy:y∈A)
  (hxy:dist x y=diam (A:Set ℝ²)):x∈Erdos99.EY (skeleton A):=by
 obtain ⟨hxS,hyS⟩:=GJ hA hx hy hxy
 have hne:x≠y:=by
  rintro rfl
  have h1:=Gu hA.1.2.1
  rw [dist_self] at hxy
  linarith
 exact GB.mpr ⟨hxS,G9 hxS hyS
  (hxy.trans (Bz hA).symm) hne⟩
theorem GC {n : ℕ} {A : Finset ℝ²} (hA : AI n A)
  {x : ℝ²} : x ∈ Erdos99.EY (skeleton A) ↔
    x ∈ A ∧ ∃ y ∈ A, dist x y = diam (A : Set ℝ²) := by
 constructor
 ·intro hx
  obtain ⟨hxS, hext⟩ := GB.mp hx
  have hfr : x ∈ frontier (convexHull ℝ ((skeleton A : Finset ℝ²) : Set ℝ²)) :=
   ⟨subset_closure hext.1, fun hi =>
     Set.disjoint_left.mp (disjoint_interior_extremePoints _) hi hext⟩
  obtain ⟨y, hy, hxy⟩ := IV hA x hxS hfr
  exact ⟨Ih A hxS, y, Ih A hy, hxy.trans (Cd hA)⟩
 ·rintro ⟨hx, y, hy, hxy⟩
  exact GD hA hx hy hxy
theorem IX {n:ℕ} {A:Finset ℝ²} (hA:AI n A):
  ∀x∈skeleton A,x∉Erdos99.EY (skeleton A)→∀ν:ℝ²,ν≠0→
   ∃y∈skeleton A,dist x y=1∧0< inner ℝ (y-x) ν:=by
 intro x hx hxv ν hν
 exact IY hA hx (fun q hq h=>hxv
  (GD hA (Ih A hx) hq h)) ν hν
lemma Gv {n:ℕ} {A:Finset ℝ²} (hA:Ag n A) (hn:3≤n):
  1<diam (A:Set ℝ²):=by
 refine lt_of_le_of_ne (Gu hA.2.1) fun hD =>?_
 obtain ⟨p,hp,q,hq,hpq⟩:=hA.2.1.2
 have hcard:({p,q}:Finset ℝ²).card<A.card:=by
  have h2:=Finset.card_le_two (a:=p) (b:=q)
  have h3:=hA.1
  omega
 obtain ⟨z,hz,hzn⟩:=Finset.exists_mem_notMem_of_card_lt_card hcard
 have hzp:p≠z:=fun h=>hzn (by simp [h])
 have hzq:q≠z:=fun h=>hzn (by simp [h])
 have hd:∀a∈A,∀b∈A,a≠b→dist a b=1:=fun a ha b hb hab=>
  le_antisymm (hD▸dist_le_diam_of_mem A.finite_toSet.isBounded ha hb)
   (hA.2.1.1 a ha b hb hab)
 exact hA.2.2.2 ⟨p,hp,q,hq,z,hz,hpq,hd q hq z hz hzq,hd p hp z hz hzp⟩
theorem Ia {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  (hn:3≤n):¬Collinear ℝ ((skeleton A:Finset ℝ²):Set ℝ²):=by
 intro hcol
 have hD:=Gv hA.1 hn
 have hdiam:∀x∈skeleton A,∃y∈skeleton A,dist x y=diam (A:Set ℝ²):=by
  intro x hx
  by_contra hno
  have hxd:∀q∈A,dist x q≠diam (A:Set ℝ²):=fun q hq h=>
   hno ⟨q,(GJ hA (Ih A hx) hq h).2,h⟩
  obtain ⟨v,hv⟩:=(collinear_iff_of_mem (Finset.mem_coe.mpr hx)).mp hcol
  by_cases hv0:v=0
  ·obtain ⟨y,hy,hxy⟩:=DW hx
   obtain ⟨r,hr⟩:=hv y (Finset.mem_coe.mpr hy)
   rw [hr,hv0,smul_zero,zero_vadd,dist_self] at hxy
   exact zero_ne_one hxy
  ·obtain ⟨w,hw,hperp⟩:=DL hv0
   obtain ⟨y,hy,-,hpos⟩:=IY hA hx hxd w hw
   obtain ⟨r,hr⟩:=hv y (Finset.mem_coe.mpr hy)
   rw [hr,vadd_eq_add,add_sub_cancel_right,real_inner_smul_left,hperp,mul_zero] at hpos
   exact lt_irrefl 0 hpos
 have hthree:∀a∈skeleton A,∀b∈skeleton A,∀c∈skeleton A,a≠b→b≠c→
   Wbtw ℝ a b c→False:=by
  intro a ha b hb c hc hab hbc hw
  obtain ⟨y,hy,hby⟩:=hdiam b hb
  have hs:Sbtw ℝ a b c:=⟨hw,hab.symm,hbc⟩
  have hlt:=hs.dist_lt_max_dist y
  have h1:dist a y≤diam (A:Set ℝ²):=
   dist_le_diam_of_mem A.finite_toSet.isBounded (Ih A ha) (Ih A hy)
  have h2:dist c y≤diam (A:Set ℝ²):=
   dist_le_diam_of_mem A.finite_toSet.isBounded (Ih A hc) (Ih A hy)
  rw [hby] at hlt
  exact absurd hlt (not_lt.mpr (max_le h1 h2))
 obtain ⟨p,hp,q,hq,hpq⟩:=hA.1.2.1.2
 obtain ⟨hpS,hqS⟩:=GK hp hq hpq
 obtain ⟨y,hy,hpy⟩:=hdiam p hpS
 have hpq':p≠q:=by
  rintro rfl
  rw [dist_self] at hpq
  exact zero_ne_one hpq
 have hpy':p≠y:=by
  rintro rfl
  rw [dist_self] at hpy
  linarith
 have hqy:q≠y:=by
  rintro rfl
  rw [hpq] at hpy
  linarith
 have hcol3:Collinear ℝ ({p,q,y}:Set ℝ²):=hcol.subset (by
  intro z hz
  rcases hz with rfl | rfl | rfl
  ·exact hpS
  ·exact hqS
  ·exact hy)
 rcases hcol3.wbtw_or_wbtw_or_wbtw with h | h | h
 ·exact hthree p hpS q hqS y hy hpq' hqy h
 ·exact hthree q hqS y hy p hpS hqy hpy'.symm h
 ·exact hthree y hy p hpS q hqS hpy'.symm hpq' h
def AK (A:Finset ℝ²) (δ:ℝ):Prop:=
 0<δ∧(∀ p∈A,∀q∈A,p≠q→dist p q≠1→1+δ≤dist p q)∧
  ∀p∈A,∀q∈A,p≠q→dist p q≠diam (A:Set ℝ²)→
   dist p q+δ≤diam (A:Set ℝ²)
lemma DM (F:Finset ℝ) (h:∀x∈F,0<x):
  ∃δ:ℝ,0<δ∧∀x∈F,δ≤x:=by
 rcases F.eq_empty_or_nonempty with rfl | hne
 ·exact ⟨1,one_pos,fun x hx=>absurd hx (Finset.notMem_empty x)⟩
 ·exact ⟨F.min' hne,h _ (F.min'_mem hne),fun x hx=>F.min'_le x hx⟩
lemma DF {A:Finset ℝ²} (hsep:∀p∈A,∀q∈A,p≠q→1≤dist p q):
  ∃δ:ℝ,AK A δ:=by
 classical
 obtain ⟨δ,hδ,hle⟩:=DM
  (((A ×ˢ A).filter (fun z:ℝ²×ℝ²=>z.1≠z.2∧dist z.1 z.2≠1)).image
      (fun z=>dist z.1 z.2-1)∪
    ((A ×ˢ A).filter (fun z:ℝ²×ℝ²=>dist z.1 z.2≠diam (A:Set ℝ²))).image
      (fun z=>diam (A:Set ℝ²)-dist z.1 z.2)) (by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    ·obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
     obtain ⟨hzA,hne,h1⟩:=Finset.mem_filter.mp hz
     obtain ⟨hz1,hz2⟩:=Finset.mem_product.mp hzA
     exact sub_pos.mpr (lt_of_le_of_ne (hsep z.1 hz1 z.2 hz2 hne) (Ne.symm h1))
    ·obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
     obtain ⟨hzA,h1⟩:=Finset.mem_filter.mp hz
     obtain ⟨hz1,hz2⟩:=Finset.mem_product.mp hzA
     exact sub_pos.mpr (lt_of_le_of_ne (dist_le_diam_of_mem A.finite_toSet.isBounded
      (Finset.mem_coe.mpr hz1) (Finset.mem_coe.mpr hz2)) h1))
 refine ⟨δ,hδ,fun p hp q hq hne h1=>?_,fun p hp q hq _ h1=>?_⟩
 ·have h:=hle (dist p q-1) (Finset.mem_union_left _ (Finset.mem_image.mpr
   ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hne,h1⟩,rfl⟩))
  linarith
 ·have h:=hle (diam (A:Set ℝ²)-dist p q) (Finset.mem_union_right _ (Finset.mem_image.mpr
   ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,h1⟩,rfl⟩))
  linarith
lemma Ai {A:Finset ℝ²} {δ:ℝ} {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A):
  |dist (f p) (f q)-dist p q| <δ/2:=by
 have h1:=hf p hp
 have h2:=hf q hq
 have h3:dist (f p) (f q)≤dist (f p) p+dist p q+dist q (f q):=dist_triangle4 _ _ _ _
 have h4:dist p q≤dist p (f p)+dist (f p) (f q)+dist (f q) q:=dist_triangle4 _ _ _ _
 rw [dist_comm q (f q)] at h3
 rw [dist_comm p (f p)] at h4
 rw [abs_lt]
 constructor<;>linarith
lemma AK.Gw {A:Finset ℝ²} {δ:ℝ} (hδ:AK A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hne:p≠q)
  (h1:dist p q≠1):1<dist (f p) (f q):=by
 have h:=abs_lt.mp (Ai hf hp hq)
 have h2:=hδ.2.1 p hp q hq hne h1
 have h3:=hδ.1
 linarith [h.1]
lemma AK.C6 {A:Finset ℝ²} {δ:ℝ} (hδ:AK A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4) {p q:ℝ²} (hp:p∈A) (hq:q∈A) (hne:p≠q)
  (h1:dist p q≠diam (A:Set ℝ²)):dist (f p) (f q)<diam (A:Set ℝ²):=by
 have h:=abs_lt.mp (Ai hf hp hq)
 have h2:=hδ.2.2 p hp q hq hne h1
 have h3:=hδ.1
 linarith [h.2]
lemma AK.C5 {A:Finset ℝ²} {δ:ℝ} (hδ:AK A δ) {f:ℝ²→ℝ²}
  (hf:∀p∈A,dist (f p) p<δ/4):
  ∀p∈A,∀q∈A,dist (f p) (f q)=1→dist p q=1:=by
 intro p hp q hq h
 by_contra h1
 by_cases hne:p=q
 ·rw [hne,dist_self] at h
  exact zero_ne_one h
 ·exact absurd h (hδ.Gw hf hp hq hne h1).ne'
lemma AK.C4 {A:Finset ℝ²} {δ:ℝ} (hδ:AK A δ)
  (hD:0<diam (A:Set ℝ²)) {f:ℝ²→ℝ²} (hf:∀p∈A,dist (f p) p<δ/4):
  ∀p∈A,∀q∈A,dist (f p) (f q)=diam (A:Set ℝ²)→dist p q=diam (A:Set ℝ²):=by
 intro p hp q hq h
 by_contra h1
 by_cases hne:p=q
 ·rw [hne,dist_self] at h
  exact hD.ne h
 ·exact absurd h (hδ.C6 hf hp hq hne h1).ne
theorem Fv {n:ℕ} {A:Finset ℝ²} (hA:AI n A) {δ:ℝ} (hδ:AK A δ)
  (f:ℝ²→ℝ²) (hf:∀p∈A,dist (f p) p<δ/4):
  ((∀ p∈A,∀q∈A,p≠q→1≤dist (f p) (f q))∧
      ∀p∈A,∀q∈A,dist (f p) (f q)≤diam (A:Set ℝ²))↔
    ((∀ p∈A,∀q∈A,dist p q=1→dist (f p) (f q)=1)∧
      ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→
       dist (f p) (f q)=diam (A:Set ℝ²)):=by
 have hD:0<diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (Gu hA.1.2.1)
 constructor
 ·rintro ⟨hsep,hle⟩
  exact hA.BC f hsep (hδ.C5 hf) hle (hδ.C4 hD hf)
 ·rintro ⟨hu,hd⟩
  refine ⟨fun p hp q hq hne=>?_,fun p hp q hq=>?_⟩
  ·by_cases h1:dist p q=1
   ·exact (hu p hp q hq h1).ge
   ·exact (hδ.Gw hf hp hq hne h1).le
  ·by_cases hne:p=q
   ·rw [hne,dist_self]
    exact hD.le
   ·by_cases h1:dist p q=diam (A:Set ℝ²)
    ·exact (hd p hp q hq h1).le
    ·exact (hδ.C6 hf hp hq hne h1).le
lemma Ej (x y:ℝ²): ⟪x,y⟫_ℝ=x 0*y 0+x 1*y 1:=by
 simp only [PiLp.inner_apply,Fin.sum_univ_two,RCLike.inner_apply,conj_trivial]
 ring
lemma Et (x y u c:ℝ²):
  ⟪x,u⟫_ℝ * ⟪y,c⟫_ℝ- ⟪y,u⟫_ℝ * ⟪x,c⟫_ℝ=
   (x 0*y 1-x 1*y 0)*(u 0*c 1-u 1*c 0):=by
 rw [Ej,Ej,Ej,Ej]
 ring
lemma Ew {x y z:ℝ²} {D:ℝ} (hxy:dist x y=D) (hzy:dist z y≤D)
  (hzx:z≠x):0< ⟪z-x,y-x⟫_ℝ:=by
 have h1:‖z-y‖^2=‖z-x‖^2-2* ⟪z-x,y-x⟫_ℝ+‖y-x‖^2:=by
  rw [←norm_sub_sq_real,sub_sub_sub_cancel_right]
 have h2:‖z-y‖^2≤‖y-x‖^2:=by
  rw [←dist_eq_norm,←dist_eq_norm,dist_comm y x,hxy]
  exact pow_le_pow_left₀ dist_nonneg hzy 2
 have h3:0<‖z-x‖^2:=pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzx)) 2
 linarith
theorem Gg {a a' b b' c:ℝ²} {D:ℝ}
  (haa:dist a a'=D) (hbb:dist b b'=D)
  (h1:dist a b≤D) (h2:dist a b'≤D) (h3:dist a' b≤D) (h4:dist a' b'≤D)
  (c1: ⟪a-b,c⟫_ℝ<0) (c2: ⟪a-b',c⟫_ℝ<0) (c3: ⟪a'-b,c⟫_ℝ<0)
  (c4: ⟪a'-b',c⟫_ℝ<0):False:=by
 have hne:∀{x y:ℝ²}, ⟪x-y,c⟫_ℝ<0→y≠x:=by
  rintro x y h rfl
  rw [sub_self,inner_zero_left] at h
  exact lt_irrefl 0 h
 have hneg:∀x y:ℝ², ⟪y-x,c⟫_ℝ=-⟪x-y,c⟫_ℝ:=by
  intro x y
  rw [←inner_neg_left,neg_sub]
 have d1:0< ⟪b-a,c⟫_ℝ:=by
  rw [hneg]
  linarith
 have d2:0< ⟪b'-a,c⟫_ℝ:=by
  rw [hneg]
  linarith
 have d3:0< ⟪b-a',c⟫_ℝ:=by
  rw [hneg]
  linarith
 have d4:0< ⟪b'-a',c⟫_ℝ:=by
  rw [hneg]
  linarith
 have u1:0< ⟪b-a,a'-a⟫_ℝ:=
  Ew haa (by rw [dist_comm];exact h3) (hne c1)
 have u2:0< ⟪b'-a,a'-a⟫_ℝ:=
  Ew haa (by rw [dist_comm];exact h4) (hne c2)
 have u3: ⟪b-a',a'-a⟫_ℝ<0:=by
  have h:=Ew (x:=a') (y:=a) (z:=b) (D:=D)
   (by rw [dist_comm];exact haa)
   (by rw [dist_comm];exact h1) (hne c3)
  rw [←neg_sub a' a,inner_neg_right] at h
  linarith
 have u4: ⟪b'-a',a'-a⟫_ℝ<0:=by
  have h:=Ew (x:=a') (y:=a) (z:=b') (D:=D)
   (by rw [dist_comm];exact haa)
   (by rw [dist_comm];exact h2) (hne c4)
  rw [←neg_sub a' a,inner_neg_right] at h
  linarith
 have w1: ⟪b-a,b'-b⟫_ℝ<0:=by
  have h:=Ew (x:=b) (y:=b') (z:=a) hbb h2 (hne c1).symm
  rw [←neg_sub b a,inner_neg_left] at h
  linarith
 have w3: ⟪b-a',b'-b⟫_ℝ<0:=by
  have h:=Ew (x:=b) (y:=b') (z:=a') hbb h4 (hne c3).symm
  rw [←neg_sub b a',inner_neg_left] at h
  linarith
 have w2:0< ⟪b'-a,b'-b⟫_ℝ:=by
  have h:=Ew (x:=b') (y:=b) (z:=a) (D:=D)
   (by rw [dist_comm];exact hbb)
   h1 (hne c2).symm
  rw [←neg_sub b' a,←neg_sub b' b,inner_neg_neg] at h
  exact h
 have w4:0< ⟪b'-a',b'-b⟫_ℝ:=by
  have h:=Ew (x:=b') (y:=b) (z:=a') (D:=D)
   (by rw [dist_comm];exact hbb)
   h3 (hne c4).symm
  rw [←neg_sub b' a',←neg_sub b' b,inner_neg_neg] at h
  exact h
 have hP1:0<((b-a) 0*(b'-a') 1-(b-a) 1*(b'-a') 0)*
   ((a'-a) 0*c 1-(a'-a) 1*c 0):=by
  rw [←Et]
  nlinarith [mul_pos u1 d4,mul_pos (neg_pos.mpr u4) d1]
 have hP2:0<((b'-a) 0*(b-a') 1-(b'-a) 1*(b-a') 0)*
   ((a'-a) 0*c 1-(a'-a) 1*c 0):=by
  rw [←Et]
  nlinarith [mul_pos u2 d3,mul_pos (neg_pos.mpr u3) d2]
 have hQ1:0<((b'-a') 0*(b-a) 1-(b'-a') 1*(b-a) 0)*
   ((b'-b) 0*c 1-(b'-b) 1*c 0):=by
  rw [←Et]
  nlinarith [mul_pos w4 d1,mul_pos (neg_pos.mpr w1) d4]
 have hQ2:0<((b'-a) 0*(b-a') 1-(b'-a) 1*(b-a') 0)*
   ((b'-b) 0*c 1-(b'-b) 1*c 0):=by
  rw [←Et]
  nlinarith [mul_pos w2 d3,mul_pos (neg_pos.mpr w3) d2]
 have key:=mul_pos hP1 hQ2
 have key':=mul_pos hP2 hQ1
 nlinarith [key,key']
noncomputable def toC:ℝ² ≃ₗᵢ[ℝ] ℂ:=Complex.orthonormalBasisOneI.repr.symm
lemma FC {X:Finset ℝ²} {x:ℝ²} (hx:x∈Erdos99.EY X):
  E99.AV.AL (X.image toC) (toC x):=by
 have hxe:=(GB.mp hx).2
 have h1:toC x∈toC '' extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=⟨x,hxe,rfl⟩
 have e:toC '' convexHull ℝ (X:Set ℝ²)=convexHull ℝ (toC '' (X:Set ℝ²)):=
  LinearMap.image_convexHull toC.toLinearEquiv.toLinearMap _
 rw [image_extremePoints,e] at h1
 rw [E99.AV.AL,Finset.coe_image]
 exact h1
def BB (X:Finset ℝ²) (z w:ℂ):Prop:=
 z=w∨∃(hp:toC.symm z∈X) (hq:toC.symm w∈X),
  (Erdos99.BA X).Reachable ⟨toC.symm z,hp⟩ ⟨toC.symm w,hq⟩
theorem DN {X:Finset ℝ²} (hX:∀x∈X,∀y∈X,x≠y→1≤dist x y)
  (hne:X.Nonempty) (hcon:¬(Erdos99.BA X).Connected):
  ∃T:Finset ℝ²,T⊆X∧(∀ p∈T,∀q∈X,dist p q=1→q∈T)∧T.Nonempty∧
   (∃ q∈X,q∉T)∧∃c:ℝ²,c≠0∧
     ∀p∈T,∀q∈X,q∉T→p∈Erdos99.EY X→q∈Erdos99.EY X→
      ⟪p-q,c⟫_ℝ<0:=by
 classical
 have hpre:¬(Erdos99.BA X).Preconnected:=fun h=>
  hcon ((SimpleGraph.connected_iff _).mpr ⟨h,⟨⟨hne.choose,hne.choose_spec⟩⟩⟩)
 obtain ⟨u0,v0,hnr⟩:∃u0 v0:X,¬(Erdos99.BA X).Reachable u0 v0:=by
  by_contra h
  exact hpre fun u v=>by_contra fun hr=>h ⟨u,v,hr⟩
 set Y:=X.image toC with hYdef
 have hYmem:∀z,z∈Y↔toC.symm z∈X:=by
  intro z
  rw [hYdef,Finset.mem_image]
  constructor
  ·rintro ⟨x,hx,rfl⟩
   simpa using hx
  ·intro h
   exact ⟨_,h,by simp⟩
 have hsep:∀x∈Y,∀y∈Y,x≠y→1≤dist x y:=by
  intro x hx y hy hxy
  have hne':toC.symm x≠toC.symm y:=fun h=>hxy (toC.symm.injective h)
  have h:=hX _ ((hYmem x).1 hx) _ ((hYmem y).1 hy) hne'
  rwa [LinearIsometryEquiv.dist_map] at h
 set R:=BB X with hR
 have hRr:∀z,R z z:=fun z=>Or.inl rfl
 have hRs:∀z w,R z w→R w z:=by
  rintro z w (rfl | ⟨hp,hq,h⟩)
  ·exact Or.inl rfl
  ·exact Or.inr ⟨hq,hp,h.symm⟩
 have hRt:∀z w v,R z w→R w v→R z v:=by
  rintro z w v (rfl | ⟨hp,hq,h⟩) h2
  ·exact h2
  rcases h2 with rfl | ⟨hq',hr,h'⟩
  ·exact Or.inr ⟨hp,hq,h⟩
  ·exact Or.inr ⟨hp,hr,h.trans h'⟩
 have hpath:∀x∈Y,∀y∈Y,R x y→∃P':List ℂ,(∀ z∈x :: P',z∈Y∧R x z)∧
   (x :: P').getLast (by simp)=y∧(x :: P').IsChain (fun a b=>dist a b=1):=by
  rintro x hx y hy (rfl | ⟨hp,hq,⟨w⟩⟩)
  ·exact ⟨[],fun z hz=>by
    simp only [List.mem_singleton] at hz
    subst hz
    exact ⟨hx,hRr _⟩,rfl,List.isChain_singleton _⟩
  set f:X→ℂ:=fun v=>toC v.1 with hf
  have hfx:f ⟨toC.symm x,hp⟩=x:=by simp [hf]
  have hfy:f ⟨toC.symm y,hq⟩=y:=by simp [hf]
  have hsupp:w.support.map f=x :: w.support.tail.map f:=by
   conv_lhs=>rw [←w.cons_tail_support]
   rw [List.map_cons,hfx]
  refine ⟨w.support.tail.map f,?_,?_,?_⟩
  ·intro z hz
   rw [←hsupp,List.mem_map] at hz
   obtain ⟨v,hv,rfl⟩:=hz
   refine ⟨(hYmem _).2 (by simp [hf]),Or.inr ⟨hp,by simp [hf],?_⟩⟩
   have hr:=(w.takeUntil v hv).reachable
   convert hr using 2
   simp [hf]
  ·have :(w.support.map f).getLast (by simp)=y:=by
    rw [List.getLast_map,w.getLast_support,hfy]
   simp only [hsupp] at this
   exact this
  ·rw [←hsupp,List.isChain_map]
   refine w.isChain_adj_support.imp fun a b hab=>?_
   have :dist (a:ℝ²) b=1:=hab
   simpa [hf,LinearIsometryEquiv.dist_map] using this
 have hdis:∃x∈Y,∃y∈Y,¬R x y:=by
  refine ⟨toC u0.1,(hYmem _).2 (by simp),toC v0.1,(hYmem _).2 (by simp),?_⟩
  rintro (h | ⟨hp,hq,h⟩)
  ·apply hnr
   have :u0=v0:=Subtype.ext (toC.injective h)
   rw [this]
  ·apply hnr
   convert h using 2<;>simp
 obtain ⟨S,hSY,hScl,⟨s0,hs0⟩,⟨q0,hq0,hq0S⟩,c,hc,hcS⟩:=
  E99.AV.DO Y hsep R hRr hRs hRt hpath hdis
 have hT:∀p:ℝ²,p∈X.filter (fun p=>toC p∈S)↔p∈X∧toC p∈S:=
  fun p=>Finset.mem_filter
 refine ⟨X.filter (fun p=>toC p∈S),Finset.filter_subset _ _,?_,?_,?_,toC.symm c,
  ?_,?_⟩
 ·intro p hp q hq hpq
  obtain ⟨hpX,hpS⟩:=(hT p).1 hp
  refine (hT q).2 ⟨hq,hScl _ hpS _ ((hYmem _).2 (by simpa using hq))
   (Or.inr ⟨by simpa using hpX,by simpa using hq,?_⟩)⟩
  have hadj:(Erdos99.BA X).Adj ⟨p,hpX⟩ ⟨q,hq⟩:=hpq
  convert hadj.reachable using 2<;>simp
 ·exact ⟨toC.symm s0,(hT _).2 ⟨(hYmem _).1 (hSY hs0),by simpa using hs0⟩⟩
 ·exact ⟨toC.symm q0,(hYmem _).1 hq0,fun h=>hq0S (by simpa using ((hT _).1 h).2)⟩
 ·simpa using hc
 ·intro p hp q hq hqT hpH hqH
  obtain ⟨hpX,hpS⟩:=(hT p).1 hp
  have hqS:toC q∉S:=fun h=>hqT ((hT q).2 ⟨hq,h⟩)
  have :=hcS _ hpS _ ((hYmem _).2 (by simpa using hq)) hqS (FC hpH) (FC hqH)
  rw [←LinearIsometryEquiv.inner_map_map toC,map_sub,LinearIsometryEquiv.apply_symm_apply,
   Complex.inner,mul_comm]
  exact this
theorem IW {n:ℕ} {A:Finset ℝ²} (hA:AI n A):
  (Erdos99.BA (skeleton A)).Connected:=by
 classical
 by_contra hcon
 have hDpos:0<diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (Gu hA.1.2.1)
 have hbound:∀x∈A,∀y∈A,dist x y≤diam (A:Set ℝ²):=fun x hx y hy=>
  dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
 obtain ⟨p₀,hp₀,q₀,hq₀,hpq₀⟩:=hA.1.2.1.2
 have hne:(skeleton A).Nonempty:=⟨p₀,(GK hp₀ hq₀ hpq₀).1⟩
 obtain ⟨T,hTY,hTcl,⟨t₀,ht₀⟩,⟨s₀,hs₀,hs₀T⟩,c,hc,hrel⟩:=
  DN (IZ hA.1) hne hcon
 have hTA:∀p∈T,p∈A:=fun p hp=>Ih A (hTY hp)
 have hcl:∀p∈A,∀q∈A,dist p q=1→(p∈T↔q∈T):=by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=GK hp hq hpq
  exact ⟨fun h=>hTcl p h q hqS hpq,fun h=>hTcl q h p hpS (by rw [dist_comm];exact hpq)⟩
 have hv:=H8 hA (fun x=>if x∈T then c else 0) (by
  intro p hp q hq hpq
  have h:(if p∈T then c else 0)=if q∈T then c else 0:=by
   by_cases hpT:p∈T
   ·rw [if_pos hpT,if_pos ((hcl p hp q hq hpq).mp hpT)]
   ·rw [if_neg hpT,if_neg (fun h=>hpT ((hcl p hp q hq hpq).mpr h))]
  rw [h,sub_self,inner_zero_right]) (by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=GJ hA hp hq hpq
  have hpH:p∈Erdos99.EY (skeleton A):=
   (GC hA).mpr ⟨hp,q,hq,hpq⟩
  have hqH:q∈Erdos99.EY (skeleton A):=
   (GC hA).mpr ⟨hq,p,hp,by rw [dist_comm];exact hpq⟩
  by_cases hpT:p∈T
  ·by_cases hqT:q∈T
   ·left
    rw [if_pos hpT,if_pos hqT]
   ·right
    rw [if_pos hpT,if_neg hqT,sub_zero]
    exact hrel p hpT q hqS hqT hpH hqH
  ·by_cases hqT:q∈T
   ·right
    rw [if_neg hpT,if_pos hqT,zero_sub,inner_neg_right,←inner_neg_left,neg_sub]
    exact hrel q hqT p hpS hpT hqH hpH
   ·left
    rw [if_neg hpT,if_neg hqT])
 have hdcl:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→(p∈T↔q∈T):=by
  intro p hp q hq hpq
  have h:=hv.2 p hp q hq hpq
  by_cases hpT:p∈T
  ·by_cases hqT:q∈T
   ·exact ⟨fun _=>hqT,fun _=>hpT⟩
   ·rw [if_pos hpT,if_neg hqT] at h
    exact absurd h hc
  ·by_cases hqT:q∈T
   ·rw [if_neg hpT,if_pos hqT] at h
    exact absurd h.symm hc
   ·exact ⟨fun h'=>absurd h' hpT,fun h'=>absurd h' hqT⟩
 obtain ⟨t₁,ht₁A,ht₁⟩:=DW (hTY ht₀)
 have ht₀A:=hTA t₀ ht₀
 obtain ⟨a,haT,a',ha'A,haa'⟩:=D6 hA
  (S:=T) (fun p hp=>hTA p hp) (fun p hp q hq hpq=>(hcl p (hTA p hp) q hq hpq).mp hp)
  ⟨t₀,ht₀,t₁,(hcl t₀ ht₀A t₁ (Ih A ht₁A) ht₁).mp ht₀,ht₁⟩
 have haA:=hTA a haT
 have ha'T:a'∈T:=(hdcl a haA a' ha'A haa').mp haT
 obtain ⟨s₁,hs₁S,hs₁⟩:=DW hs₀
 have hs₀A:=Ih A hs₀
 have hs₁A:=Ih A hs₁S
 have hU:∀p:ℝ²,p∈(skeleton A).filter (fun p=>p∉T)↔p∈skeleton A∧p∉T:=
  fun p=>Finset.mem_filter
 obtain ⟨b,hbU,b',hb'A,hbb'⟩:=D6 hA
  (S:=(skeleton A).filter (fun p=>p∉T))
  (fun p hp=>Ih A ((hU p).1 hp).1)
  (fun p hp q hq hpq=>by
    obtain ⟨hpS,hpT⟩:=(hU p).1 hp
    have hpA:=Ih A hpS
    exact (hU q).2 ⟨(GK hpA hq hpq).2,
     fun h=>hpT ((hcl p hpA q hq hpq).mpr h)⟩)
  ⟨s₀,(hU s₀).2 ⟨hs₀,hs₀T⟩,s₁,(hU s₁).2 ⟨hs₁S,
    fun h=>hs₀T ((hcl s₀ hs₀A s₁ hs₁A hs₁).mpr h)⟩,hs₁⟩
 obtain ⟨hbS,hbT⟩:=(hU b).1 hbU
 have hbA:=Ih A hbS
 have hb'T:b'∉T:=fun h=>hbT ((hdcl b hbA b' hb'A hbb').mpr h)
 have hb'S:b'∈skeleton A:=(GJ hA hbA hb'A hbb').2
 have haH:a∈Erdos99.EY (skeleton A):=
  (GC hA).mpr ⟨haA,a',ha'A,haa'⟩
 have ha'H:a'∈Erdos99.EY (skeleton A):=
  (GC hA).mpr ⟨ha'A,a,haA,by rw [dist_comm];exact haa'⟩
 have hbH:b∈Erdos99.EY (skeleton A):=
  (GC hA).mpr ⟨hbA,b',hb'A,hbb'⟩
 have hb'H:b'∈Erdos99.EY (skeleton A):=
  (GC hA).mpr ⟨hb'A,b,hbA,by rw [dist_comm];exact hbb'⟩
 exact Gg haa' hbb' (hbound a haA b hbA) (hbound a haA b' hb'A)
  (hbound a' ha'A b hbA) (hbound a' ha'A b' hb'A)
  (hrel a haT b hbS hbT haH hbH) (hrel a haT b' hb'S hb'T haH hb'H)
  (hrel a' ha'T b hbS hbT ha'H hbH) (hrel a' ha'T b' hb'S hb'T ha'H hb'H)
lemma GQ {X:Finset ℝ²} {p q:ℝ²}:
  s(p,q)∈Erdos99.JU X↔p∈X∧q∈X∧dist p q=1:=by
 simp only [Erdos99.JU,Finset.mem_image,Finset.mem_filter,Finset.mem_product]
 constructor
 ·rintro ⟨z,⟨⟨h1,h2⟩,h3⟩,hz⟩
  rcases Sym2.eq_iff.mp hz with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact ⟨h1,h2,h3⟩
  ·exact ⟨h2,h1,(dist_comm _ _).trans h3⟩
 ·rintro ⟨hp,hq,hpq⟩
  exact ⟨(p,q),⟨⟨hp,hq⟩,hpq⟩,rfl⟩
noncomputable def CO:Sym2 ℝ²→((ℝ²→ℝ²) →ₗ[ℝ] ℝ):=
 Sym2.lift ⟨fun p q=>CN p q,fun p q=>LinearMap.ext fun v=>CR q p v⟩
lemma CP (p q:ℝ²) (v:ℝ²→ℝ²):
  CO s(p,q) v= ⟪p-q,v p-v q⟫_ℝ:=by
 rw [CO,Sym2.lift_mk]
 exact CQ p q v
lemma GO {X:Finset ℝ²} {p q:ℝ²} (hp:p∈X) (hq:q∈X) (hne:p≠q)
  (hpq:dist p q=Erdos99.diam X):s(p,q)∈Erdos99.Bu X:=by
 simp only [Erdos99.Bu,Finset.mem_image,Finset.mem_filter,Finset.mem_product]
 exact ⟨(p,q),⟨⟨hp,hq⟩,hne,hpq⟩,rfl⟩
def AJ (A:Finset ℝ²) (v:ℝ²→ℝ²):Prop:=
 (∀ p∈A,∀q∈A,dist p q=1→ ⟪p-q,v p-v q⟫_ℝ=0)∧
   ∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ ⟪p-q,v p-v q⟫_ℝ=0
def AF (A:Finset ℝ²):Prop:=
 ∃lam mu:ℝ²→ℝ²→ℝ,
  (∀ x y,0≤lam x y)∧(∀ x y,0≤ mu x y)∧
  (∀ x y,lam x y=lam y x)∧(∀ x y,mu x y=mu y x)∧
  (∀ x y,dist x y≠1→lam x y=0)∧
  (∀ x y,dist x y≠diam (A:Set ℝ²)→mu x y=0)∧
  (∀ x∈A,∀y∈A,dist x y=1→0<lam x y)∧
  (∀ x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→0< mu x y)∧
  ∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)
def Ac (A:Finset ℝ²):Prop:=
 ∀lam mu:ℝ²→ℝ²→ℝ,(∀ x y,0≤lam x y)→(∀ x y,0≤ mu x y)→
  (∀ x y,lam x y=lam y x)→(∀ x y,mu x y=mu y x)→
  (∀ x y,dist x y≠1→lam x y=0)→
  (∀ x y,dist x y≠diam (A:Set ℝ²)→mu x y=0)→
  (∀ x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y))→
  ∀z:ℝ²→ℝ²,∑x∈A,∑y∈A,mu x y*‖z x-z y‖^2≤
   ∑x∈A,∑y∈A,lam x y*‖z x-z y‖^2
def AX (A:Finset ℝ²):Prop:=
 ∀v:ℝ²→ℝ²,
  (∀ x∈A,∀y∈A,dist x y=1→0≤ ⟪x-y,v x-v y⟫_ℝ)→
  (∀ x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→ ⟪x-y,v x-v y⟫_ℝ≤0)→
  ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo (0:ℝ) δ,∃z:ℝ²→ℝ²,
   (∀ x∈A,‖z x-t•v x‖≤M*t^2)∧
   (∀ x∈A,∀y∈A,dist x y=1→1≤dist (x+z x) (y+z y))∧
   (∀ x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→
     dist (x+z x) (y+z y)≤diam (A:Set ℝ²))
lemma FL {a C δ:ℝ} (hδ:0<δ)
  (h:∀t:ℝ,0<t→t<δ→a≤C*t):a≤0:=by
 by_contra hneg
 have ha:0<a:=not_le.mp hneg
 have hC:0< max C 1:=lt_of_lt_of_le one_pos (le_max_right C 1)
 have hC':max C 1≠0:=hC.ne'
 have ht0:0< min (δ/2) (a/(2*max C 1)):=
  lt_min (half_pos hδ) (div_pos ha (mul_pos two_pos hC))
 have ht1:min (δ/2) (a/(2*max C 1))<δ:=
  lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
 have h1:=h _ ht0 ht1
 have h2:C*min (δ/2) (a/(2*max C 1))≤ max C 1*min (δ/2) (a/(2*max C 1)):=
  mul_le_mul_of_nonneg_right (le_max_left C 1) ht0.le
 have h3:max C 1*min (δ/2) (a/(2*max C 1))≤ max C 1*(a/(2*max C 1)):=
  mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
 have h4:max C 1*(a/(2*max C 1))=a/2:=by
  field_simp
 linarith
lemma Cn {b c:ℝ} (h:∀s:ℝ,0≤ s*(2*b)+s^2*c):
  b=0:=by
 have hpos:0< |c| +1:=by positivity
 have ht0:0<(|c| +1)⁻¹:=inv_pos.mpr hpos
 have ht1:(|c| +1)⁻¹*(|c| +1)=1:=inv_mul_cancel₀ hpos.ne'
 have h1:=h (-b*(|c| +1)⁻¹)
 have h3:(-b*(|c| +1)⁻¹)^2*c≤(-b*(|c| +1)⁻¹)^2* |c| :=
  mul_le_mul_of_nonneg_left (le_abs_self c) (sq_nonneg _)
 have key:(-b*(|c| +1)⁻¹)*(2*b)+(-b*(|c| +1)⁻¹)^2* |c| =
   -((|c| +1)⁻¹*b^2*(1+(|c| +1)⁻¹)):=by
  linear_combination (b^2*(|c| +1)⁻¹)*ht1
 by_contra hb
 have hb2:0<b^2:=lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 hb))
 have h4:0<(|c| +1)⁻¹*b^2*(1+(|c| +1)⁻¹):=
  mul_pos (mul_pos ht0 hb2) (by linarith)
 linarith
noncomputable def Im (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z w:ℝ²→ℝ²):ℝ:=
 ∑p∈A ×ˢ A,ω p.1 p.2* ⟪z p.1-z p.2,w p.1-w p.2⟫_ℝ
lemma Io (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z w:ℝ²→ℝ²) (s:ℝ):
  Im A ω (z+s•w) (z+s•w)=
   Im A ω z z+(s*(2*Im A ω z w)+s^2*Im A ω w w):=by
 unfold Im
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun p _=>?_
 have h1:(z+s•w) p.1-(z+s•w) p.2=(z p.1-z p.2)+s•(w p.1-w p.2):=by
  simp only [Pi.add_apply,Pi.smul_apply,smul_sub]
  abel
 rw [h1]
 simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
 rw [real_inner_comm (z p.1-z p.2) (w p.1-w p.2)]
 ring
lemma Iq {A:Finset ℝ²} {ω:ℝ²→ℝ²→ℝ}
  (hpsd:∀z:ℝ²→ℝ²,0≤ Im A ω z z) {z:ℝ²→ℝ²}
  (hz:Im A ω z z=0) (w:ℝ²→ℝ²):Im A ω z w=0:=by
 refine Cn (c:=Im A ω w w) fun s=>?_
 have h:=hpsd (z+s•w)
 rw [Io,hz,zero_add] at h
 exact h
lemma JC {A:Finset ℝ²} {ω:ℝ²→ℝ²→ℝ} (hsymm:∀x y,ω x y=ω y x)
  (heq:∀x∈A,∑y∈A,ω x y•(x-y)=0) (z:ℝ²→ℝ²):
  ∑p∈A ×ˢ A,ω p.1 p.2* ⟪p.1-p.2,z p.1-z p.2⟫_ℝ=0:=by
 have hx:∀x∈A,∑y∈A,ω x y* ⟪x-y,z x⟫_ℝ=0:=by
  intro x hx
  have h:=congrArg (fun u:ℝ²=> ⟪u,z x⟫_ℝ) (heq x hx)
  simp only [sum_inner,real_inner_smul_left,inner_zero_left] at h
  exact h
 have h1:∑p∈A ×ˢ A,ω p.1 p.2* ⟪p.1-p.2,z p.1⟫_ℝ=0:=by
  rw [Finset.sum_product]
  exact Finset.sum_eq_zero fun x hx'=>hx x hx'
 have h2:∑p∈A ×ˢ A,ω p.1 p.2* ⟪p.1-p.2,z p.2⟫_ℝ=0:=by
  rw [Finset.sum_product_right]
  refine Finset.sum_eq_zero fun y hy=>?_
  have h:=hx y hy
  have h':∑x∈A,ω x y* ⟪x-y,z y⟫_ℝ=-∑ x∈A,ω y x* ⟪y-x,z y⟫_ℝ:=by
   rw [←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun x _=>?_
   rw [hsymm x y,←neg_sub y x,inner_neg_left,mul_neg]
  rw [h] at h'
  rw [neg_zero] at h'
  exact h'
 have h3:∑p∈A ×ˢ A,ω p.1 p.2* ⟪p.1-p.2,z p.1-z p.2⟫_ℝ=
   ∑p∈A ×ˢ A,ω p.1 p.2* ⟪p.1-p.2,z p.1⟫_ℝ-
    ∑p∈A ×ˢ A,ω p.1 p.2* ⟪p.1-p.2,z p.2⟫_ℝ:=by
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _=>by rw [inner_sub_right,mul_sub]
 rw [h3,h1,h2,sub_zero]
lemma J0 {α:Type*} (E:Finset (α×α)) (T:Finset (Sym2 α))
  (hT:∀e:Sym2 α,e∈T↔∃z∈E,s(z.1,z.2)=e)
  (hswap:∀z∈E,z.swap∈E) (hne:∀z∈E,z.1≠z.2) (f:Sym2 α→ℝ):
  ∑z∈E,f s(z.1,z.2)=2*∑e∈T,f e:=by
 classical
 have hTE:T=E.image (fun z:α×α=>s(z.1,z.2)):=by
  ext e
  rw [hT,Finset.mem_image]
 rw [hTE,Finset.mul_sum]
 symm
 refine Finset.sum_image' (fun z:α×α=>f s(z.1,z.2)) fun z hz=>?_
 have hfilter:∀inst:DecidablePred fun j:α×α=>s(j.1,j.2)=s(z.1,z.2),
   @Finset.filter _ (fun j:α×α=>s(j.1,j.2)=s(z.1,z.2)) inst E={z,z.swap}:=by
  intro inst
  ext j
  rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff]
  constructor
  ·rintro ⟨-,h | h⟩
   ·exact Or.inl (Prod.ext h.1 h.2)
   ·exact Or.inr (Prod.ext h.1 h.2)
  ·rintro (h | h)
   ·rw [h]
    exact ⟨hz,Or.inl ⟨rfl,rfl⟩⟩
   ·rw [h]
    exact ⟨hswap z hz,Or.inr ⟨rfl,rfl⟩⟩
 have hzs:z≠z.swap:=fun h=>hne z hz (congrArg Prod.fst h)
 have h2:s(z.swap.1,z.swap.2)=s(z.1,z.2):=Sym2.eq_swap
 rw [hfilter,Finset.sum_pair hzs,h2]
 ring
noncomputable def Hs:ℝ² →ₗ[ℝ] ℝ² where
 toFun x:= !₂[-x 1,x 0]
 map_add' x y:=by
  ext i
  fin_cases i<;>simp [add_comm]
 map_smul' c x:=by
  ext i
  fin_cases i<;>simp
lemma Hu (x:ℝ²):Hs x 0=-x 1:=rfl
lemma Ht (x:ℝ²):Hs x 1=x 0:=rfl
lemma Ex (d y x:ℝ²):
  ⟪d,d⟫_ℝ * ⟪y,Hs x⟫_ℝ=
   ⟪d,y⟫_ℝ * ⟪d,Hs x⟫_ℝ- ⟪d,Hs y⟫_ℝ * ⟪d,x⟫_ℝ:=by
 simp only [Ej,Hu,Ht]
 ring
lemma Ck {d y:ℝ²} (hd:d≠0) (h1: ⟪d,y⟫_ℝ=0)
  (h2: ⟪d,Hs y⟫_ℝ=0):y=0:=by
 have hdd:0< ⟪d,d⟫_ℝ:=by
  rw [real_inner_self_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hd) 2
 rw [Ej] at h1 h2 hdd
 rw [Hu,Ht] at h2
 have hy0:y 0=0:=by
  have h:(d 0*d 0+d 1*d 1)*y 0=0:=by
   linear_combination d 0*h1+d 1*h2
  exact (mul_eq_zero.mp h).resolve_left hdd.ne'
 have hy1:y 1=0:=by
  have h:(d 0*d 0+d 1*d 1)*y 1=0:=by
   linear_combination d 1*h1-d 0*h2
  exact (mul_eq_zero.mp h).resolve_left hdd.ne'
 ext i
 fin_cases i
 ·exact hy0
 ·exact hy1
noncomputable def JO (e:Sym2 ℝ²):(ℝ²→ℝ²) →ₗ[ℝ] ℝ:=
 (CO e).comp (Hs.compLeft ℝ²)
lemma JP (p q:ℝ²) (v:ℝ²→ℝ²):
  JO s(p,q) v= ⟪p-q,Hs (v p-v q)⟫_ℝ:=by
 rw [JO,LinearMap.comp_apply,CP,map_sub Hs (v p) (v q)]
 rfl
lemma G8 {X:Finset ℝ²} {e:Sym2 ℝ²}:
  e∈Erdos99.Bu X↔∃z:ℝ²×ℝ²,
   ((z.1∈X∧z.2∈X)∧z.1≠z.2∧dist z.1 z.2=diam (X:Set ℝ²))∧s(z.1,z.2)=e:=by
 have h:e∈Erdos99.Bu X↔∃z:ℝ²×ℝ²,
   ((z.1∈X∧z.2∈X)∧z.1≠z.2∧dist z.1 z.2=Erdos99.diam X)∧s(z.1,z.2)=e:=by
  simp only [Erdos99.Bu,Finset.mem_image,Finset.mem_filter,Finset.mem_product]
 exact h
lemma JR {A:Finset ℝ²} {lam:ℝ²→ℝ²→ℝ} {c:Sym2 ℝ²→ℝ}
  (hc:∀p q,c s(p,q)=lam p q) (hlam1:∀x y,dist x y≠1→lam x y=0)
  {f:ℝ²→ℝ²} (hf:∀p∈A,∀q∈A,dist p q=1→ ⟪p-q,f p-f q⟫_ℝ=0)
  (g:ℝ²→ℝ²):
  2*∑e∈Erdos99.JU A,-c e*JO e f*CO e g=
   ∑z∈A ×ˢ A,lam z.1 z.2*
    ⟪f z.1-f z.2,Hs (g z.1)-Hs (g z.2)⟫_ℝ:=by
 classical
 have hsum:=J0
  ((A ×ˢ A).filter (fun z:ℝ²×ℝ²=>dist z.1 z.2=1)) (Erdos99.JU A)
  (fun e=>by
    simp only [Erdos99.JU,Finset.mem_image,Finset.mem_filter,Finset.mem_product])
  (fun z hz=>by
    obtain ⟨hzA,hz1⟩:=Finset.mem_filter.mp hz
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hzA
    exact Finset.mem_filter.mpr
     ⟨Finset.mem_product.mpr ⟨h2,h1⟩,(dist_comm _ _).trans hz1⟩)
  (fun z hz h=>by
    have hz1:=(Finset.mem_filter.mp hz).2
    rw [h,dist_self] at hz1
    exact zero_ne_one hz1)
  (fun e=>-c e*JO e f*CO e g)
 have hfilt:∑z∈A ×ˢ A,lam z.1 z.2*
       ⟪f z.1-f z.2,Hs (g z.1)-Hs (g z.2)⟫_ℝ=
   ∑z∈(A ×ˢ A).filter (fun z:ℝ²×ℝ²=>dist z.1 z.2=1),lam z.1 z.2*
    ⟪f z.1-f z.2,Hs (g z.1)-Hs (g z.2)⟫_ℝ:=by
  refine (Finset.sum_filter_of_ne fun z _ hne=>?_).symm
  by_contra h1
  exact hne (by rw [hlam1 z.1 z.2 h1,zero_mul])
 rw [←hsum,hfilt]
 refine Finset.sum_congr rfl fun z hz=>?_
 obtain ⟨hzA,hz1⟩:=Finset.mem_filter.mp hz
 obtain ⟨hz1A,hz2A⟩:=Finset.mem_product.mp hzA
 have hid:=Ex (z.1-z.2) (f z.1-f z.2) (g z.1-g z.2)
 have hdd: ⟪z.1-z.2,z.1-z.2⟫_ℝ=1:=by
  rw [real_inner_self_eq_norm_sq,←dist_eq_norm,hz1,one_pow]
 rw [hdd,hf z.1 hz1A z.2 hz2A hz1,one_mul,zero_mul,zero_sub,
  map_sub Hs (g z.1) (g z.2)] at hid
 rw [hc,JP,CP,hid]
 ring
lemma JQ {A:Finset ℝ²} {mu:ℝ²→ℝ²→ℝ} {c:Sym2 ℝ²→ℝ}
  (hc:∀p q,c s(p,q)=mu p q)
  (hmuD:∀x y,dist x y≠diam (A:Set ℝ²)→mu x y=0) (hD:0<diam (A:Set ℝ²))
  {f:ℝ²→ℝ²}
  (hf:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→ ⟪p-q,f p-f q⟫_ℝ=0)
  (g:ℝ²→ℝ²):
  2*∑e∈Erdos99.Bu A,
    c e/diam (A:Set ℝ²)^2*JO e f*CO e g=
   -∑ z∈A ×ˢ A,mu z.1 z.2*
    ⟪f z.1-f z.2,Hs (g z.1)-Hs (g z.2)⟫_ℝ:=by
 classical
 have hsum:=J0
  ((A ×ˢ A).filter (fun z:ℝ²×ℝ²=>z.1≠z.2∧dist z.1 z.2=diam (A:Set ℝ²)))
  (Erdos99.Bu A)
  (fun e=>by
    rw [G8]
    simp only [Finset.mem_filter,Finset.mem_product])
  (fun z hz=>by
    obtain ⟨hzA,hne,hz1⟩:=Finset.mem_filter.mp hz
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hzA
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,h1⟩,fun h=>hne h.symm,
     (dist_comm _ _).trans hz1⟩)
  (fun z hz=>(Finset.mem_filter.mp hz).2.1)
  (fun e=>c e/diam (A:Set ℝ²)^2*JO e f*CO e g)
 have hfilt:∑z∈A ×ˢ A,-(mu z.1 z.2*
       ⟪f z.1-f z.2,Hs (g z.1)-Hs (g z.2)⟫_ℝ)=
   ∑z∈(A ×ˢ A).filter
     (fun z:ℝ²×ℝ²=>z.1≠z.2∧dist z.1 z.2=diam (A:Set ℝ²)),
    -(mu z.1 z.2* ⟪f z.1-f z.2,Hs (g z.1)-Hs (g z.2)⟫_ℝ):=by
  refine (Finset.sum_filter_of_ne fun z _ hne=>?_).symm
  have hmu:mu z.1 z.2≠0:=fun h=>hne (by rw [h,zero_mul,neg_zero])
  have hd:dist z.1 z.2=diam (A:Set ℝ²):=by
   by_contra h1
   exact hmu (hmuD z.1 z.2 h1)
  refine ⟨fun h=>?_,hd⟩
  rw [h,dist_self] at hd
  exact hD.ne hd
 rw [←hsum,←Finset.sum_neg_distrib,hfilt]
 refine Finset.sum_congr rfl fun z hz=>?_
 obtain ⟨hzA,-,hz1⟩:=Finset.mem_filter.mp hz
 obtain ⟨hz1A,hz2A⟩:=Finset.mem_product.mp hzA
 have hid:=Ex (z.1-z.2) (f z.1-f z.2) (g z.1-g z.2)
 have hdd: ⟪z.1-z.2,z.1-z.2⟫_ℝ=diam (A:Set ℝ²)^2:=by
  rw [real_inner_self_eq_norm_sq,←dist_eq_norm,hz1]
 rw [hdd,hf z.1 hz1A z.2 hz2A hz1,zero_mul,zero_sub,
  map_sub Hs (g z.1) (g z.2)] at hid
 have hDD:diam (A:Set ℝ²)^2≠0:=pow_ne_zero 2 hD.ne'
 rw [hc,JP,CP,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff hDD]
 linear_combination mu z.1 z.2*hid
lemma It {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  {ω:ℝ²→ℝ²→ℝ} (hsymm:∀x y,ω x y=ω y x)
  (hsupp:∀x y,dist x y≠1→dist x y≠diam (A:Set ℝ²)→ω x y=0)
  (heq:∀x∈A,∑y∈A,ω x y•(x-y)=0)
  {δ:ℝ} (hδ:AK A δ) {z:ℝ²→ℝ²} (hz:∀x∈A,‖z x‖<δ/4)
  (hU:∀x∈A,∀y∈A,dist x y=1→1≤dist (x+z x) (y+z y))
  (hT:∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→
    dist (x+z x) (y+z y)≤diam (A:Set ℝ²)):
  Im A ω z z=0:=by
 have hD:0<diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (Gu hA.1.2.1)
 have hf:∀p∈A,dist (p+z p) p<δ/4:=by
  intro p hp
  rw [dist_eq_norm,add_sub_cancel_left]
  exact hz p hp
 have hlock:=(Fv hA hδ (fun x=>x+z x) hf).mp
  ⟨fun p hp q hq hne=>by
     by_cases h1:dist p q=1
     ·exact hU p hp q hq h1
     ·exact (hδ.Gw (f:=fun x=>x+z x) hf hp hq hne h1).le,
    fun p hp q hq=>by
     by_cases hne:p=q
     ·rw [hne,dist_self]
      exact hD.le
     ·by_cases h1:dist p q=diam (A:Set ℝ²)
      ·exact hT p hp q hq h1
      ·exact (hδ.C6 (f:=fun x=>x+z x) hf hp hq hne h1).le⟩
 have hu:∀p∈A,∀q∈A,dist p q=1→dist (p+z p) (q+z q)=1:=hlock.1
 have hd:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→
  dist (p+z p) (q+z q)=diam (A:Set ℝ²):=hlock.2
 have hterm:∀p∈A ×ˢ A,ω p.1 p.2* ⟪z p.1-z p.2,z p.1-z p.2⟫_ℝ=
   -2*(ω p.1 p.2* ⟪p.1-p.2,z p.1-z p.2⟫_ℝ):=by
  intro p hp
  obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
  by_cases h1:dist p.1 p.2=1∨dist p.1 p.2=diam (A:Set ℝ²)
  ·have hlen:dist (p.1+z p.1) (p.2+z p.2)=dist p.1 p.2:=by
    rcases h1 with h1 | h1
    ·rw [h1]
     exact hu p.1 hp1 p.2 hp2 h1
    ·rw [h1]
     exact hd p.1 hp1 p.2 hp2 h1
   have hsq:‖(p.1-p.2)+(z p.1-z p.2)‖^2=‖p.1-p.2‖^2:=by
    have h2:(p.1-p.2)+(z p.1-z p.2)=(p.1+z p.1)-(p.2+z p.2):=by abel
    rw [h2,←dist_eq_norm,←dist_eq_norm,hlen]
   rw [norm_add_sq_real] at hsq
   rw [real_inner_self_eq_norm_sq]
   linear_combination ω p.1 p.2*hsq
  ·have h0:ω p.1 p.2=0:=
    hsupp p.1 p.2 (fun h=>h1 (Or.inl h)) (fun h=>h1 (Or.inr h))
   rw [h0,zero_mul,zero_mul,mul_zero]
 unfold Im
 rw [Finset.sum_congr rfl hterm,←Finset.mul_sum,JC hsymm heq z,
  mul_zero]
lemma Ip (A:Finset ℝ²) (ω:ℝ²→ℝ²→ℝ) (z v w:ℝ²→ℝ²) (t:ℝ):
  Im A ω z w=
   t*Im A ω v w+Im A ω (fun x=>z x-t•v x) w:=by
 unfold Im
 rw [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun p _=>?_
 have h1:z p.1-t•v p.1-(z p.2-t•v p.2)=
   (z p.1-z p.2)-t•(v p.1-v p.2):=by
  rw [smul_sub]
  abel
 beta_reduce
 rw [h1,inner_sub_left (z p.1-z p.2) (t•(v p.1-v p.2)) (w p.1-w p.2),
  real_inner_smul_left]
 ring
theorem Ir {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  (hext:AX A) {ω:ℝ²→ℝ²→ℝ} (hsymm:∀x y,ω x y=ω y x)
  (hsupp:∀x y,dist x y≠1→dist x y≠diam (A:Set ℝ²)→ω x y=0)
  (heq:∀x∈A,∑y∈A,ω x y•(x-y)=0)
  (hpsd:∀z:ℝ²→ℝ²,0≤ Im A ω z z)
  {v:ℝ²→ℝ²} (hv:AJ A v) (w:ℝ²→ℝ²):Im A ω v w=0:=by
 obtain ⟨M,δ₁,hδ₁,hz⟩:=hext v (fun x hx y hy hxy=>(hv.1 x hx y hy hxy).ge)
  (fun x hx y hy hxy=>(hv.2 x hx y hy hxy).le)
 obtain ⟨δ,hδ⟩:=DF hA.1.2.1.1
 obtain ⟨N,hN⟩:∃N:ℝ,N=∑x∈A,‖v x‖:=⟨_,rfl⟩
 obtain ⟨K,hK⟩:∃K:ℝ,K=∑p∈A ×ˢ A, |ω p.1 p.2| *‖w p.1-w p.2‖:=⟨_,rfl⟩
 have hN0:0≤N:=by
  rw [hN]
  exact Finset.sum_nonneg fun x _=>norm_nonneg _
 have hc:0< |M| +N+1:=by linarith [abs_nonneg M]
 have hδ₂:0< min δ₁ (min 1 (δ/(4*(|M| +N+1)))):=
  lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mul_pos four_pos hc)))
 have hbound:∀t:ℝ,0<t→t< min δ₁ (min 1 (δ/(4*(|M| +N+1))))→
   |Im A ω v w| ≤(2*M*K)*t:=by
  intro t ht0 ht
  have ht1:t<δ₁:=lt_of_lt_of_le ht (min_le_left _ _)
  have ht2:t<1:=lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht3:t<δ/(4*(|M| +N+1)):=
   lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z,hzv,hzU,hzT⟩:=hz t ⟨ht0,ht1⟩
  have hsmall:∀x∈A,‖z x‖<δ/4:=by
   intro x hx
   have h1:‖z x‖≤‖z x-t•v x‖+‖t•v x‖:=by
    have h:=norm_add_le (z x-t•v x) (t•v x)
    rw [sub_add_cancel] at h
    exact h
   have h2:‖t•v x‖=t*‖v x‖:=by
    rw [norm_smul,Real.norm_of_nonneg ht0.le]
   have h3:‖v x‖≤N:=by
    rw [hN]
    exact Finset.single_le_sum (f:=fun x=>‖v x‖) (fun y _=>norm_nonneg _) hx
   have h4:M*t^2≤ |M| *t:=by
    have h5:t^2≤t:=by nlinarith
    exact (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)).trans
     (mul_le_mul_of_nonneg_left h5 (abs_nonneg M))
   have h6:t*‖v x‖≤t*N:=mul_le_mul_of_nonneg_left h3 ht0.le
   have h7:t*(4*(|M| +N+1))<δ:=(lt_div_iff₀ (mul_pos four_pos hc)).mp ht3
   have h8:=hzv x hx
   rw [h2] at h1
   linarith
  have hzz:Im A ω z z=0:=
   It hA hsymm hsupp heq hδ hsmall hzU hzT
  have hzw:Im A ω z w=0:=Iq hpsd hzz w
  have hsplit:=Ip A ω z v w t
  rw [hzw] at hsplit
  have hr: |Im A ω (fun x=>z x-t•v x) w| ≤2*(M*t^2)*K:=by
   unfold Im
   refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
   rw [hK,Finset.mul_sum]
   refine Finset.sum_le_sum fun p hp=>?_
   obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
   beta_reduce
   rw [abs_mul]
   have h1: |⟪z p.1-t•v p.1-(z p.2-t•v p.2),w p.1-w p.2⟫_ℝ| ≤
     ‖z p.1-t•v p.1-(z p.2-t•v p.2)‖*‖w p.1-w p.2‖:=
    abs_real_inner_le_norm _ _
   have h2:‖z p.1-t•v p.1-(z p.2-t•v p.2)‖≤2*(M*t^2):=by
    have h:=norm_sub_le (z p.1-t•v p.1) (z p.2-t•v p.2)
    linarith [hzv p.1 hp1,hzv p.2 hp2]
   have h3: |ω p.1 p.2| * |⟪z p.1-t•v p.1-(z p.2-t•v p.2),w p.1-w p.2⟫_ℝ| ≤
     |ω p.1 p.2| *(2*(M*t^2)*‖w p.1-w p.2‖):=
    mul_le_mul_of_nonneg_left
     (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (abs_nonneg _)
   have h4: |ω p.1 p.2| *(2*(M*t^2)*‖w p.1-w p.2‖)=
    2*(M*t^2)*(|ω p.1 p.2| *‖w p.1-w p.2‖):=by ring
   rw [←h4]
   exact h3
  have h5: |t*Im A ω v w| =t* |Im A ω v w| :=by
   rw [abs_mul,abs_of_pos ht0]
  have h6:t*Im A ω v w=-Im A ω (fun x=>z x-t•v x) w:=by
   linarith
  have h7:t* |Im A ω v w| ≤t*((2*M*K)*t):=by
   rw [←h5,h6,abs_neg]
   have h8:t*((2*M*K)*t)=2*(M*t^2)*K:=by ring
   rw [h8]
   exact hr
  exact le_of_mul_le_mul_left h7 ht0
 exact abs_nonpos_iff.mp (FL hδ₂ hbound)
theorem EA {ι V V':Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup V'] [Module ℝ V'] [FiniteDimensional ℝ V'] (s:Finset ι)
  (a Φ:ι→V →ₗ[ℝ] ℝ) (g:V →ₗ[ℝ] V')
  (h1:∀v:V,(∀ e∈s,a e v=0)→∀u:V,∑e∈s,Φ e v*a e u=0)
  (h2:∀v:V,(∀ e∈s,a e v=0)→(∀ e∈s,Φ e v=0)→ g v=0→v=0):
  Module.finrank ℝ V≤Module.finrank ℝ V'+s.card:=by
 classical
 obtain ⟨B,hB⟩:∃B:Submodule ℝ V,∀v:V,v∈B↔∀e∈s,a e v=0:=
  ⟨⨅ e∈s,LinearMap.ker (a e),fun v=>by
    simp only [Submodule.mem_iInf,LinearMap.mem_ker]⟩
 obtain ⟨π,hπ⟩:=LinearMap.exists_leftInverse_of_injective B.subtype
  (Submodule.ker_subtype B)
 have hπB:∀v:V,∀e∈s,a e (π v:V)=0:=fun v=>(hB _).mp (π v).2
 have hπid:∀v:V,(∀ e∈s,a e v=0)→((π v:B):V)=v:=by
  intro v hv
  exact congrArg Subtype.val (LinearMap.congr_fun hπ ⟨v,(hB v).mpr hv⟩)
 refine E9 s (fun e=>a e+(Φ e).comp (B.subtype.comp π))
  (g.comp (B.subtype.comp π)) ?_
 intro v hv hgv
 have hv':∀e∈s,a e v=-Φ e (π v:V):=by
  intro e he
  have h:a e v+Φ e (π v:V)=0:=hv e he
  linarith
 have hsq:∑e∈s,a e v*a e v=0:=by
  have h:=h1 (π v:V) (hπB v) v
  have h':∑e∈s,a e v*a e v=-∑ e∈s,Φ e (π v:V)*a e v:=by
   rw [←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun e he=>?_
   rw [hv' e he]
   ring
  rw [h',h,neg_zero]
 have ha0:∀e∈s,a e v=0:=by
  intro e he
  exact mul_self_eq_zero.mp
   ((Finset.sum_eq_zero_iff_of_nonneg fun e _=>mul_self_nonneg (a e v)).mp hsq e he)
 have hπv:=hπid v ha0
 have hΦ0:∀e∈s,Φ e v=0:=by
  intro e he
  have h:=hv' e he
  rw [hπv,ha0 e he] at h
  linarith
 refine h2 v ha0 hΦ0 ?_
 have h:g (π v:V)=0:=hgv
 rw [hπv] at h
 exact h
theorem Ie {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  (hsign:Ac A) (hext:AX A)
  (lam mu:ℝ²→ℝ²→ℝ) (hlam0:∀x y,0≤lam x y) (hmu0:∀x y,0≤ mu x y)
  (hlams:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hlam1:∀x y,dist x y≠1→lam x y=0)
  (hmuD:∀x y,dist x y≠diam (A:Set ℝ²)→mu x y=0)
  (hlampos:∀x∈A,∀y∈A,dist x y=1→0<lam x y)
  (heq:∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)):
  2*(skeleton A).card≤
   (Erdos99.JU (skeleton A)).card+(Erdos99.Bu (skeleton A)).card+2:=by
 classical
 have hD:0<diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (Gu hA.1.2.1)
 obtain ⟨p₀,hp₀,q₀,hq₀,hpq₀⟩:=hA.1.2.1.2
 obtain ⟨hp₀S,-⟩:=GK hp₀ hq₀ hpq₀
 obtain ⟨L,hL1,-⟩:=exists_extension (ι:=skeleton A) (M:=ℝ²) (skeleton A) id
 obtain ⟨ω,hω⟩:∃ω:ℝ²→ℝ²→ℝ,∀x y,ω x y=lam x y-mu x y:=
  ⟨fun x y=>lam x y-mu x y,fun _ _=>rfl⟩
 have hsymm:∀x y,ω x y=ω y x:=fun x y=>by
  rw [hω,hω,hlams x y,hmus x y]
 have hsupp:∀x y,dist x y≠1→dist x y≠diam (A:Set ℝ²)→ω x y=0:=
  fun x y h1 h2=>by rw [hω,hlam1 x y h1,hmuD x y h2,sub_zero]
 have heqω:∀x∈A,∑y∈A,ω x y•(x-y)=0:=by
  intro x hx
  have h:∀y∈A,ω x y•(x-y)=lam x y•(x-y)-mu x y•(x-y):=
   fun y _=>by rw [hω,sub_smul]
  rw [Finset.sum_congr rfl h,Finset.sum_sub_distrib,heq x hx,sub_self]
 have hpsd:∀z:ℝ²→ℝ²,0≤ Im A ω z z:=by
  intro z
  have h:=hsign lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z
  have h2:Im A ω z z=∑x∈A,∑y∈A,lam x y*‖z x-z y‖^2-
    ∑x∈A,∑y∈A,mu x y*‖z x-z y‖^2:=by
   unfold Im
   rw [Finset.sum_product,←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun x _=>?_
   rw [←Finset.sum_sub_distrib]
   refine Finset.sum_congr rfl fun y _=>?_
   dsimp only
   rw [hω,real_inner_self_eq_norm_sq]
   ring
  rw [h2]
  linarith
 have hrowU:∀p∈A,∀q∈A,dist p q=1→
   Sum.inl s(p,q)∈(Erdos99.JU (skeleton A)).disjSum
    (Erdos99.Bu (skeleton A)):=by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=GK hp hq hpq
  exact Finset.inl_mem_disjSum.mpr (GQ.mpr ⟨hpS,hqS,hpq⟩)
 have hrowD:∀p∈A,∀q∈A,dist p q=diam (A:Set ℝ²)→
   Sum.inr s(p,q)∈(Erdos99.JU (skeleton A)).disjSum
    (Erdos99.Bu (skeleton A)):=by
  intro p hp q hq hpq
  obtain ⟨hpS,hqS⟩:=GJ hA hp hq hpq
  have hne:p≠q:=by
   rintro rfl
   rw [dist_self] at hpq
   exact hD.ne hpq
  exact Finset.inr_mem_disjSum.mpr
   (GO hpS hqS hne (hpq.trans (Cd hA).symm))
 obtain ⟨lamS,hlamS⟩:∃c:Sym2 ℝ²→ℝ,∀p q,c s(p,q)=lam p q:=
  ⟨Sym2.lift ⟨lam,hlams⟩,fun p q=>Sym2.lift_mk _ p q⟩
 obtain ⟨muS,hmuS⟩:∃c:Sym2 ℝ²→ℝ,∀p q,c s(p,q)=mu p q:=
  ⟨Sym2.lift ⟨mu,hmus⟩,fun p q=>Sym2.lift_mk _ p q⟩
 obtain ⟨a,haU,haD⟩:∃a:Sym2 ℝ² ⊕ Sym2 ℝ²→((skeleton A→ℝ²) →ₗ[ℝ] ℝ),
   (∀ e u,a (Sum.inl e) u=CO e (L u))∧
     ∀e u,a (Sum.inr e) u=CO e (L u):=
  ⟨Sum.elim (fun e=>(CO e).comp L) (fun e=>(CO e).comp L),
    fun _ _=>rfl,fun _ _=>rfl⟩
 obtain ⟨Φ,hΦU,hΦD⟩:∃Φ:Sym2 ℝ² ⊕ Sym2 ℝ²→((skeleton A→ℝ²) →ₗ[ℝ] ℝ),
   (∀ e u,Φ (Sum.inl e) u=-lamS e*JO e (L u))∧
     ∀e u,Φ (Sum.inr e) u=muS e/diam (A:Set ℝ²)^2*JO e (L u):=
  ⟨Sum.elim (fun e=>(-lamS e)•(JO e).comp L)
    (fun e=>(muS e/diam (A:Set ℝ²)^2)•(JO e).comp L),
    fun _ _=>rfl,fun _ _=>rfl⟩
 have hflex:∀v:skeleton A→ℝ²,
   (∀ e∈(Erdos99.JU (skeleton A)).disjSum (Erdos99.Bu (skeleton A)),
     a e v=0)→AJ A (L v):=by
  intro v hv
  refine ⟨fun p hp q hq hpq=>?_,fun p hp q hq hpq=>?_⟩
  ·have h:=hv _ (hrowU p hp q hq hpq)
   rw [haU,CP] at h
   exact h
  ·have h:=hv _ (hrowD p hp q hq hpq)
   rw [haD,CP] at h
   exact h
 have hcount:=EA
  ((Erdos99.JU (skeleton A)).disjSum (Erdos99.Bu (skeleton A))) a Φ
  (LinearMap.proj (⟨p₀,hp₀S⟩:skeleton A):(skeleton A→ℝ²) →ₗ[ℝ] ℝ²)
  (by
    intro v hv u
    have hfl:=hflex v hv
    rw [Finset.sum_disjSum]
    simp only [haU,haD,hΦU,hΦD]
    rw [JV,Bv hA]
    have h1:=JR hlamS hlam1 hfl.1 (L u)
    have h2:=JQ hmuS hmuD hD hfl.2 (L u)
    have h3:=Ir hA hext hsymm hsupp heqω hpsd hfl
     (fun x=>Hs (L u x))
    have h4:Im A ω (L v) (fun x=>Hs (L u x))=
      ∑z∈A ×ˢ A,lam z.1 z.2*
        ⟪L v z.1-L v z.2,Hs (L u z.1)-Hs (L u z.2)⟫_ℝ-
       ∑z∈A ×ˢ A,mu z.1 z.2*
        ⟪L v z.1-L v z.2,Hs (L u z.1)-Hs (L u z.2)⟫_ℝ:=by
     unfold Im
     rw [←Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun z _=>?_
     rw [hω]
     ring
    linarith)
  (by
    intro v hv hΦv hgv
    have hedge:∀p∈A,∀q∈A,dist p q=1→L v p=L v q:=by
     intro p hp q hq hpq
     have hne:p-q≠0:=by
      intro h0
      rw [sub_eq_zero] at h0
      rw [h0,dist_self] at hpq
      exact zero_ne_one hpq
     have h1:=hv _ (hrowU p hp q hq hpq)
     rw [haU,CP] at h1
     have h2:=hΦv _ (hrowU p hp q hq hpq)
     rw [hΦU,JP,hlamS] at h2
     have h3: ⟪p-q,Hs (L v p-L v q)⟫_ℝ=0:=by
      rcases mul_eq_zero.mp h2 with h | h
      ·exact absurd (neg_eq_zero.mp h) (hlampos p hp q hq hpq).ne'
      ·exact h
     exact sub_eq_zero.mp (Ck hne h1 h3)
    have hconst:∀x y:skeleton A,
      (Erdos99.BA (skeleton A)).Reachable x y→L v x.1=L v y.1:=by
     rintro x y ⟨w⟩
     induction w with
     | nil=>rfl
     | @cons x y z hadj _ ih=>
       have hd:dist (x:ℝ²) y=1:=hadj
       exact (hedge _ (Ih A x.2) _ (Ih A y.2) hd).trans ih
    funext i
    have h:=hconst i ⟨p₀,hp₀S⟩ ((IW hA).preconnected _ _)
    rw [hL1 v i.1 i.2,hL1 v p₀ hp₀S] at h
    exact h.trans hgv)
 rw [E5,Nat.card_eq_fintype_card,Fintype.card_coe,
  finrank_euclideanSpace_fin,Finset.card_disjSum] at hcount
 omega
end E99.Skeleton
end
section
namespace E99.AW
section Basic
open scoped BigOperators Real
open Filter
noncomputable section
open Classical
abbrev AR:=EuclideanSpace ℝ (Fin 2)
def IsSeparated (X:Finset AR):Prop:=
 ∀x∈X,∀y∈X,x≠y→1≤dist x y
def diam (X:Finset AR):ℝ:=Metric.diam (X:Set AR)
lemma dist_le_diam {X:Finset AR} {x y:AR} (hx:x∈X) (hy:y∈X):
  dist x y≤diam X:=
 Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy
end
end Basic
section Rows
open scoped BigOperators Real
noncomputable section
open Classical Module
def Dd (X:Finset AR):(X→AR) →ₗ[ℝ] (AR→AR) where
 toFun u p:=if h:p∈X then u ⟨p,h⟩ else 0
 map_add' u u':=by ext p i;by_cases h:p∈X<;>simp [h]
 map_smul' c u:=by ext p i;by_cases h:p∈X<;>simp [h]
lemma De (X:Finset AR) (u:X→AR) {p:AR} (hp:p∈X):
 Dd X u p=u ⟨p,hp⟩:=by simp [Dd,hp]
end
end Rows
section ConeFarkas
open scoped BigOperators
noncomputable section
open Classical
namespace AO
section Cone
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {κ:Type*}
def B7 (g:κ→F) (s:Finset κ):Set F:=
 {x | ∃c:κ→ℝ,(∀ k,0≤ c k)∧x=∑k∈s,c k•g k}
theorem Ax (g:κ→F) (s:Finset κ) (x:F) (hx:x∈B7 g s):
  ∃t⊆s,LinearIndepOn ℝ g (t:Set κ)∧x∈B7 g t:=by
 induction s using Finset.strongInduction with
 | H s ih=>
 by_cases hind:LinearIndepOn ℝ g (s:Set κ)
 ·exact ⟨s,subset_rfl,hind,hx⟩
 obtain ⟨c,hc,rfl⟩:=hx
 obtain ⟨μ,hμ,i,his,hi⟩:=not_linearIndepOn_finset_iff.1 hind
 obtain ⟨μ,hμ,hpos⟩:∃μ:κ→ℝ,∑k∈s,μ k•g k=0∧∃i∈s,0<μ i:=by
  rcases lt_or_gt_of_ne hi with h | h
  ·refine ⟨-μ,by simp [neg_smul,Finset.sum_neg_distrib,hμ],i,his,by simp;linarith⟩
  ·exact ⟨μ,hμ,i,his,h⟩
 set S:=s.filter (fun k=>0<μ k)
 have hS:S.Nonempty:=by
  obtain ⟨i,his,hi⟩:=hpos;exact ⟨i,Finset.mem_filter.2 ⟨his,hi⟩⟩
 obtain ⟨i0,hi0,hmin⟩:=S.exists_min_image (fun k=>c k/μ k) hS
 rw [Finset.mem_filter] at hi0
 set τ:=c i0/μ i0
 have hτ:0≤τ:=div_nonneg (hc i0) hi0.2.le
 set c':κ→ℝ:=fun k=>c k-τ*μ k
 have hc':∀k∈s,0≤ c' k:=by
  intro k hk
  by_cases hk0:0<μ k
  ·have :=hmin k (Finset.mem_filter.2 ⟨hk,hk0⟩)
   have :τ*μ k≤ c k:=by
    rw [div_le_div_iff₀ hi0.2 hk0] at this
    simp only [τ];rw [div_mul_eq_mul_div,div_le_iff₀ hi0.2];linarith
   simp only [c'];linarith
  ·push_neg at hk0
   simp only [c'];nlinarith [hc k]
 have hc'0:c' i0=0:=by simp only [c',τ];rw [div_mul_cancel₀ _ hi0.2.ne',sub_self]
 have hsum:∑k∈s,c k•g k=∑k∈s.erase i0,(max 0 (c' k))•g k:=by
  have h1:∑k∈s,c k•g k=∑k∈s,c' k•g k:=by
   simp only [c',sub_smul,Finset.sum_sub_distrib,mul_smul,←Finset.smul_sum,hμ,
    smul_zero,sub_zero]
  rw [h1,←Finset.add_sum_erase s _ hi0.1,hc'0,zero_smul,zero_add]
  refine Finset.sum_congr rfl fun k hk=>?_
  rw [max_eq_right (hc' k (Finset.mem_of_mem_erase hk))]
 obtain ⟨t,hts,ht,hxt⟩:=ih (s.erase i0) (Finset.erase_ssubset hi0.1)
  ⟨fun k=>max 0 (c' k),fun k=>le_max_left _ _,hsum⟩
 exact ⟨t,hts.trans (Finset.erase_subset _ _),ht,hxt⟩
lemma F8 (g:κ→F) {t:Finset κ} (ht:LinearIndepOn ℝ g (t:Set κ)):
  IsClosed (B7 g t):=by
 let L:(t→ℝ) →ₗ[ℝ] F:=Fintype.linearCombination ℝ (fun k:t=>g k)
 have hL:Function.Injective L:=
  linearIndependent_iff_injective_fintypeLinearCombination.1 ht
 have hemb:=LinearMap.isClosedEmbedding_of_injective (f:=L) (LinearMap.ker_eq_bot.2 hL)
 have hset:B7 g t=L '' Set.Ici 0:=by
  ext x;constructor
  ·rintro ⟨c,hc,rfl⟩
   refine ⟨fun k=>c k,fun k=>hc k,?_⟩
   simp [L,Fintype.linearCombination_apply,Finset.sum_attach t (fun k=>c k•g k)]
  ·rintro ⟨c,hc,rfl⟩
   refine ⟨fun k=>if h:k∈t then c ⟨k,h⟩ else 0,fun k=>?_,?_⟩
   ·by_cases hk:k∈t
    ·simp only [hk,dif_pos];exact hc ⟨k,hk⟩
    ·simp [hk]
   simp only [L,Fintype.linearCombination_apply]
   rw [←Finset.sum_coe_sort t]
   exact Finset.sum_congr rfl fun k _=>by simp
 rw [hset]
 exact hemb.isClosedMap _ isClosed_Ici
lemma B8 (g:κ→F) {s t:Finset κ} (h:t⊆s):B7 g t⊆B7 g s:=by
 rintro x ⟨c,hc,rfl⟩
 refine ⟨fun k=>if k∈t then c k else 0,fun k=>by by_cases hk:k∈t<;>simp [hk,hc],?_⟩
 rw [←Finset.sum_subset h (fun k _ hk=>by simp [hk])]
 exact Finset.sum_congr rfl fun k hk=>by simp [hk]
theorem F7 (g:κ→F) (s:Finset κ):IsClosed (B7 g s):=by
 have :B7 g s= ⋃ (t:Finset κ) (_:t∈s.powerset.filter
   (fun t:Finset κ=>LinearIndepOn ℝ g (t:Set κ))),B7 g t:=by
  ext x;constructor
  ·intro hx
   obtain ⟨t,hts,ht,hxt⟩:=Ax g s x hx
   exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hts,ht⟩) hxt
  ·intro hx
   obtain ⟨t,ht,hxt⟩:=Set.mem_iUnion₂.1 hx
   exact B8 g (Finset.mem_powerset.1 (Finset.mem_filter.1 ht).1) hxt
 rw [this]
 exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun t ht=>
  F8 g (Finset.mem_filter.1 ht).2
lemma BH (g:κ→F) (s:Finset κ):Convex ℝ (B7 g s):=by
 rintro x ⟨c,hc,rfl⟩ y ⟨d,hd,rfl⟩ α β hα hβ _
 refine ⟨fun k=>α*c k+β*d k,fun k=>by have :=hc k;have :=hd k;positivity,?_⟩
 simp only [add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
lemma Ii (g:κ→F) (s:Finset κ) {x:F} (hx:x∈B7 g s) {r:ℝ}
  (hr:0≤ r):r•x∈B7 g s:=by
 obtain ⟨c,hc,rfl⟩:=hx
 refine ⟨fun k=>r*c k,fun k=>mul_nonneg hr (hc k),?_⟩
 simp only [Finset.smul_sum,mul_smul]
lemma KD (g:κ→F) (s:Finset κ):(0:F)∈B7 g s:=
 ⟨0,fun _=>le_rfl,by simp⟩
lemma G6 (g:κ→F) {s:Finset κ} {k:κ} (hk:k∈s):g k∈B7 g s:=by
 refine ⟨Pi.single k 1,fun j=>?_,?_⟩
 ·by_cases h:j=k
  ·subst h;simp
  ·simp [h]
 ·rw [Finset.sum_eq_single k (fun j _ hj=>by simp [hj]) (fun h=>absurd hk h)]
  simp
lemma D8 (g:κ→F) (s:Finset κ) {y:F} (hy:y∉B7 g s):
  ∃f:F →L[ℝ] ℝ,(∀ x∈B7 g s,0≤f x)∧f y<0:=by
 obtain ⟨f,u,hfu,hfb⟩:=geometric_hahn_banach_point_closed (BH g s)
  (F7 g s) hy
 have hu:u<0:=by simpa using hfb 0 (KD g s)
 refine ⟨f,fun x hx=>?_,hfu.trans hu⟩
 by_contra hneg;push_neg at hneg
 have :=hfb ((u/f x)•x) (Ii g s hx (div_nonneg_of_nonpos hu.le hneg.le))
 rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hneg.ne] at this
 exact lt_irrefl _ this
lemma D0 [Fintype κ] (g:κ→F):
  ∃K:ℝ,0≤K∧∀t:Finset κ,LinearIndepOn ℝ g (t:Set κ)→∀c:κ→ℝ,
   ∀j∈t, |c j| ≤K*‖∑ k∈t,c k•g k‖:=by
 have h1:∀t:Finset κ,∃K:ℝ,0≤K∧(LinearIndepOn ℝ g (t:Set κ)→∀c:κ→ℝ,
   ∀j∈t, |c j| ≤K*‖∑ k∈t,c k•g k‖):=by
  intro t
  by_cases ht:LinearIndepOn ℝ g (t:Set κ)
  ·let L:(t→ℝ) →ₗ[ℝ] F:=Fintype.linearCombination ℝ (fun k:t=>g k)
   have hL:Function.Injective L:=
    linearIndependent_iff_injective_fintypeLinearCombination.1 ht
   obtain ⟨K,hK0,hK⟩:=L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
   refine ⟨K,K.2,fun _ c j hj=>?_⟩
   have h:=hK.le_mul_dist (fun k:t=>c k) 0
   rw [dist_zero_right,map_zero,dist_zero_right] at h
   have hLc:L (fun k:t=>c k)=∑k∈t,c k•g k:=by
    simp [L,Fintype.linearCombination_apply,Finset.sum_attach t (fun k=>c k•g k)]
   rw [hLc] at h
   have hj': |c j| ≤‖(fun k:t=>c k)‖:=by
    have :=norm_le_pi_norm (fun k:t=>c k) ⟨j,hj⟩
    simpa [Real.norm_eq_abs] using this
   exact hj'.trans h
  ·exact ⟨0,le_rfl,fun h=>absurd h ht⟩
 choose K hK0 hK using h1
 refine ⟨∑ t∈Finset.univ.powerset,K t,Finset.sum_nonneg fun t _=>hK0 t,
  fun t ht c j hj=>(hK t ht c j hj).trans ?_⟩
 apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
 exact Finset.single_le_sum (f:=K) (fun t _=>hK0 t) (Finset.mem_powerset.2 (Finset.subset_univ t))
end Cone
variable {ι:Type*} [Fintype ι]
theorem Dy {V:Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (a:ι→V →ₗ[ℝ] ℝ) (y:ι→ℝ)
  (h:∀η:ι→ℝ,(∀ i,0≤η i)→∑i,η i•a i=0→0≤∑i,η i*y i):
  ∃w,∀i,0≤a i w+y i:=by
 set n:=Module.finrank ℝ V
 let b:=Module.finBasis ℝ V
 let A:V →ₗ[ℝ] (ι→ℝ):=LinearMap.pi a
 let g:ι ⊕ (Fin n ⊕ Fin n)→(ι→ℝ):=fun k=>match k with
  | Sum.inl i=>Pi.single i 1
  | Sum.inr (Sum.inl k)=>A (b k)
  | Sum.inr (Sum.inr k)=>-A (b k)
 by_cases hy:y∈B7 g Finset.univ
 ·obtain ⟨c,hc,hyc⟩:=hy
  refine ⟨-∑ k,(c (Sum.inr (Sum.inl k))-c (Sum.inr (Sum.inr k)))•b k,fun i=>?_⟩
  have hyi:=congrFun hyc i
  simp only [Fintype.sum_sum_type,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,g,
   Pi.neg_apply,A,LinearMap.pi_apply] at hyi
  rw [Finset.sum_eq_single i (fun j _ hj=>by simp [Ne.symm hj]) (by simp)] at hyi
  simp only [map_neg,map_sum,map_smul,smul_eq_mul,Pi.single_eq_same,mul_one] at hyi⊢
  have :=hc (Sum.inl i)
  have e:∑x,(c (Sum.inr (Sum.inl x))-c (Sum.inr (Sum.inr x)))*(a i) (b x)=
    ∑x,c (Sum.inr (Sum.inl x))*(a i) (b x)+
     ∑x,c (Sum.inr (Sum.inr x))*-(a i) (b x):=by
   rw [←Finset.sum_add_distrib];exact Finset.sum_congr rfl fun x _=>by ring
  linarith
 ·exfalso
  obtain ⟨f,hf,hfy⟩:=D8 g Finset.univ hy
  set η:ι→ℝ:=fun i=>f (Pi.single i 1)
  have hη:∀i,0≤η i:=fun i=>hf _ (G6 g (Finset.mem_univ (Sum.inl i)))
  have hfA:∀k,f (A (b k))=0:=by
   intro k
   have h1:=hf _ (G6 g (Finset.mem_univ (Sum.inr (Sum.inl k))))
   have h2:=hf _ (G6 g (Finset.mem_univ (Sum.inr (Sum.inr k))))
   simp only [g,map_neg] at h1 h2
   linarith
  have hfeval:∀z:ι→ℝ,f z=∑i,η i*z i:=by
   intro z
   conv_lhs=>rw [pi_eq_sum_univ z]
   simp only [map_sum,map_smul,smul_eq_mul,η]
   refine Finset.sum_congr rfl fun i _=>?_
   rw [mul_comm];congr 2;ext j;simp [Pi.single_apply,eq_comm]
  have hsum:∑i,η i•a i=0:=by
   ext w
   have :f (A w)=0:=by
    rw [←b.sum_repr w,map_sum,map_sum]
    simp [map_smul,hfA]
   rw [hfeval] at this
   simpa [A,LinearMap.pi_apply] using this
  have :=h η hη hsum
  rw [hfeval] at hfy
  linarith
theorem EX {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (a : ι → E →ₗ[ℝ] ℝ) :
  ∃ L : ℝ, 0 ≤ L ∧ ∀ y : ι → ℝ, (∃ w, ∀ i, 0 ≤ a i w + y i) →
    ∃ v, (∀ i, 0 ≤ a i v + y i) ∧ ‖v‖ ≤ L * ∑ i, max 0 (-y i) := by
 let g : ι → E := fun i => (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (a i))
 have hg : ∀ i w, inner ℝ (g i) w = a i w := fun i w => by
  simp [g, InnerProductSpace.toDual_symm_apply]
 obtain ⟨K, hK0, hK⟩ := D0 g
 refine ⟨K, hK0, fun y ⟨w0, hw0⟩ => ?_⟩
 set P : Set E := {w | ∀ i, 0 ≤ a i w + y i}
 have hPc : IsClosed P := by
  simp only [P, Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const
   (((a i).continuous_of_finiteDimensional).add continuous_const)
 have hPconv : Convex ℝ P := by
  intro u hu w hw α β hα hβ hαβ i
  have h1 := hu i; have h2 := hw i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have : y i = α * y i + β * y i := by rw [← add_mul, hαβ, one_mul]
  nlinarith [mul_nonneg hα h1, mul_nonneg hβ h2]
 obtain ⟨v, hvP, hvmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨w0, show w0 ∈ P from hw0⟩ hPc.isComplete
  hPconv 0
 have hVI := (norm_eq_iInf_iff_real_inner_le_zero hPconv hvP).1 hvmin
 set J := Finset.univ.filter (fun i => a i v + y i = 0)
 have hcone : v ∈ B7 g J := by
  by_contra hnot
  obtain ⟨f, hf, hfv⟩ := D8 g J hnot
  set d := (InnerProductSpace.toDual ℝ E).symm f
  have hd : ∀ x, inner ℝ d x = f x := fun x => by simp [d, InnerProductSpace.toDual_symm_apply]
  have hJd : ∀ j ∈ J, 0 ≤ a j d := by
   intro j hj
   have := hf _ (G6 g hj)
   rw [← hd, real_inner_comm, hg] at this; exact this
  set m := ∑ i ∈ Finset.univ.filter (fun i => a i v + y i ≠ 0), |a i d| / (a i v + y i)
  have hm : 0 ≤ m := Finset.sum_nonneg fun i hi => div_nonneg (abs_nonneg _) (hvP i)
  set ε := 1 / (1 + m)
  have hε : 0 < ε := by positivity
  have hnew : v + ε • d ∈ P := by
   intro i
   rw [map_add, map_smul, smul_eq_mul]
   by_cases hi : a i v + y i = 0
   ·have := hJd i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    nlinarith
   ·have hs : 0 < a i v + y i := lt_of_le_of_ne (hvP i) (Ne.symm hi)
    have hle : |a i d| / (a i v + y i) ≤ m :=
     Finset.single_le_sum (f := fun i => |a i d| / (a i v + y i))
      (fun i _ => div_nonneg (abs_nonneg _) (hvP i))
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    rw [div_le_iff₀ hs] at hle
    have h1 : ε * |a i d| ≤ a i v + y i := by
     simp only [ε]
     rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
     nlinarith
    have := neg_abs_le (a i d)
    nlinarith
  have := hVI _ hnew
  rw [zero_sub, add_sub_cancel_left, inner_neg_left, inner_smul_right, real_inner_comm, hd] at this
  nlinarith
 obtain ⟨S, hSJ, hSind, c, hc, hvc⟩ := Ax g J v hcone
 have hcoef : ∀ j ∈ S, c j ≤ K * ‖v‖ := by
  intro j hj
  have := hK S hSind c j hj
  rw [← hvc] at this
  exact (le_abs_self _).trans this
 refine ⟨v, hvP, ?_⟩
 have hnorm : ‖v‖ ^ 2 ≤ K * ‖v‖ * ∑ i, max 0 (-y i) := by
  have e1 : ‖v‖ ^ 2 = ∑ j ∈ S, c j * a j v := by
   rw [← real_inner_self_eq_norm_sq]
   nth_rewrite 1 [hvc]
   rw [sum_inner]
   exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, hg]; simp
  have e2 : ∀ j ∈ S, a j v = -y j := fun j hj => by
   have := (Finset.mem_filter.1 (hSJ hj)).2; linarith
  rw [e1, Finset.sum_congr rfl fun j hj => by rw [e2 j hj]]
  calc ∑ j ∈ S, c j * -y j ≤ ∑ j ∈ S, (K * ‖v‖) * max 0 (-y j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h1 := hcoef j hj
        have h2 := hc j
        have h3 : -y j ≤ max 0 (-y j) := le_max_right _ _
        have h4 : 0 ≤ max 0 (-y j) := le_max_left _ _
        calc c j * -y j ≤ c j * max 0 (-y j) := mul_le_mul_of_nonneg_left h3 h2
         _ ≤ K * ‖v‖ * max 0 (-y j) := mul_le_mul_of_nonneg_right h1 h4
   _ = K * ‖v‖ * ∑ j ∈ S, max 0 (-y j) := by rw [Finset.mul_sum]
   _ ≤ K * ‖v‖ * ∑ i, max 0 (-y i) := by
       apply mul_le_mul_of_nonneg_left _ (by positivity)
       exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => le_max_left _ _
 rcases (norm_nonneg v).eq_or_lt with h0 | hpos
 ·rw [← h0]; exact mul_nonneg hK0 (Finset.sum_nonneg fun i _ => le_max_left _ _)
 ·have : ‖v‖ * ‖v‖ ≤ ‖v‖ * (K * ∑ i, max 0 (-y i)) := by nlinarith
  exact le_of_mul_le_mul_left this hpos
theorem EW {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (a:ι→V →ₗ[ℝ] ℝ):
  ∃L:ℝ,0≤L∧∀(y:ι→ℝ) (w₀:V),(∃ w,∀i,0≤a i w+y i)→
   ∃w,(∀ i,0≤a i w+y i)∧‖w-w₀‖≤L*∑i,max 0 (-(a i w₀+y i)):=by
 let e:V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)):=toEuclidean
 let f:EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →L[ℝ] V:=e.symm
 let a':ι→EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) →ₗ[ℝ] ℝ:=
  fun i=>(a i).comp f.toLinearMap
 obtain ⟨L,hL,h⟩:=EX a'
 refine ⟨‖f‖*L,mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hL,
  fun y w₀ ⟨w,hw⟩=>?_⟩
 have ha':∀i u,a' i u=a i (e.symm u):=fun i u=>rfl
 obtain ⟨u,hu,hub⟩:=h (fun i=>a i w₀+y i) ⟨e (w-w₀),fun i=>by
  rw [ha',ContinuousLinearEquiv.symm_apply_apply,map_sub];linarith [hw i]⟩
 refine ⟨w₀+e.symm u,fun i=>?_,?_⟩
 ·have :=hu i;rw [ha'] at this;rw [map_add];linarith
 ·rw [add_sub_cancel_left]
  calc ‖f u‖≤‖f‖*‖u‖:=f.le_opNorm u
   _≤‖f‖*(L*∑i,max 0 (-(a i w₀+y i))):=
     mul_le_mul_of_nonneg_left hub (ContinuousLinearMap.opNorm_nonneg _)
   _=_:=by ring
end AO
end
end ConeFarkas
section LockingAbstract
open scoped BigOperators
noncomputable section
open Classical
namespace AO
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
 {ι:Type*} [Fintype ι]
omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma EK (w : ℕ → V) {c s : ℝ} (hc : 0 ≤ c) (h0 : w 0 = 0)
  (hstep : ∀ k, ‖w (k + 2) - w (k + 1)‖ ≤ c * (‖w (k + 1)‖ + ‖w k‖ + s) * ‖w (k + 1) - w k‖)
  (hsmall : c * (4 * ‖w 1‖ + s) ≤ 1 / 2) :
  ∀ k, ‖w (k + 1) - w k‖ ≤ (1 / 2) ^ k * ‖w 1‖ ∧
    ‖w (k + 1)‖ ≤ 2 * (1 - (1 / 2) ^ (k + 1)) * ‖w 1‖ ∧ ‖w k‖ ≤ 2 * ‖w 1‖ := by
 have hw1 := norm_nonneg (w 1)
 intro k
 induction k with
 | zero => simp [h0]; linarith
 | succ k ih =>
   obtain ⟨ih1, ih2, ih3⟩ := ih
   have hp : (0:ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
   have hp1 : ((1:ℝ) / 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
   have hk1 : ‖w (k + 1)‖ ≤ 2 * ‖w 1‖ := by nlinarith
   have hs : 0 ≤ ‖w (k + 1)‖ + ‖w k‖ + s → c * (‖w (k + 1)‖ + ‖w k‖ + s) ≤ 1 / 2 := by
    intro _
    calc c * (‖w (k + 1)‖ + ‖w k‖ + s) ≤ c * (4 * ‖w 1‖ + s) := by
          apply mul_le_mul_of_nonneg_left _ hc; linarith
     _ ≤ 1 / 2 := hsmall
   have hd := hstep k
   have hnn := norm_nonneg (w (k + 1) - w k)
   have h1 : ‖w (k + 2) - w (k + 1)‖ ≤ (1 / 2) ^ (k + 1) * ‖w 1‖ := by
    by_cases hpos : 0 ≤ ‖w (k + 1)‖ + ‖w k‖ + s
    ·have := hs hpos
     calc ‖w (k + 2) - w (k + 1)‖ ≤ c * (‖w (k + 1)‖ + ‖w k‖ + s) * ‖w (k + 1) - w k‖ := hd
      _ ≤ 1 / 2 * ((1 / 2) ^ k * ‖w 1‖) := mul_le_mul this ih1 hnn (by norm_num)
      _ = (1 / 2) ^ (k + 1) * ‖w 1‖ := by ring
    ·push_neg at hpos
     have : c * (‖w (k + 1)‖ + ‖w k‖ + s) * ‖w (k + 1) - w k‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hc hpos.le) hnn
     nlinarith
   refine ⟨h1, ?_, hk1⟩
   have := norm_sub_norm_le (w (k + 2)) (w (k + 1))
   have e : ((1:ℝ) / 2) ^ (k + 2) = (1 / 2) ^ (k + 1) / 2 := by ring
   rw [e]
   nlinarith
omit [FiniteDimensional ℝ V] in
lemma Av (B:V →L[ℝ] V →L[ℝ] ℝ) (u u':V):
  |B u u-B u' u'| ≤‖B‖*(‖u‖+‖u'‖)*‖u-u'‖:=by
 have e:B u u-B u' u'=B (u-u') u+B u' (u-u'):=by
  simp only [map_sub,ContinuousLinearMap.sub_apply];ring
 rw [e]
 have h1: |B (u-u') u| ≤‖B‖*‖u-u'‖*‖u‖:=by
  have :=B.le_opNorm₂ (u-u') u;rwa [Real.norm_eq_abs] at this
 have h2: |B u' (u-u')| ≤‖B‖*‖u'‖*‖u-u'‖:=by
  have :=B.le_opNorm₂ u' (u-u');rwa [Real.norm_eq_abs] at this
 have :=B.opNorm_nonneg
 calc |B (u-u') u+B u' (u-u')| ≤ |B (u-u') u| + |B u' (u-u')| :=abs_add_le _ _
  _≤_:=by nlinarith [norm_nonneg u,norm_nonneg u',norm_nonneg (u-u')]
theorem DP (a : ι → V →ₗ[ℝ] ℝ) (B : ι → V →L[ℝ] V →L[ℝ] ℝ)
  (hstress : ∀ η : ι → ℝ, (∀ i, 0 ≤ η i) → ∑ i, η i • a i = 0 →
    ∀ z, 0 ≤ ∑ i, η i * B i z z)
  (v : V) (hv : ∀ i, 0 ≤ a i v) :
  ∃ M δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ, ∃ z : V,
    ‖z - t • v‖ ≤ M * t ^ 2 ∧ ∀ i, 0 ≤ a i z + B i z z := by
 obtain ⟨L, hL, hhoff⟩ := EW a
 set K := ∑ i, ‖B i‖
 have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => (B i).opNorm_nonneg
 have hBK : ∀ i, ‖B i‖ ≤ K := fun i =>
  Finset.single_le_sum (f := fun i => ‖B i‖) (fun i _ => (B i).opNorm_nonneg) (Finset.mem_univ i)
 have hfeas : ∀ u : V, ∃ w, ∀ i, 0 ≤ a i w + B i u u := fun u =>
  Dy a _ fun η hη hη0 => hstress η hη hη0 u
 set R := L * K * ‖v‖ ^ 2
 have hR : 0 ≤ R := by positivity
 set c := L * K
 have hc : 0 ≤ c := mul_nonneg hL hK
 set δ := min 1 (1 / (4 * (c * (4 * R + 2 * ‖v‖) + 1)))
 have hδ : 0 < δ := lt_min one_pos (by positivity)
 refine ⟨2 * R, δ, hδ, fun t ht => ?_⟩
 have ht0 := ht.1
 have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
 have ht2 : t ≤ 1 / (4 * (c * (4 * R + 2 * ‖v‖) + 1)) := ht.2.le.trans (min_le_right _ _)
 have hstep_ex : ∀ u : V, ∃ w, (∀ i, 0 ≤ a i w + B i (t • v + u) (t • v + u)) ∧
   ‖w - u‖ ≤ L * ∑ i, max 0 (-(a i u + B i (t • v + u) (t • v + u))) :=
  fun u => hhoff _ u (hfeas _)
 choose step hstep1 hstep2 using hstep_ex
 set w : ℕ → V := fun k => step^[k] 0
 have hw0 : w 0 = 0 := rfl
 have hwsucc : ∀ k, w (k + 1) = step (w k) := fun k => Function.iterate_succ_apply' _ _ _
 have hw1 : ‖w 1‖ ≤ R * t ^ 2 := by
  have h := hstep2 0
  rw [sub_zero] at h
  refine h.trans ?_
  simp only [map_zero, zero_add, add_zero]
  have : ∑ i, max 0 (-(B i (t • v) (t • v))) ≤ K * (t ^ 2 * ‖v‖ ^ 2) := by
   rw [Finset.sum_mul]
   refine Finset.sum_le_sum fun i _ => max_le (by positivity) ?_
   have h := (B i).le_opNorm₂ (t • v) (t • v)
   rw [Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg ht0.le] at h
   have := neg_le_abs (B i (t • v) (t • v))
   have := hBK i
   have := (B i).opNorm_nonneg
   nlinarith [norm_nonneg v, sq_nonneg t]
  calc L * ∑ i, max 0 (-(B i (t • v) (t • v))) ≤ L * (K * (t ^ 2 * ‖v‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left this hL
   _ = R * t ^ 2 := by ring
 have hcontr : ∀ k, ‖w (k + 2) - w (k + 1)‖ ≤
   c * (‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖ := by
  intro k
  have h := hstep2 (w (k + 1))
  rw [← hwsucc] at h
  refine h.trans ?_
  have hfe := hstep1 (w k)
  rw [← hwsucc] at hfe
  have hsum : ∑ i, max 0 (-(a i (w (k + 1)) + B i (t • v + w (k + 1)) (t • v + w (k + 1)))) ≤
    K * ((‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖) := by
   rw [Finset.sum_mul]
   refine Finset.sum_le_sum fun i _ => max_le (by positivity) ?_
   have hb := Av (B i) (t • v + w k) (t • v + w (k + 1))
   have hn1 : ‖t • v + w k‖ ≤ t * ‖v‖ + ‖w k‖ := by
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht0.le]
   have hn2 : ‖t • v + w (k + 1)‖ ≤ t * ‖v‖ + ‖w (k + 1)‖ := by
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg ht0.le]
   have hdiff : t • v + w k - (t • v + w (k + 1)) = -(w (k + 1) - w k) := by abel
   rw [hdiff, norm_neg] at hb
   have h1 := (abs_le.1 hb).2
   have h2 := hfe i
   have hnn := norm_nonneg (w (k + 1) - w k)
   have h3 : ‖B i‖ * (‖t • v + w k‖ + ‖t • v + w (k + 1)‖) * ‖w (k + 1) - w k‖ ≤
     ‖B i‖ * ((‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
     (mul_le_mul_of_nonneg_left (by linarith) (B i).opNorm_nonneg) hnn
   linarith
  calc L * _ ≤ L * (K * ((‖w (k + 1)‖ + ‖w k‖ + 2 * t * ‖v‖) * ‖w (k + 1) - w k‖)) :=
        mul_le_mul_of_nonneg_left hsum hL
   _ = _ := by ring
 have hsmall : c * (4 * ‖w 1‖ + 2 * t * ‖v‖) ≤ 1 / 2 := by
  have h1 : 4 * ‖w 1‖ + 2 * t * ‖v‖ ≤ t * (4 * R + 2 * ‖v‖) := by
   have : R * t ^ 2 ≤ R * t := by
    apply mul_le_mul_of_nonneg_left _ hR; nlinarith
   nlinarith
  have h2 : c * (t * (4 * R + 2 * ‖v‖)) ≤ 1 / 2 := by
   rw [le_div_iff₀ (by positivity)] at ht2
   have hX : 0 ≤ c * (4 * R + 2 * ‖v‖) := by positivity
   nlinarith
  calc c * (4 * ‖w 1‖ + 2 * t * ‖v‖) ≤ c * (t * (4 * R + 2 * ‖v‖)) :=
        mul_le_mul_of_nonneg_left h1 hc
   _ ≤ 1 / 2 := h2
 have hgeo := EK w hc hw0 hcontr hsmall
 have hcauchy : CauchySeq w := by
  refine cauchySeq_of_le_geometric (1 / 2) ‖w 1‖ (by norm_num) fun k => ?_
  rw [dist_eq_norm, ← norm_neg, neg_sub, mul_comm]
  exact (hgeo k).1
 obtain ⟨wl, hwl⟩ := cauchySeq_tendsto_of_complete hcauchy
 have hwl_norm : ‖wl‖ ≤ 2 * ‖w 1‖ :=
  le_of_tendsto hwl.norm (Filter.Eventually.of_forall fun k => (hgeo k).2.2)
 have hcontA : ∀ i, Continuous (a i) := fun i => (a i).continuous_of_finiteDimensional
 have hcontQ : ∀ i, Continuous fun u : V => B i (t • v + u) (t • v + u) := by
  intro i; fun_prop
 have hfeas_lim : ∀ i, 0 ≤ a i wl + B i (t • v + wl) (t • v + wl) := by
  intro i
  have h1 : Filter.Tendsto (fun k => a i (w (k + 1)) + B i (t • v + w k) (t • v + w k))
    Filter.atTop (nhds (a i wl + B i (t • v + wl) (t • v + wl))) := by
   refine Filter.Tendsto.add ?_ (((hcontQ i).tendsto wl).comp hwl)
   exact ((hcontA i).tendsto wl).comp ((Filter.tendsto_add_atTop_iff_nat 1).2 hwl)
  refine ge_of_tendsto h1 (Filter.Eventually.of_forall fun k => ?_)
  have := hstep1 (w k) i
  rw [← hwsucc] at this
  exact this
 refine ⟨t • v + wl, ?_, fun i => ?_⟩
 ·rw [add_sub_cancel_left]
  linarith
 ·have := hfeas_lim i
  have := hv i
  rw [map_add, map_smul, smul_eq_mul]
  nlinarith
end AO
end
end LockingAbstract
section NegativePlane
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
def Hq (S:Finset ι) (W:ι→ι→ℝ) (f:ι→ℝ):ℝ:=
 ∑i∈S,∑j∈S,W i j*f i*f j
def Au (S:Finset ι) (W:ι→ι→ℝ) (f g:ι→ℝ):ℝ:=
 ∑i∈S,∑j∈S,W i j*f i*g j
def AP (S:Finset ι) (W:ι→ι→ℝ):Prop:=
 ∀f g:ι→ℝ,¬∀a b:ℝ,(a≠0∨b≠0)→Hq S W (fun i=>a*f i+b*g i)<0
lemma Hr (S:Finset ι) (W:ι→ι→ℝ) (f g:ι→ℝ) (a b:ℝ):
  Hq S W (fun i=>a*f i+b*g i)=
   a^2*Au S W f f+a*b*(Au S W f g+Au S W g f)+
    b^2*Au S W g g:=by
 unfold Hq Au
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
 ring
lemma Aw {A B C:ℝ} (hA:A<0) (hD:0<4*A*C-B^2) (a b:ℝ)
  (hab:a≠0∨b≠0):A*a^2+B*a*b+C*b^2<0:=by
 have key:4*A*(A*a^2+B*a*b+C*b^2)=
  (2*A*a+B*b)^2+(4*A*C-B^2)*b^2:=by ring
 have hpos:0<(2*A*a+B*b)^2+(4*A*C-B^2)*b^2:=by
  rcases hab with ha | hb
  ·by_cases hb:b=0
   ·subst hb
    have :0<(2*A*a)^2:=by
     have :2*A*a≠0:=by
      have :A≠0:=hA.ne
      positivity
     positivity
    simpa using this
   ·have :0<b^2:=by positivity
    have :=mul_pos hD this
    nlinarith [sq_nonneg (2*A*a+B*b)]
  ·have :0<b^2:=by positivity
   have :=mul_pos hD this
   nlinarith [sq_nonneg (2*A*a+B*b)]
 by_contra h
 push_neg at h
 nlinarith
lemma EN {S:Finset ι} {W:ι→ι→ℝ} {f g:ι→ℝ}
  (h:∀a b:ℝ,(a≠0∨b≠0)→Hq S W (fun i=>a*f i+b*g i)<0):
  Au S W f f<0∧
   0<4*Au S W f f*Au S W g g-
    (Au S W f g+Au S W g f)^2:=by
 set A:=Au S W f f
 set B:=Au S W f g+Au S W g f
 set C:=Au S W g g
 have hq:∀a b:ℝ,(a≠0∨b≠0)→A*a^2+B*a*b+C*b^2<0:=by
  intro a b hab
  have :=h a b hab
  rw [Hr] at this
  linarith
 have hA:A<0:=by simpa using hq 1 0 (Or.inl one_ne_zero)
 refine ⟨hA,?_⟩
 have h2:=hq B (-2*A) (Or.inr (by intro h0;apply hA.ne;linarith))
 have :A*B^2+B*B*(-2*A)+C*(-2*A)^2=A*(4*A*C-B^2):=by ring
 rw [this] at h2
 by_contra hle
 push_neg at hle
 nlinarith
end
end NegativePlane
section MinkowskiPlane
open scoped BigOperators Real
noncomputable section
open Real Finset
def CE (θ x y:ℝ):ℝ:=2*x*y/sin θ-cos θ/sin θ*(x^2+y^2)
def CB (θ x y x' y':ℝ):ℝ:=
 (x*y'+x'*y)/sin θ-cos θ/sin θ*(x*x'+y*y')
def HN (k:ℕ) (θ g:ℕ→ℝ):ℝ:=
 ∑m∈range k,CE (θ m) (g m) (g ((m+1) % k))
def HI (k:ℕ) (θ g g':ℕ→ℝ):ℝ:=
 ∑m∈range k,CB (θ m) (g m) (g ((m+1) % k)) (g' m) (g' ((m+1) % k))
structure Ah (k:ℕ) (θ:ℕ→ℝ):Prop where
 three_le:3≤k
 pos:∀m<k,0<θ m
 lt_pi:∀m<k,θ m<π
 sum_eq:∑m∈range k,θ m=2*π
def AQ {α:Type*} (q:(α→ℝ)→ℝ):Prop:=
 ∀f g:α→ℝ,¬∀a b:ℝ,(a≠0∨b≠0)→0<q (fun m=>a*f m+b*g m)
lemma CF (θ x y x' y' a b:ℝ):
  CE θ (a*x+b*x') (a*y+b*y')=
   a^2*CE θ x y+2*(a*b)*CB θ x y x' y'+b^2*CE θ x' y':=by
 unfold CE CB
 ring
lemma HO (k:ℕ) (θ g g':ℕ→ℝ) (a b:ℝ):
  HN k θ (fun m=>a*g m+b*g' m)=
   a^2*HN k θ g+2*(a*b)*HI k θ g g'+b^2*HN k θ g':=by
 unfold HN HI
 simp only [CF,Finset.mul_sum,←Finset.sum_add_distrib]
lemma Gb {α:Type*} (q:(α→ℝ)→ℝ) (c:ℝ) (L₁ L₂:(α→ℝ)→ℝ)
  (hL:∀(a b:ℝ) (f g:α→ℝ),L₁ (fun m=>a*f m+b*g m)=a*L₁ f+b*L₁ g)
  (hq:∀f,q f=c*L₁ f*L₂ f):AQ q:=by
 intro f g h
 by_cases hfg:L₁ g≠0∨-L₁ f≠0
 ·have :=h (L₁ g) (-L₁ f) hfg
  rw [hq,hL] at this
  have h0:L₁ g*L₁ f+-L₁ f*L₁ g=0:=by ring
  rw [h0] at this
  simp at this
 ·push_neg at hfg
  have :=h 1 0 (Or.inl one_ne_zero)
  rw [hq,hL] at this
  have h0:(1:ℝ)*L₁ f+0*L₁ g=0:=by
   have :L₁ f=0:=by linarith [hfg.2]
   rw [this];ring
  rw [h0] at this
  simp at this
lemma CJ (α β x y z:ℝ) (h1:sin α≠0) (h2:sin β≠0)
  (h3:sin (α+β)≠0):
  CE (α+β) x z-CE α x y-CE β y z=
   (sin (α+β)*y-sin β*x-sin α*z)^2/(sin (α+β)*sin α*sin β):=by
 unfold CE
 have hs:=sin_add α β
 have hc:=cos_add α β
 field_simp
 rw [hs,hc]
 have e1:=sin_sq_add_cos_sq α
 have e2:=sin_sq_add_cos_sq β
 linear_combination (x^2*sin β^2)*e1+(z^2*sin α^2)*e2
lemma CI {α β:ℝ} (hα:0<α) (hβ:0<β) (hαβ:α+β<π) (x y z:ℝ):
  CE α x y+CE β y z≤CE (α+β) x z:=by
 have s1:0<sin α:=sin_pos_of_pos_of_lt_pi hα (by linarith)
 have s2:0<sin β:=sin_pos_of_pos_of_lt_pi hβ (by linarith)
 have s3:0<sin (α+β):=sin_pos_of_pos_of_lt_pi (by linarith) hαβ
 have :=CJ α β x y z s1.ne' s2.ne' s3.ne'
 have :0≤(sin (α+β)*y-sin β*x-sin α*z)^2/(sin (α+β)*sin α*sin β):=by
  positivity
 linarith
lemma CL (a b x y z:ℝ) (ha:sin a≠0) (hb:sin b≠0)
  (hc:sin (2*π-a-b)≠0):
  CE a x y+CE b y z+CE (2*π-a-b) z x=
   (sin b*x+sin (2*π-a-b)*y+sin a*z)^2/
     (sin a*sin b*sin (2*π-a-b)):=by
 have hs:sin (2*π-a-b)=-(sin a*cos b+cos a*sin b):=by
  rw [show 2*π-a-b=-(a+b)+2*π by ring,sin_add_two_pi,sin_neg,sin_add]
 have hco:cos (2*π-a-b)=cos a*cos b-sin a*sin b:=by
  rw [show 2*π-a-b=-(a+b)+2*π by ring,cos_add_two_pi,cos_neg,cos_add]
 unfold CE
 rw [hco]
 rw [hs] at hc⊢
 have hc':sin a*cos b+cos a*sin b≠0:=fun h=>hc (by rw [h];ring)
 rw [div_neg,neg_mul,mul_neg,div_neg,div_neg]
 field_simp
 have e1:=sin_sq_add_cos_sq a
 have e2:=sin_sq_add_cos_sq b
 linear_combination (-x^2*sin b^2)*e1+(-z^2*sin a^2)*e2
lemma CK (α g₀ g₁ g₂ g₃:ℝ) (hs:sin α≠0):
  CE α g₀ g₁+CE (π-α) g₁ g₂+CE α g₂ g₃+CE (π-α) g₃ g₀=
   2/sin α*((g₀+g₂)*(g₁+g₃)):=by
 unfold CE
 rw [sin_pi_sub,cos_pi_sub]
 field_simp
 ring
lemma J9 (k:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+1) % k)=∑m∈range k,G m:=by
 rcases k with _ | n
 ·simp
 ·rw [Finset.sum_range_succ,Finset.sum_range_succ' G]
  have h1:∀m∈range n,G ((m+1) % (n+1))=G (m+1):=by
   intro m hm
   rw [Nat.mod_eq_of_lt (by simp at hm;omega)]
  rw [Finset.sum_congr rfl h1,Nat.mod_self]
lemma J8 (k r:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+r) % k)=∑m∈range k,G m:=by
 induction r generalizing G with
 | zero=>
   refine Finset.sum_congr rfl fun m hm=>?_
   rw [Nat.add_zero,Nat.mod_eq_of_lt (Finset.mem_range.1 hm)]
 | succ r ih=>
   rw [←ih G,←J9 k (fun j=>G ((j+r) % k))]
   refine Finset.sum_congr rfl fun m _=>?_
   simp only [Nat.mod_add_mod]
   congr 2
   omega
lemma HU (k r:ℕ) (θ g:ℕ→ℝ):
  HN k (fun m=>θ ((m+r) % k)) (fun m=>g ((m+r) % k))=HN k θ g:=by
 unfold HN
 rw [←J8 k r (fun j=>CE (θ j) (g j) (g ((j+1) % k)))]
 refine Finset.sum_congr rfl fun m _=>?_
 simp only [Nat.mod_add_mod]
 congr 3
 omega
lemma Ah.rot {k:ℕ} {θ:ℕ→ℝ} (hv:Ah k θ) (r:ℕ):
  Ah k (fun m=>θ ((m+r) % k)) where
 three_le:=hv.three_le
 pos m _:=hv.pos _ (Nat.mod_lt _ (by have :=hv.three_le;omega))
 lt_pi m _:=hv.lt_pi _ (Nat.mod_lt _ (by have :=hv.three_le;omega))
 sum_eq:=by rw [J8 k r θ];exact hv.sum_eq
lemma Gc {k r:ℕ} {θ:ℕ→ℝ}
  (h:AQ (HN k (fun m=>θ ((m+r) % k)))):AQ (HN k θ):=by
 intro f g hfg
 apply h (fun m=>f ((m+r) % k)) (fun m=>g ((m+r) % k))
 intro a b hab
 have :=hfg a b hab
 rw [←HU k r] at this
 exact this
lemma HR (j:ℕ) (θ g:ℕ→ℝ) (hα:0<θ j) (hβ:0<θ (j+1))
  (hαβ:θ j+θ (j+1)<π):
  HN (j+2) θ g≤HN (j+1) (Function.update θ j (θ j+θ (j+1))) g:=by
 unfold HN
 rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
 have h1:∑m∈range j,CE (θ m) (g m) (g ((m+1) % (j+2)))=
   ∑m∈range j,CE (Function.update θ j (θ j+θ (j+1)) m) (g m)
    (g ((m+1) % (j+1))):=by
  refine Finset.sum_congr rfl fun m hm=>?_
  have hm':=Finset.mem_range.1 hm
  rw [Function.update_of_ne (by omega),Nat.mod_eq_of_lt (by omega),
   Nat.mod_eq_of_lt (by omega)]
 rw [h1,Function.update_self,Nat.mod_eq_of_lt (by omega:j+1<j+2),
  show j+1+1=j+2 by ring,Nat.mod_self,Nat.mod_self]
 have :=CI hα hβ hαβ (g j) (g (j+1)) (g 0)
 linarith
lemma Ah.merge {j:ℕ} {θ:ℕ→ℝ} (hv:Ah (j+2) θ) (hj:2≤j)
  (hαβ:θ j+θ (j+1)<π):
  Ah (j+1) (Function.update θ j (θ j+θ (j+1))) where
 three_le:=by omega
 pos m hm:=by
  rcases eq_or_ne m j with rfl | hne
  ·rw [Function.update_self];linarith [hv.pos m (by omega),hv.pos (m+1) (by omega)]
  ·rw [Function.update_of_ne hne];exact hv.pos m (by omega)
 lt_pi m hm:=by
  rcases eq_or_ne m j with rfl | hne
  ·rw [Function.update_self];exact hαβ
  ·rw [Function.update_of_ne hne];exact hv.lt_pi m (by omega)
 sum_eq:=by
  have :=hv.sum_eq
  rw [Finset.sum_range_succ,Finset.sum_range_succ] at this
  rw [Finset.sum_range_succ,Function.update_self]
  have h1:∑m∈range j,Function.update θ j (θ j+θ (j+1)) m=∑m∈range j,θ m:=
   Finset.sum_congr rfl fun m hm=>by
    rw [Function.update_of_ne (by have :=Finset.mem_range.1 hm;omega)]
  rw [h1];linarith
lemma HV (θ g:ℕ→ℝ):
  HN 3 θ g=CE (θ 0) (g 0) (g 1)+CE (θ 1) (g 1) (g 2)+
   CE (θ 2) (g 2) (g 0):=by
 simp [HN,Finset.sum_range_succ]
lemma HQ (θ g:ℕ→ℝ):
  HN 4 θ g=CE (θ 0) (g 0) (g 1)+CE (θ 1) (g 1) (g 2)+
   CE (θ 2) (g 2) (g 3)+CE (θ 3) (g 3) (g 0):=by
 simp [HN,Finset.sum_range_succ]
lemma Ge {θ:ℕ→ℝ} (hv:Ah 3 θ):AQ (HN 3 θ):=by
 have hsum:=hv.sum_eq
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hsum
 have h2:θ 2=2*π-θ 0-θ 1:=by linarith
 have hs:∀m<3,sin (θ m)≠0:=fun m hm=>
  (sin_pos_of_pos_of_lt_pi (hv.pos m hm) (hv.lt_pi m hm)).ne'
 have hs2:=hs 2 (by norm_num)
 rw [h2] at hs2
 refine Gb _ (1/(sin (θ 0)*sin (θ 1)*sin (θ 2)))
  (fun g=>sin (θ 1)*g 0+sin (θ 2)*g 1+sin (θ 0)*g 2)
  (fun g=>sin (θ 1)*g 0+sin (θ 2)*g 1+sin (θ 0)*g 2) ?_ ?_
 ·intro a b f g;ring
 ·intro g
  rw [HV,h2,CL _ _ _ _ _ (hs 0 (by norm_num)) (hs 1 (by norm_num))
   hs2]
  ring
lemma Gd {θ:ℕ→ℝ} (hv:Ah 4 θ)
  (h01:θ 1=π-θ 0) (h12:θ 2=θ 0) (h23:θ 3=π-θ 0):
  AQ (HN 4 θ):=by
 have hs:sin (θ 0)≠0:=
  (sin_pos_of_pos_of_lt_pi (hv.pos 0 (by norm_num)) (hv.lt_pi 0 (by norm_num))).ne'
 refine Gb _ (2/sin (θ 0)) (fun g=>g 0+g 2) (fun g=>g 1+g 3) ?_ ?_
 ·intro a b f g;ring
 ·intro g
  rw [HQ,h01,h12,h23,CK _ _ _ _ _ hs]
  ring
lemma DQ {k:ℕ} {θ:ℕ→ℝ} (hv:Ah k θ) (hk:4≤k):
  (∃ m<k,θ m+θ ((m+1) % k)<π)∨
    (k=4∧θ 1=π-θ 0∧θ 2=θ 0∧θ 3=π-θ 0):=by
 by_contra hcon
 push_neg at hcon
 obtain ⟨hshort,hpar⟩:=hcon
 have hsum2:∑m∈range k,(θ m+θ ((m+1) % k))=4*π:=by
  rw [Finset.sum_add_distrib,J9 k θ,hv.sum_eq];ring
 have hge:∑m∈range k,(π:ℝ)≤∑m∈range k,(θ m+θ ((m+1) % k)):=
  Finset.sum_le_sum fun m hm=>hshort m (Finset.mem_range.1 hm)
 rw [hsum2,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hge
 have hk4:(k:ℝ)≤4:=by nlinarith [pi_pos]
 have hk':k=4:=by
  have :k≤4:=by exact_mod_cast hk4
  omega
 subst hk'
 have hs:=hv.sum_eq
 simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at hs
 have a0:=hshort 0 (by norm_num)
 have a1:=hshort 1 (by norm_num)
 have a2:=hshort 2 (by norm_num)
 have a3:=hshort 3 (by norm_num)
 norm_num at a0 a1 a2 a3
 apply hpar rfl<;>linarith
theorem HT:∀(k:ℕ) (θ:ℕ→ℝ),Ah k θ→AQ (HN k θ):=by
 intro k
 induction k using Nat.strong_induction_on with
 | _ k ih=>
 intro θ hv
 have hk3:=hv.three_le
 rcases Nat.lt_or_ge k 4 with hk | hk
 ·have :k=3:=by omega
  subst this
  exact Ge hv
 rcases DQ hv hk with ⟨m,hm,hshort⟩ | ⟨rfl,h1,h2,h3⟩
 ·
  obtain ⟨j,rfl⟩:∃j,k=j+2:=⟨k-2,by omega⟩
  set r:=m+2 with hr
  set θ':ℕ→ℝ:=fun i=>θ ((i+r) % (j+2)) with hθ'
  have hv':Ah (j+2) θ':=hv.rot r
  have e1:θ' j=θ m:=by
   simp only [θ',r]
   rw [show j+(m+2)=m+(j+2) by ring,Nat.add_mod_right,Nat.mod_eq_of_lt hm]
  have e2:θ' (j+1)=θ ((m+1) % (j+2)):=by
   simp only [θ',r]
   rw [show j+1+(m+2)=(m+1)+(j+2) by ring,Nat.add_mod_right]
  have hshort':θ' j+θ' (j+1)<π:=by rw [e1,e2];exact hshort
  apply Gc (r:=r)
  have hmerge:=ih (j+1) (by omega) _ (hv'.merge (by omega) hshort')
  intro f g hfg
  apply hmerge f g
  intro a b hab
  exact lt_of_lt_of_le (hfg a b hab)
   (HR j θ' _ (hv'.pos j (by omega)) (hv'.pos (j+1) (by omega)) hshort')
 ·exact Gd hv h1 h2 h3
theorem HS {k:ℕ} {θ:ℕ→ℝ} (hv:Ah k θ) (p g:ℕ→ℝ)
  (hp:0<HN k θ p):
  HN k θ p*HN k θ g≤HI k θ p g^2:=by
 by_contra hlt
 push_neg at hlt
 apply HT k θ hv p g
 intro a b hab
 rw [HO]
 set A:=HN k θ p
 set B:=HI k θ p g
 set C:=HN k θ g
 have key:A*(A*a^2+2*(a*b)*B+C*b^2)=
  (A*a+B*b)^2+(A*C-B^2)*b^2:=by ring
 have hpos:0<(A*a+B*b)^2+(A*C-B^2)*b^2:=by
  rcases eq_or_ne b 0 with hb | hb
  ·subst hb
   have ha:a≠0:=by tauto
   have :A*a≠0:=mul_ne_zero hp.ne' ha
   simpa using pow_pos (abs_pos.2 this) 2 |>.trans_eq (sq_abs _)
  ·have :0<(A*C-B^2)*b^2:=mul_pos (by linarith) (by positivity)
   nlinarith [sq_nonneg (A*a+B*b)]
 have :0<A*(A*a^2+2*(a*b)*B+C*b^2):=by rw [key];exact hpos
 have :=(pos_iff_pos_of_mul_pos this).1 hp
 linarith
end
end MinkowskiPlane
section HilbertLorentz
open scoped BigOperators
noncomputable section
open Classical
section Core
variable {κ:Type*} [Fintype κ]
def Fw (H:κ→κ→ℝ) (x w:κ→ℝ):ℝ:=∑i,∑j,H i j*x i*w j
def Jv (D:κ→ℝ) (x:κ→ℝ):ℝ:=∑i,D i*x i^2
def wInner (D:κ→ℝ) (x w:κ→ℝ):ℝ:=∑i,D i*x i*w i
lemma Fx (H:κ→κ→ℝ) (x w:κ→ℝ) (t:ℝ):
  Fw H (fun i=>x i+t*w i) (fun i=>x i+t*w i)=
   Fw H x x+t*(Fw H x w+Fw H w x)+t^2*Fw H w w:=by
 unfold Fw
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
 ring
lemma Fy (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i) (x w:κ→ℝ):
  Fw H x w=Fw H w x:=by
 unfold Fw
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
 rw [hs];ring
lemma Jw (D x w:κ→ℝ) (t:ℝ):
  Jv D (fun i=>x i+t*w i)=Jv D x+t*(2*wInner D x w)+t^2*Jv D w:=by
 unfold Jv wInner
 simp only [Finset.mul_sum,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun i _=>?_
 ring
lemma G1 (H:κ→κ→ℝ) (x:κ→ℝ) (c:ℝ):
  Fw H (fun i=>c*x i) (fun i=>c*x i)=c^2*Fw H x x:=by
 unfold Fw
 simp only [Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>?_
 ring
lemma Jy (D x:κ→ℝ) (c:ℝ):Jv D (fun i=>c*x i)=c^2*Jv D x:=by
 unfold Jv
 simp only [Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 ring
lemma Jx {D:κ→ℝ} (hD:∀i,0<D i) (x:κ→ℝ):0≤Jv D x:=
 Finset.sum_nonneg fun i _=>mul_nonneg (hD i).le (sq_nonneg _)
lemma Cp {D:κ→ℝ} (hD:∀i,0<D i) {x:κ→ℝ}
  (hx:Jv D x=0) (i:κ):x i=0:=by
 have :=(Finset.sum_eq_zero_iff_of_nonneg fun i _=>mul_nonneg (hD i).le (sq_nonneg (x i))).1
  hx i (Finset.mem_univ _)
 rcases mul_eq_zero.1 this with h | h
 ·exact absurd h (hD i).ne'
 ·exact pow_eq_zero_iff (n:=2) (by norm_num) |>.1 h
lemma Cm {a c:ℝ} (h:∀t:ℝ,a*t+c*t^2≤0):a=0:=by
 have h1:=h (a/(1+ |c|))
 have hc:0<1+ |c| :=by positivity
 have h2:a*(a/(1+ |c|))+c*(a/(1+ |c|))^2=
   a^2*(1+ |c| +c)/(1+ |c|)^2:=by
  field_simp
 rw [h2] at h1
 have h3:0<1+ |c| +c:=by have :=neg_abs_le c;linarith
 have h4:a^2*(1+ |c| +c)≤0:=by
  have :=div_nonpos_iff.1 h1
  rcases this with ⟨_,h⟩ | ⟨h,_⟩
  ·nlinarith [sq_nonneg (1+ |c|)]
  ·exact h
 have :a^2≤0:=by nlinarith [sq_nonneg a]
 exact pow_eq_zero_iff (n:=2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg a))
lemma EB (H : κ → κ → ℝ) (D : κ → ℝ) (lam : ℝ) (y w : κ → ℝ)
  (hmax : ∀ t : ℝ, Fw H (fun i => y i + t * w i) (fun i => y i + t * w i) ≤
    lam * Jv D (fun i => y i + t * w i))
  (hy : Fw H y y = lam * Jv D y) :
  Fw H y w + Fw H w y = lam * (2 * wInner D y w) := by
 have := Cm (a := Fw H y w + Fw H w y - lam * (2 * wInner D y w))
  (c := Fw H w w - lam * Jv D w) fun t => by
    have h := hmax t
    rw [Fx, Jw] at h
    nlinarith
 linarith
def G3 (H:κ→κ→ℝ) (x:κ→ℝ) (i:κ):ℝ:=∑j,H i j*x j
lemma Fz (H:κ→κ→ℝ) (x w:κ→ℝ):
  Fw H x w=∑i,x i*G3 H w i:=by
 unfold Fw G3
 refine Finset.sum_congr rfl fun i _=>?_
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun j _=>?_
 ring
lemma G0 (H:κ→κ→ℝ) (hs:∀i j,H i j=H j i) (x w:κ→ℝ):
  Fw H x w=∑j,w j*G3 H x j:=by
 rw [Fy H hs,Fz]
lemma Hp (H:κ→κ→ℝ) (D:κ→ℝ) (c:ℝ)
  (hoff:∀i j,i≠j→0≤H i j)
  (hconn:∀U:Finset κ,U.Nonempty→U≠Finset.univ→∃i∈U,∃j∉U,0<H i j)
  (v:κ→ℝ) (hv0:∀i,0≤v i) (hv:∃i,v i≠0)
  (heig:∀i,G3 H v i=c*D i*v i):∀i,0<v i:=by
 by_contra hcon
 push_neg at hcon
 obtain ⟨i₀,hi₀⟩:=hcon
 set U:=Finset.univ.filter (fun i=>v i=0)
 have hU:U.Nonempty:=⟨i₀,by simp [U];linarith [hv0 i₀]⟩
 have hU':U≠Finset.univ:=by
  obtain ⟨k,hk⟩:=hv
  intro h
  have :k∈U:=h▸Finset.mem_univ k
  simp [U] at this
  exact hk this
 obtain ⟨i,hi,j,hj,hij⟩:=hconn U hU hU'
 simp only [U,Finset.mem_filter,Finset.mem_univ,true_and] at hi hj
 have hvj:0<v j:=lt_of_le_of_ne (hv0 j) (Ne.symm hj)
 have h1:=heig i
 rw [hi,mul_zero] at h1
 have hne:i≠j:=fun h=>hj (h▸hi)
 have h2:0< G3 H v i:=by
  unfold G3
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have :0≤∑k∈Finset.univ.erase j,H i k*v k:=by
   refine Finset.sum_nonneg fun k _=>?_
   rcases eq_or_ne i k with rfl | hik
   ·rw [hi,mul_zero]
   ·exact mul_nonneg (hoff i k hik) (hv0 k)
  have :0<H i j*v j:=mul_pos hij hvj
  linarith
 linarith
theorem Gj (H : κ → κ → ℝ) (hs : ∀ i j, H i j = H j i)
  (hoff : ∀ i j, i ≠ j → 0 ≤ H i j)
  (hconn : ∀ U : Finset κ, U.Nonempty → U ≠ Finset.univ → ∃ i ∈ U, ∃ j ∉ U, 0 < H i j)
  (h : κ → ℝ) (hh : ∀ i, 0 < h i) (hb : ∀ i, 0 < G3 H h i)
  (hboch : ∀ f, Fw H f f ≤ ∑ i, h i / G3 H h i * G3 H f i ^ 2)
  (x : κ → ℝ) (hx : ∑ i, G3 H h i * x i = 0) : Fw H x x ≤ 0 := by
 set b := G3 H h with hbdef
 set D : κ → ℝ := fun i => b i / h i with hDdef
 have hD : ∀ i, 0 < D i := fun i => div_pos (hb i) (hh i)
 have hDh : ∀ i, D i * h i = b i := fun i => div_mul_cancel₀ _ (hh i).ne'
 by_contra hpos
 push_neg at hpos
 set V : Set (κ → ℝ) := {z | ∑ i, b i * z i = 0}
 have hVlin : ∀ z w, z ∈ V → w ∈ V → ∀ t : ℝ, (fun i => z i + t * w i) ∈ V := by
  intro z w hz hw t
  simp only [V, Set.mem_setOf_eq] at hz hw ⊢
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hz]
  simp only [mul_left_comm (b _) t, ← Finset.mul_sum, hw, mul_zero, add_zero]
 have hVsmul : ∀ z, z ∈ V → ∀ c : ℝ, (fun i => c * z i) ∈ V := by
  intro z hz c
  simp only [V, Set.mem_setOf_eq] at hz ⊢
  simp only [mul_left_comm (b _) c, ← Finset.mul_sum, hz, mul_zero]
 set R : ℝ := ∑ i, (1 + 1 / D i)
 have hsphere_bdd : ∀ z, Jv D z = 1 → ‖z‖ ≤ R := by
  intro z hz
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => by have := hD i; positivity
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  have hzi : D i * z i ^ 2 ≤ 1 := by
   rw [← hz]
   exact Finset.single_le_sum (f := fun i => D i * z i ^ 2)
    (fun i _ => mul_nonneg (hD i).le (sq_nonneg _)) (Finset.mem_univ i)
  have h1 : z i ^ 2 ≤ 1 / D i := by rw [le_div_iff₀ (hD i)]; linarith
  have h2 : |z i| ≤ 1 + 1 / D i := by
   nlinarith [sq_abs (z i), abs_nonneg (z i), sq_nonneg (|z i| - 1)]
  rw [Real.norm_eq_abs]
  calc |z i| ≤ 1 + 1 / D i := h2
   _ ≤ R := Finset.single_le_sum (f := fun i => 1 + 1 / D i)
       (fun i _ => by have := hD i; positivity) (Finset.mem_univ i)
 have hcontQ : Continuous fun z : κ → ℝ => Fw H z z := by
  unfold Fw; fun_prop
 have hcontN : Continuous fun z : κ → ℝ => Jv D z := by
  unfold Jv; fun_prop
 have hcontL : Continuous fun z : κ → ℝ => ∑ i, b i * z i := by fun_prop
 have hnorm : ∀ z, z ≠ 0 → 0 < Jv D z := by
  intro z hz
  rcases (Jx hD z).lt_or_eq with h | h
  ·exact h
  ·exact absurd (funext fun i => Cp hD h.symm i) hz
 have hscale : ∀ z, z ≠ 0 → Jv D (fun i => (Jv D z)⁻¹ ^ (1/2 : ℝ) * z i) = 1 := by
  intro z hz
  rw [Jy]
  have := hnorm z hz
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  field_simp
 set KV := {z : κ → ℝ | Jv D z = 1 ∧ ∑ i, b i * z i = 0}
 have hKV : IsCompact KV := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  ·exact (isClosed_eq hcontN continuous_const).inter (isClosed_eq hcontL continuous_const)
  ·exact (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := R)).subset fun z hz => by
    simpa using hsphere_bdd z hz.1
 have hx0 : x ≠ 0 := by
  rintro rfl
  simp [Fw] at hpos
 set x' := fun i => (Jv D x)⁻¹ ^ (1/2 : ℝ) * x i
 have hx'K : x' ∈ KV := ⟨hscale x hx0, hVsmul x hx _⟩
 obtain ⟨y, hyK, hymax⟩ := hKV.exists_isMaxOn ⟨x', hx'K⟩ hcontQ.continuousOn
 set lam := Fw H y y
 have hlam_pos : 0 < lam := by
  have h1 : Fw H x' x' ≤ lam := hymax hx'K
  have hq : Fw H x' x' = ((Jv D x)⁻¹ ^ (1/2 : ℝ)) ^ 2 * Fw H x x := G1 _ _ _
  have : 0 < Fw H x' x' := by
   rw [hq]
   have : 0 < (Jv D x)⁻¹ ^ (1/2 : ℝ) := by have := hnorm x hx0; positivity
   positivity
  linarith
 have hboundV : ∀ z ∈ V, Fw H z z ≤ lam * Jv D z := by
  intro z hz
  by_cases hz0 : z = 0
  ·subst hz0; simp [Fw, Jv]
  ·have hzK : (fun i => (Jv D z)⁻¹ ^ (1/2 : ℝ) * z i) ∈ KV :=
    ⟨hscale z hz0, hVsmul z hz _⟩
   have h1 := hymax hzK
   simp only [Set.mem_setOf_eq] at h1
   rw [G1] at h1
   have hN := hnorm z hz0
   have hc : ((Jv D z)⁻¹ ^ (1/2 : ℝ)) ^ 2 = (Jv D z)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
   rw [hc] at h1
   have := mul_le_mul_of_nonneg_left h1 hN.le
   rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this
   linarith
 have hyN : Jv D y = 1 := hyK.1
 have hyV : y ∈ V := hyK.2
 have hvar : ∀ w ∈ V, Fw H y w = lam * wInner D y w := by
  intro w hw
  have := EB H D lam y w (fun t => hboundV _ (hVlin y w hyV hw t))
   (by rw [hyN, mul_one])
  rw [Fy H hs w y] at this
  linarith
 set r : κ → ℝ := fun i => G3 H y i - lam * D i * y i
 have hr_h : ∑ i, r i * h i = 0 := by
  have h1 : ∑ i, G3 H y i * h i = ∑ i, b i * y i := by
   calc ∑ i, G3 H y i * h i = Fw H h y := by
         rw [Fz]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ i, b i * y i := by
        rw [G0 H hs]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ i, lam * D i * y i * h i = lam * ∑ i, b i * y i := by
   rw [Finset.mul_sum]
   exact Finset.sum_congr rfl fun i _ => by rw [← hDh i]; ring
  simp only [r, sub_mul, Finset.sum_sub_distrib, h1, h2]
  rw [show ∑ i, b i * y i = 0 from hyV]; ring
 have hr_w : ∀ w ∈ V, ∑ i, r i * w i = 0 := by
  intro w hw
  have := hvar w hw
  rw [G0 H hs] at this
  simp only [r, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∑ i, lam * D i * y i * w i = lam * wInner D y w := by
   rw [wInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2, ← this, sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _
 haveI : Nonempty κ := by
  by_contra hc
  exact hx0 (funext fun i => absurd ⟨i⟩ hc)
 have hbh : 0 < ∑ i, b i * h i :=
  Finset.sum_pos (fun i _ => mul_pos (hb i) (hh i)) ⟨Classical.arbitrary κ, Finset.mem_univ _⟩
 have hr0 : ∀ i, r i = 0 := by
  set α := (∑ i, b i * r i) / ∑ i, b i * h i
  have hwV : (fun i => r i + (-α) * h i) ∈ V := by
   simp only [V, Set.mem_setOf_eq, mul_add, Finset.sum_add_distrib]
   simp only [mul_left_comm (b _) (-α), ← Finset.mul_sum]
   simp only [α]; field_simp; ring
  have := hr_w _ hwV
  simp only [mul_add, Finset.sum_add_distrib] at this
  have h3 : ∑ i, r i * (-α * h i) = 0 := by
   simp only [mul_left_comm (r _) (-α), ← Finset.mul_sum, hr_h, mul_zero]
  rw [h3, add_zero] at this
  have hsq : ∑ i, r i ^ 2 = 0 := by rw [← this]; simp [sq]
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (r i)).1 hsq i
   (Finset.mem_univ _)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
 have heig : ∀ i, G3 H y i = lam * D i * y i := fun i => by
  have := hr0 i; simp only [r] at this; linarith
 have hlam1 : 1 ≤ lam := by
  have h1 := hboch y
  have h2 : ∑ i, h i / b i * G3 H y i ^ 2 = lam ^ 2 * Jv D y := by
   rw [Jv, Finset.mul_sum]
   refine Finset.sum_congr rfl fun i _ => ?_
   rw [heig i]
   have := hh i; have := hb i
   simp only [D]; field_simp
  rw [h2, hyN] at h1
  nlinarith
 set K := {z : κ → ℝ | Jv D z = 1}
 have hK : IsCompact K := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcontN continuous_const) ?_
  exact (Metric.isBounded_closedBall (x := (0 : κ → ℝ)) (r := R)).subset fun z hz => by
   simpa using hsphere_bdd z hz
 obtain ⟨z, hzK, hzmax⟩ := hK.exists_isMaxOn ⟨y, hyN⟩ hcontQ.continuousOn
 set mu := Fw H z z
 have hbound : ∀ w, Fw H w w ≤ mu * Jv D w := by
  intro w
  by_cases hw0 : w = 0
  ·subst hw0; simp [Fw, Jv]
  ·have hwK : (fun i => (Jv D w)⁻¹ ^ (1/2 : ℝ) * w i) ∈ K := hscale w hw0
   have h1 := hzmax hwK
   simp only [Set.mem_setOf_eq] at h1
   rw [G1] at h1
   have hN := hnorm w hw0
   have hc : ((Jv D w)⁻¹ ^ (1/2 : ℝ)) ^ 2 = (Jv D w)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
   rw [hc] at h1
   have := mul_le_mul_of_nonneg_left h1 hN.le
   rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at this
   linarith
 have habs_ge : ∀ w : κ → ℝ, Fw H w w ≤ Fw H (fun i => |w i|) (fun i => |w i|) := by
  intro w
  unfold Fw
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne i j with rfl | hij
  ·rw [mul_assoc, mul_assoc, ← abs_mul_abs_self (w i)]
  ·rw [mul_assoc, mul_assoc, ← abs_mul (w i) (w j)]
   exact mul_le_mul_of_nonneg_left (le_abs_self _) (hoff i j hij)
 have hwNorm_abs : ∀ w : κ → ℝ, Jv D (fun i => |w i|) = Jv D w := by
  intro w; simp [Jv, sq_abs]
 have hglob_eig : ∀ w, Fw H w w = mu * Jv D w → ∀ i, G3 H w i = mu * D i * w i := by
  intro w hw
  have hvar' : ∀ v, Fw H w v = mu * wInner D w v := by
   intro v
   have := EB H D mu w v (fun t => hbound _) hw
   rw [Fy H hs v w] at this
   linarith
  set r' : κ → ℝ := fun i => G3 H w i - mu * D i * w i
  have : ∑ i, r' i * r' i = 0 := by
   have := hvar' r'
   rw [G0 H hs] at this
   simp only [r', sub_mul, Finset.sum_sub_distrib]
   have h2 : ∑ i, mu * D i * w i * r' i = mu * wInner D w r' := by
    rw [wInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
   rw [h2, ← this, sub_eq_zero]
   exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (r' i)).1 this i
   (Finset.mem_univ _)
  have := mul_self_eq_zero.1 this
  simp only [r'] at this
  linarith
 have hmu : mu = 1 := by
  have hzabs : Fw H (fun i => |z i|) (fun i => |z i|) = mu * Jv D (fun i => |z i|) := by
   apply le_antisymm (hbound _)
   rw [hwNorm_abs, hzK.out, mul_one]
   exact habs_ge z
  have he := hglob_eig _ hzabs
  have h1 : ∑ i, h i * G3 H (fun i => |z i|) i = ∑ i, b i * |z i| := by
   rw [← Fz, G0 H hs]
   exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
  have h2 : ∑ i, h i * G3 H (fun i => |z i|) i = mu * ∑ i, b i * |z i| := by
   rw [Finset.mul_sum]
   exact Finset.sum_congr rfl fun i _ => by rw [he i, ← hDh i]; ring
  have hz0 : ∃ i, z i ≠ 0 := by
   by_contra hc; push_neg at hc
   have : Jv D z = 0 := by simp [Jv, hc]
   rw [hzK.out] at this; exact one_ne_zero this
  have hpos : 0 < ∑ i, b i * |z i| := by
   obtain ⟨i, hi⟩ := hz0
   exact Finset.sum_pos' (fun j _ => mul_nonneg (hb j).le (abs_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hb i) (abs_pos.2 hi)⟩
  have : (mu - 1) * ∑ i, b i * |z i| = 0 := by rw [sub_mul, ← h2, h1]; ring
  rcases mul_eq_zero.1 this with h | h
  ·linarith
  ·linarith
 have hmu_ge : lam ≤ mu := hzmax hyN
 have hlam : lam = 1 := by linarith
 have hy_glob : Fw H y y = mu * Jv D y := by rw [hyN, hmu, mul_one]; exact hlam
 have hyabs : Fw H (fun i => |y i|) (fun i => |y i|) = mu * Jv D (fun i => |y i|) := by
  apply le_antisymm (hbound _)
  rw [hwNorm_abs, hyN, mul_one]
  calc mu = Fw H y y := by rw [hy_glob, hyN, mul_one]
   _ ≤ _ := habs_ge y
 have he1 := hglob_eig _ hy_glob
 have he2 := hglob_eig _ hyabs
 have hlin : ∀ (s : ℝ), ∀ i, G3 H (fun j => (|y j| + s * y j) / 2) i =
   mu * D i * ((|y i| + s * y i) / 2) := by
  intro s i
  have : G3 H (fun j => (|y j| + s * y j) / 2) i =
    (G3 H (fun j => |y j|) i + s * G3 H y i) / 2 := by
   unfold G3
   rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
   exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, he1 i, he2 i]; ring
 have hypos : ∀ s : ℝ, (s = 1 ∨ s = -1) → (∃ i, (|y i| + s * y i) / 2 ≠ 0) →
   ∀ i, 0 < (|y i| + s * y i) / 2 := by
  intro s hs' hne
  refine Hp H D mu hoff hconn _ (fun i => ?_) hne (hlin s)
  rcases hs' with rfl | rfl
  ·have := neg_abs_le (y i); linarith
  ·have := le_abs_self (y i); linarith
 have hyV' : ∑ i, b i * y i = 0 := hyV
 have hy0 : ∃ i, y i ≠ 0 := by
  by_contra hc; push_neg at hc
  have : Jv D y = 0 := by simp [Jv, hc]
  rw [hyN] at this; exact one_ne_zero this
 by_cases hp : ∃ i, (|y i| + 1 * y i) / 2 ≠ 0
 ·by_cases hm : ∃ i, (|y i| + (-1) * y i) / 2 ≠ 0
  ·have h1 := hypos 1 (Or.inl rfl) hp
   have h2 := hypos (-1) (Or.inr rfl) hm
   obtain ⟨i⟩ : Nonempty κ := ⟨Classical.choose hy0⟩
   have a1 := h1 i
   have a2 := h2 i
   rcases le_or_gt 0 (y i) with hyi | hyi
   ·rw [abs_of_nonneg hyi] at a2; linarith
   ·rw [abs_of_neg hyi] at a1; linarith
  ·push_neg at hm
   have hge : ∀ i, 0 ≤ y i := fun i => by
    have := hm i
    have := neg_abs_le (y i)
    have : |y i| = y i := by linarith
    rw [← this]; exact abs_nonneg _
   obtain ⟨i, hi⟩ := hy0
   have : 0 < ∑ i, b i * y i := Finset.sum_pos' (fun j _ => mul_nonneg (hb j).le (hge j))
    ⟨i, Finset.mem_univ _, mul_pos (hb i) (lt_of_le_of_ne (hge i) (Ne.symm hi))⟩
   linarith
 ·push_neg at hp
  have hle : ∀ i, y i ≤ 0 := fun i => by
   have := hp i
   have : |y i| = -y i := by linarith
   have := abs_nonneg (y i)
   linarith
  obtain ⟨i, hi⟩ := hy0
  have : ∑ i, b i * y i < 0 := by
   have : 0 < ∑ i, b i * (-y i) := Finset.sum_pos'
    (fun j _ => mul_nonneg (hb j).le (by linarith [hle j]))
    ⟨i, Finset.mem_univ _, mul_pos (hb i) (by
      have := lt_of_le_of_ne (hle i) hi; linarith)⟩
   simp only [mul_neg, Finset.sum_neg_distrib] at this
   linarith
  linarith
end Core
section Finset
variable {ι:Type*}
def Db (S:Finset ι) (f:S→ℝ) (i:ι):ℝ:=if h:i∈S then f ⟨i,h⟩ else 0
lemma Dc (S:Finset ι) (f:S→ℝ) (i:S):Db S f i=f i:=by
 simp [Db,i.2]
theorem GX {S:Finset ι} {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0)
  (hconn:∀U⊆S,U.Nonempty→U≠S→∃i∈U,∃j∈S,j∉U∧W i j<0)
  (h:ι→ℝ) (hh:∀i∈S,0<h i) (hb:∀i∈S,0< -∑ j∈S,W i j*h j)
  (hboch:∀f:ι→ℝ,-Hq S W f≤
    ∑i∈S,h i/(-∑ j∈S,W i j*h j)*(∑ j∈S,W i j*f j)^2):
  AP S W:=by
 intro f g hfg
 set c:ι→ℝ:=fun i=>-∑ j∈S,W i j*h j
 obtain ⟨x,hxneg,hxc⟩:∃x:ι→ℝ,Hq S W x<0∧∑i∈S,c i*x i=0:=by
  set α:=∑i∈S,c i*g i
  set β:=∑i∈S,c i*f i
  by_cases hab:α≠0∨-β≠0
  ·refine ⟨_,hfg α (-β) hab,?_⟩
   simp only [mul_add,Finset.sum_add_distrib]
   simp only [mul_left_comm (c _) α,mul_left_comm (c _) (-β),←Finset.mul_sum]
   ring
  ·push_neg at hab
   refine ⟨fun i=>1*f i+0*g i,hfg 1 0 (Or.inl one_ne_zero),?_⟩
   simp only [one_mul,zero_mul,add_zero]
   linarith [hab.2]
 set H:S→S→ℝ:=fun i j=>-W i j
 have hHs:∀i j,H i j=H j i:=fun i j=>by simp [H,hWs]
 have hHoff:∀i j,i≠j→0≤H i j:=fun i j hij=>by
  have :=hneg i i.2 j j.2 (fun h=>hij (Subtype.ext h))
  simp only [H];linarith
 have hHconn:∀U:Finset S,U.Nonempty→U≠Finset.univ→∃i∈U,∃j∉U,0<H i j:=by
  intro U hU hU'
  set U':Finset ι:=U.map (Function.Embedding.subtype _)
  have hsub:U'⊆S:=fun i hi=>by
   obtain ⟨j,_,rfl⟩:=Finset.mem_map.1 hi;exact j.2
  have hne:U'.Nonempty:=hU.map
  have hne':U'≠S:=by
   intro heq
   apply hU'
   ext i
   simp only [Finset.mem_univ,iff_true]
   have :(i:ι)∈U':=by rw [heq];exact i.2
   obtain ⟨j,hj,hji⟩:=Finset.mem_map.1 this
   rwa [show j=i from Subtype.ext hji] at hj
  obtain ⟨i,hi,j,hjS,hjU,hW⟩:=hconn U' hsub hne hne'
  obtain ⟨i',hi',rfl⟩:=Finset.mem_map.1 hi
  refine ⟨i',hi',⟨j,hjS⟩,fun hj=>hjU (Finset.mem_map.2 ⟨_,hj,rfl⟩),?_⟩
  simp only [H];simpa using hW
 have hsum:∀F:ι→ℝ,∑i:S,F i=∑i∈S,F i:=fun F=>Finset.sum_coe_sort S F
 have hmatVec:∀(y:ι→ℝ) (i:S),G3 H (fun j=>y j) i=-∑ j∈S,W i j*y j:=by
  intro y i
  simp only [G3,H,neg_mul,Finset.sum_neg_distrib]
  rw [hsum (fun j=>W i j*y j)]
 have hmatBil:∀y:ι→ℝ,Fw H (fun j=>y j) (fun j=>y j)=-Hq S W y:=by
  intro y
  simp only [Fw,H,Hq,neg_mul,Finset.sum_neg_distrib]
  rw [hsum (fun i=>∑j:S,W i j*y i*y j)]
  congr 1
  refine Finset.sum_congr rfl fun i _=>?_
  exact hsum (fun j=>W i j*y i*y j)
 have key:=Gj H hHs hHoff hHconn (fun i=>h i)
  (fun i=>hh i i.2) (fun i=>by rw [hmatVec];exact hb i i.2) (fun f'=>by
    have h1:=hboch (Db S f')
    have e2:Fw H f' f'=-Hq S W (Db S f'):=by
     rw [←hmatBil (Db S f')];simp only [Dc]
    have e3:∀i,G3 H f' i=-∑ j∈S,W i j*Db S f' j:=fun i=>by
     rw [←hmatVec];simp only [Dc]
    rw [e2]
    simp only [e3,hmatVec,neg_sq]
    rw [hsum (fun i=>h i/(-∑ j∈S,W i j*h j)*(∑ j∈S,W i j*Db S f' j)^2)]
    exact h1)
  (fun i=>x i) (by
    simp only [hmatVec]
    rw [hsum (fun i=>(-∑ j∈S,W i j*h j)*x i)]
    exact hxc)
 rw [hmatBil] at key
 linarith
lemma HK (k:ℕ) (θ p:ℕ→ℝ):HI k θ p p=HN k θ p:=by
 unfold HI HN CB CE
 refine Finset.sum_congr rfl fun m _=>?_
 ring
theorem GZ {S:Finset ι} {W:ι→ι→ℝ}
  (hWs:∀i j,W i j=W j i) (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0)
  (hconn:∀U⊆S,U.Nonempty→U≠S→∃i∈U,∃j∈S,j∉U∧W i j<0)
  (h:ι→ℝ) (hh:∀i∈S,0<h i)
  (k:ι→ℕ) (θ:ι→ℕ→ℝ) (hθ:∀i∈S,Ah (k i) (θ i))
  (G:ι→(ι→ℝ)→ℕ→ℝ)
  (hrow:∀f:ι→ℝ,∀i∈S,-∑ j∈S,W i j*f j=HI (k i) (θ i) (G i h) (G i f))
  (hsym:∀f:ι→ℝ,-Hq S W f=∑i∈S,h i*HN (k i) (θ i) (G i f))
  (harea:∀i∈S,0<HN (k i) (θ i) (G i h)):
  AP S W:=by
 have hb:∀i∈S,-∑ j∈S,W i j*h j=HN (k i) (θ i) (G i h):=fun i hi=>by
  rw [hrow h i hi,HK]
 have hb':∀i∈S,0< -∑ j∈S,W i j*h j:=fun i hi=>(hb i hi).symm▸harea i hi
 refine GX hWs hneg hconn h hh hb' fun f=>?_
 rw [hsym f]
 refine Finset.sum_le_sum fun i hi=>?_
 rw [hb i hi]
 have hp:=harea i hi
 have hmin:=HS (hθ i hi) (G i h) (G i f) hp
 have hW:(∑ j∈S,W i j*f j)^2=HI (k i) (θ i) (G i h) (G i f)^2:=by
  rw [←hrow f i hi,neg_sq]
 rw [hW,div_mul_eq_mul_div,mul_div_assoc]
 refine mul_le_mul_of_nonneg_left ?_ (hh i hi).le
 rw [le_div_iff₀ hp]
 linarith
end Finset
end
end HilbertLorentz
section Polytope
open scoped BigOperators
noncomputable section
open Classical
abbrev Aa:=EuclideanSpace ℝ (Fin 3)
variable {ι:Type*}
def HW (S:Finset ι) (u:ι→Aa) (h:ι→ℝ):Set Aa:=
 {x | ∀k∈S,inner ℝ (u k) x≤h k}
def HL (S:Finset ι) (u:ι→Aa) (h:ι→ℝ) (i:ι):Set Aa:=
 {x | x∈HW S u h∧inner ℝ (u i) x=h i}
def A3 (S:Finset ι) (u:ι→Aa) (h:ι→ℝ):Prop:=
 ∀i∈S,∃x:Aa,inner ℝ (u i) x=h i∧∀k∈S,k≠i→inner ℝ (u k) x<h k
def Hd (S:Finset ι) (u:ι→Aa) (h:ι→ℝ) (i j:ι):ℝ:=
 if i=j then
  ∑k∈S.erase i,Metric.diam (HL S u h i∩HL S u h k)/
   √(1-inner ℝ (u i) (u k)^2)*inner ℝ (u i) (u k)
 else
  -(Metric.diam (HL S u h i∩HL S u h j)/ √(1-inner ℝ (u i) (u j)^2))
lemma Hj (S:Finset ι) (u:ι→Aa) (h:ι→ℝ) (i j:ι):
  Hd S u h i j=Hd S u h j i:=by
 unfold Hd
 by_cases hij:i=j
 ·subst hij;rfl
 ·rw [if_neg hij,if_neg (Ne.symm hij),Set.inter_comm,real_inner_comm]
lemma Hh (S:Finset ι) (u:ι→Aa) (h:ι→ℝ) {i j:ι}
  (hij:i≠j):Hd S u h i j≤0:=by
 unfold Hd
 rw [if_neg hij,neg_nonpos]
 exact div_nonneg Metric.diam_nonneg (Real.sqrt_nonneg _)
end
end Polytope
section PolytopeConnected
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma DK (a b:Aa):
  ∃n:Aa,n≠0∧inner ℝ n a=0∧inner ℝ n b=0:=by
 let f:Aa →ₗ[ℝ] (Fin 2→ℝ):=
  LinearMap.pi (fun i:Fin 2=>(innerₛₗ ℝ (![a,b] i):Aa →ₗ[ℝ] ℝ))
 have hlt:Module.finrank ℝ (Fin 2→ℝ)<Module.finrank ℝ Aa:=by simp
 have hker:=LinearMap.ker_ne_bot_of_finrank_lt hlt (f:=f)
 obtain ⟨n,hn,hn0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hker
 have h0:=congrFun (LinearMap.mem_ker.1 hn) 0
 have h1:=congrFun (LinearMap.mem_ker.1 hn) 1
 simp [f] at h0 h1
 exact ⟨n,hn0,by rw [real_inner_comm];exact h0,by rw [real_inner_comm];exact h1⟩
lemma HY (S:Finset ι) (u:ι→Aa) (h:ι→ℝ):IsClosed (HW S u h):=by
 have :HW S u h= ⋂ k∈S,{x | inner ℝ (u k) x≤h k}:=by
  ext x;simp [HW]
 rw [this]
 exact isClosed_biInter fun k _=>isClosed_le (by fun_prop) continuous_const
lemma HM (S:Finset ι) (u:ι→Aa) (h:ι→ℝ) (i:ι):
  IsClosed (HL S u h i):=
 (HY S u h).inter (isClosed_eq (by fun_prop) continuous_const)
lemma Cr (a b:ℝ) (hab:a≠0∨b≠0):
  ∀ᶠ t in 𝓝[≠] (0:ℝ),a+b*t≠0:=by
 rcases hab with ha | hb
 ·have :∀ᶠ t in 𝓝 (0:ℝ),a+b*t≠0:=by
   have hc:Continuous fun t:ℝ=>a+b*t:=by fun_prop
   have :=hc.continuousAt (x:=0) |>.eventually_ne (by simpa using ha)
   exact this
  exact nhdsWithin_le_nhds this
 ·by_cases ha:a=0
  ·filter_upwards [self_mem_nhdsWithin] with t ht
   rw [ha,zero_add]
   exact mul_ne_zero hb ht
  ·have :∀ᶠ t in 𝓝 (0:ℝ),a+b*t≠0:=by
    have hc:Continuous fun t:ℝ=>a+b*t:=by fun_prop
    exact hc.continuousAt (x:=0) |>.eventually_ne (by simpa using ha)
   exact nhdsWithin_le_nhds this
lemma DE {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hfac:A3 S u h) {a b:ι} (ha:a∈S) (hb:b∈S) (hab:a≠b):
  ∃c:Aa,∀k∈S,inner ℝ (u k) c<h k:=by
 choose! p hp1 hp2 using hfac
 refine ⟨(S.card:ℝ)⁻¹•∑i∈S,p i,fun k hk=>?_⟩
 have hcard:(0:ℝ)<S.card:=by exact_mod_cast Finset.card_pos.2 ⟨a,ha⟩
 rw [inner_smul_right,inner_sum]
 have hlt:∑i∈S,inner ℝ (u k) (p i)<∑i∈S,h k:=by
  apply Finset.sum_lt_sum
  ·intro i hi
   by_cases hik:k=i
   ·subst hik;rw [hp1 k hi]
   ·exact (hp2 i hi k hk hik).le
  ·obtain ⟨i,hi,hik⟩:∃i∈S,k≠i:=by
    by_cases hka:k=a
    ·exact ⟨b,hb,by rw [hka];exact hab⟩
    ·exact ⟨a,ha,hka⟩
   exact ⟨i,hi,hp2 i hi k hk hik⟩
 rw [Finset.sum_const,nsmul_eq_mul] at hlt
 calc (S.card:ℝ)⁻¹*∑i∈S,inner ℝ (u k) (p i)<(S.card:ℝ)⁻¹*(S.card*h k):=
       mul_lt_mul_of_pos_left hlt (inv_pos.2 hcard)
  _=h k:=by field_simp
section Gauge
variable {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
def EG (S:Finset ι) (hS:S.Nonempty) (u:ι→Aa) (h:ι→ℝ) (c d:Aa):ℝ:=
 S.sup' hS (fun k=>inner ℝ (u k) d/(h k-inner ℝ (u k) c))
def Hv (S:Finset ι) (hS:S.Nonempty) (u:ι→Aa) (h:ι→ℝ) (c d:Aa):
    Aa:=
 c+(EG S hS u h c d)⁻¹•d
variable (hS:S.Nonempty) {c:Aa} (hc:∀k∈S,inner ℝ (u k) c<h k)
include hc
omit hc in
lemma EH:Continuous (EG S hS u h c):=
 Continuous.finset_sup'_apply hS fun k _=>by fun_prop
lemma Em {k:ι} (hk:k∈S) (d:Aa):
  inner ℝ (u k) d≤EG S hS u h c d*(h k-inner ℝ (u k) c):=by
 have h1:=Finset.le_sup' (fun k=>inner ℝ (u k) d/(h k-inner ℝ (u k) c)) hk
 rw [←div_le_iff₀ (sub_pos.2 (hc k hk))]
 exact h1
lemma EJ (hbdd:Bornology.IsBounded (HW S u h)) {d:Aa} (hd:d≠0):
  0<EG S hS u h c d:=by
 by_contra hle
 push_neg at hle
 have hall:∀k∈S,inner ℝ (u k) d≤0:=fun k hk=>by
  have :=Em hS hc hk d
  have :=sub_pos.2 (hc k hk)
  nlinarith
 have hmem:∀s:ℝ,0≤ s→c+s•d∈HW S u h:=fun s hs k hk=>by
  rw [inner_add_right,inner_smul_right]
  nlinarith [hall k hk,hc k hk]
 obtain ⟨R,hR⟩:=hbdd.exists_norm_le
 have hdn:0<‖d‖:=norm_pos_iff.2 hd
 have hR0:‖c‖≤R:=by simpa using hR _ (hmem 0 le_rfl)
 set s:=(R+‖c‖+1)/‖d‖ with hsdef
 have hs0:0≤ s:=div_nonneg (by linarith [norm_nonneg c]) hdn.le
 have h1:=hR _ (hmem s hs0)
 have h2:‖s•d‖≤‖c+s•d‖+‖c‖:=by
  calc ‖s•d‖=‖(c+s•d)-c‖:=by rw [add_sub_cancel_left]
   _≤_:=norm_sub_le _ _
 rw [norm_smul,Real.norm_of_nonneg hs0,hsdef,div_mul_cancel₀ _ hdn.ne'] at h2
 linarith
lemma Hx (hbdd:Bornology.IsBounded (HW S u h)) {d:Aa} (hd:d≠0):
  Hv S hS u h c d∈HW S u h:=fun k hk=>by
 have hg:=EJ hS hc hbdd hd
 have h1:=Em hS hc hk d
 rw [Hv,inner_add_right,inner_smul_right]
 have :(EG S hS u h c d)⁻¹*inner ℝ (u k) d≤h k-inner ℝ (u k) c:=by
  rw [inv_mul_le_iff₀ hg];exact h1
 linarith
lemma Hw (hbdd:Bornology.IsBounded (HW S u h)) {d:Aa} (hd:d≠0):
  ∃k∈S,Hv S hS u h c d∈HL S u h k:=by
 obtain ⟨k,hk,hkeq⟩:=Finset.exists_mem_eq_sup' hS
  (fun k=>inner ℝ (u k) d/(h k-inner ℝ (u k) c))
 refine ⟨k,hk,Hx hS hc hbdd hd,?_⟩
 have hg:=EJ hS hc hbdd hd
 have hδ:=sub_pos.2 (hc k hk)
 have hgk:EG S hS u h c d=inner ℝ (u k) d/(h k-inner ℝ (u k) c):=hkeq
 rw [Hv,inner_add_right,inner_smul_right,hgk]
 have hne:inner ℝ (u k) d≠0:=by
  intro h0;rw [hgk,h0,zero_div] at hg;exact lt_irrefl _ hg
 field_simp
 ring
lemma EI {i:ι} (hi:i∈S) {x:Aa} (hx:x∈HL S u h i):
  EG S hS u h c (x-c)=1:=by
 apply le_antisymm
 ·refine Finset.sup'_le hS _ fun k hk=>?_
  rw [div_le_one (sub_pos.2 (hc k hk)),inner_sub_right]
  linarith [hx.1 k hk]
 ·have hδ:=sub_pos.2 (hc i hi)
  unfold EG
  refine le_trans ?_ (Finset.le_sup' _ hi)
  simp only [inner_sub_right,hx.2]
  rw [div_self hδ.ne']
lemma Hy {i:ι} (hi:i∈S) {x:Aa} (hx:x∈HL S u h i):
  Hv S hS u h c (x-c)=x:=by
 rw [Hv,EI hS hc hi hx,inv_one,one_smul,add_sub_cancel]
end Gauge
lemma DC {S:Finset ι} {u:ι→Aa} {h:ι→ℝ} {b:ι}
  (hub:‖u b‖=1) {q₀:Aa} (hq₀:inner ℝ (u b) q₀=h b)
  (hq₀':∀k∈S,k≠b→inner ℝ (u k) q₀<h k) {c:Aa} (hcb:inner ℝ (u b) c<h b)
  (N:Finset Aa) (hN:∀n∈N,n≠0):
  ∃q:Aa,inner ℝ (u b) q=h b∧(∀ k∈S,k≠b→inner ℝ (u k) q<h k)∧
   ∀n∈N,inner ℝ n (q-c)≠0:=by
 have hub2:inner ℝ (u b) (u b)=(1:ℝ):=by
  rw [real_inner_self_eq_norm_sq,hub];norm_num
 set Pr:Aa→Aa:=fun v=>v-inner ℝ (u b) v•u b with hPr
 have hPr_perp:∀v,inner ℝ (u b) (Pr v)=0:=fun v=>by
  simp only [Pr,inner_sub_right,inner_smul_right,hub2,mul_one,sub_self]
 have hPr_symm:∀n v,inner ℝ n (Pr v)=inner ℝ (Pr n) v:=fun n v=>by
  simp only [Pr,inner_sub_right,inner_sub_left,inner_smul_right,inner_smul_left,
   RCLike.conj_to_real,real_inner_comm (u b) n,real_inner_comm v (u b)]
  ring
 set E:Fin 3→Aa:=fun k=>EuclideanSpace.single k 1
 set α:Aa→ℝ:=fun n=>inner ℝ n (Pr (E 0))
 set β:Aa→ℝ:=fun n=>inner ℝ n (Pr (E 1))
 set γ:Aa→ℝ:=fun n=>inner ℝ n (Pr (E 2))
 have hcoef:∀n,Pr n≠0→α n≠0∨β n≠0∨γ n≠0:=by
  intro n hn
  by_contra hcon
  push_neg at hcon
  apply hn
  ext k
  have hk:inner ℝ (Pr n) (E k)=0:=by
   fin_cases k
   ·rw [←hPr_symm];exact hcon.1
   ·rw [←hPr_symm];exact hcon.2.1
   ·rw [←hPr_symm];exact hcon.2.2
  simpa [E,EuclideanSpace.inner_single_right] using hk
 have hs:∀ᶠ s in 𝓝[≠] (0:ℝ),∀n∈N,(α n≠0∨β n≠0)→α n+β n*s≠0:=by
  rw [eventually_all_finset]
  intro n _
  by_cases hab:α n≠0∨β n≠0
  ·filter_upwards [Cr _ _ hab] with s hs _ using hs
  ·exact Eventually.of_forall fun s h=>absurd h hab
 obtain ⟨s,hs⟩:=hs.exists
 have ht:∀ᶠ t in 𝓝[≠] (0:ℝ),∀n∈N,Pr n≠0→(α n+β n*s)+γ n*t≠0:=by
  rw [eventually_all_finset]
  intro n hn
  by_cases hP:Pr n≠0
  ·have hab:α n+β n*s≠0∨γ n≠0:=by
    by_cases h1:α n+β n*s≠0
    ·exact Or.inl h1
    ·right
     rcases hcoef n hP with h2 | h2 | h2
     ·exact absurd (hs n hn (Or.inl h2)) h1
     ·exact absurd (hs n hn (Or.inr h2)) h1
     ·exact h2
   filter_upwards [Cr _ _ hab] with t ht _ using ht
  ·exact Eventually.of_forall fun t h=>absurd h hP
 obtain ⟨t,ht⟩:=ht.exists
 set w:Aa:=Pr (E 0)+s•Pr (E 1)+t•Pr (E 2) with hw
 have hw_perp:inner ℝ (u b) w=0:=by
  simp only [w,inner_add_right,inner_smul_right,hPr_perp,mul_zero,add_zero]
 have hw_n:∀n∈N,Pr n≠0→inner ℝ n w≠0:=by
  intro n hn hP
  have :=ht n hn hP
  simp only [w,inner_add_right,inner_smul_right]
  simp only [α,β,γ] at this
  rw [mul_comm s,mul_comm t]
  exact this
 have hε:∀ᶠ ε in 𝓝[≠] (0:ℝ),
   (∀ n∈N,Pr n≠0→inner ℝ n (q₀-c)+inner ℝ n w*ε≠0)∧
   (∀ k∈S,k≠b→inner ℝ (u k) q₀+ε*inner ℝ (u k) w<h k):=by
  refine Eventually.and ?_ ?_
  ·rw [eventually_all_finset]
   intro n hn
   by_cases hP:Pr n≠0
   ·filter_upwards [Cr _ _ (Or.inr (hw_n n hn hP))] with ε hε _
     using hε
   ·exact Eventually.of_forall fun ε h=>absurd h hP
  ·rw [eventually_all_finset]
   intro k hk
   apply nhdsWithin_le_nhds
   by_cases hkb:k=b
   ·exact Eventually.of_forall fun ε h=>absurd hkb h
   ·have hc:Continuous fun ε:ℝ=>inner ℝ (u k) q₀+ε*inner ℝ (u k) w:=by fun_prop
    have :=hc.continuousAt (x:=0) |>.eventually (gt_mem_nhds (by
     simpa using hq₀' k hk hkb))
    filter_upwards [this] with ε hε _ using hε
 obtain ⟨ε,hε1,hε2⟩:=hε.exists
 refine ⟨q₀+ε•w,?_,?_,?_⟩
 ·rw [inner_add_right,inner_smul_right,hw_perp,mul_zero,add_zero,hq₀]
 ·intro k hk hkb
  rw [inner_add_right,inner_smul_right]
  exact hε2 k hk hkb
 ·intro n hn
  by_cases hP:Pr n≠0
  ·have :=hε1 n hn hP
   rw [show q₀+ε•w-c=(q₀-c)+ε•w by abel,inner_add_right,inner_smul_right,
    mul_comm]
   exact this
  ·push_neg at hP
   have hn':n=inner ℝ (u b) n•u b:=by
    have :n-inner ℝ (u b) n•u b=0:=hP
    exact sub_eq_zero.1 this
   have hcoef0:inner ℝ (u b) n≠0:=by
    intro h0
    rw [h0,zero_smul] at hn'
    exact hN n hn hn'
   rw [hn',inner_smul_left,RCLike.conj_to_real,inner_sub_right,inner_add_right,
    inner_smul_right,hw_perp,mul_zero,add_zero,hq₀]
   exact mul_ne_zero hcoef0 (sub_pos.2 hcb).ne'
theorem Hf {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hbdd:Bornology.IsBounded (HW S u h))
  (hfac:A3 S u h):
  ∀U⊆S,U.Nonempty→U≠S→∃i∈U,∃j∈S,j∉U∧Hd S u h i j<0:=by
 intro U hUS hU hU'
 by_contra hcon
 push_neg at hcon
 obtain ⟨a,haU⟩:=hU
 have haS:=hUS haU
 obtain ⟨b,hbS,hbU⟩:∃b∈S,b∉U:=by
  by_contra hc
  push_neg at hc
  exact hU' (Finset.Subset.antisymm hUS hc)
 have hab:a≠b:=fun e=>hbU (e▸haU)
 have hSne:S.Nonempty:=⟨a,haS⟩
 obtain ⟨c,hc⟩:=DE hfac haS hbS hab
 have hfac':=hfac
 choose! pt hpt1 hpt2 using hfac'
 have hpt_facet:∀i∈S,pt i∈HL S u h i:=fun i hi=>
  ⟨fun k hk=>by
    by_cases hki:k=i
    ·subst hki;exact (hpt1 k hi).le
    ·exact (hpt2 i hi k hk hki).le,hpt1 i hi⟩
 have hsub:∀i∈U,∀j∈S,j∉U→
   (HL S u h i∩HL S u h j).Subsingleton:=by
  intro i hi j hj hjU
  have hiS:=hUS hi
  have hij:i≠j:=fun e=>hjU (e▸hi)
  have heq:Hd S u h i j=0:=
   le_antisymm (Hh S u h hij) (hcon i hi j hj hjU)
  unfold Hd at heq
  rw [if_neg hij,neg_eq_zero,div_eq_zero_iff] at heq
  rcases heq with hd | hs
  ·intro x hx y hy
   have hbdd':Bornology.IsBounded (HL S u h i∩HL S u h j):=
    hbdd.subset fun z hz=>hz.1.1
   have :=Metric.dist_le_diam_of_mem hbdd' hx hy
   rw [hd] at this
   exact dist_le_zero.1 this
  ·intro x hx y _
   exfalso
   rw [Real.sqrt_eq_zero'] at hs
   set cc:=inner ℝ (u i) (u j) with hcc
   have hnorm:‖u j-cc•u i‖^2=1-cc^2:=by
    rw [@norm_sub_sq_real,norm_smul,inner_smul_right,hu j hj,hu i hiS,real_inner_comm,
     ←hcc,Real.norm_eq_abs,mul_one,sq_abs]
    ring
   have hzero:u j-cc•u i=0:=by
    have :‖u j-cc•u i‖^2≤0:=by rw [hnorm];linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff (n:=2) (by norm_num) |>.1
     (le_antisymm this (sq_nonneg _)))
   have hujc:u j=cc•u i:=sub_eq_zero.1 hzero
   have e1:h j=cc*h i:=by
    rw [←hx.2.2,hujc,inner_smul_left,RCLike.conj_to_real,hx.1.2]
   have e2:=hpt2 i hiS j hj (Ne.symm hij)
   rw [hujc,inner_smul_left,RCLike.conj_to_real,hpt1 i hiS] at e2
   linarith
 set P:Set Aa:= ⋃ i∈U, ⋃ j∈S \ U,(HL S u h i∩HL S u h j) with hPdef
 have hPfin:P.Finite:=by
  refine Set.Finite.biUnion (Finset.finite_toSet U) fun i hi=>?_
  refine Set.Finite.biUnion (Finset.finite_toSet _) fun j hj=>?_
  have hj':=Finset.mem_sdiff.1 hj
  exact (hsub i hi j hj'.1 hj'.2).finite
 set p:=pt a with hp
 have hpF:p∈HL S u h a:=hpt_facet a haS
 have hpc:p-c≠0:=by
  intro h0
  have :p=c:=sub_eq_zero.1 h0
  have :=hc a haS
  rw [← ‹p=c›,hp,hpt1 a haS] at this
  exact lt_irrefl _ this
 set nrm:Aa→Aa:=fun x=>Classical.choose (DK (p-c) (x-c))
 have hnrm:∀x,nrm x≠0∧inner ℝ (nrm x) (p-c)=0∧inner ℝ (nrm x) (x-c)=0:=
  fun x=>Classical.choose_spec (DK (p-c) (x-c))
 set N:Finset Aa:=insert (nrm p) (hPfin.toFinset.image nrm)
 have hN:∀n∈N,n≠0:=by
  intro n hn
  rcases Finset.mem_insert.1 hn with rfl | hn
  ·exact (hnrm p).1
  ·obtain ⟨x,_,rfl⟩:=Finset.mem_image.1 hn
   exact (hnrm x).1
 obtain ⟨q,hqb,hqk,hqN⟩:=DC (S:=S) (hu b hbS) (hpt1 b hbS)
  (hpt2 b hbS) (hc b hbS) N hN
 have hqF:q∈HL S u h b:=
  ⟨fun k hk=>by
    by_cases hkb:k=b
    ·subst hkb;exact hqb.le
    ·exact (hqk k hk hkb).le,hqb⟩
 have hq_star:inner ℝ (nrm p) (q-c)≠0:=hqN _ (Finset.mem_insert_self _ _)
 have hq_P:∀x∈P,inner ℝ (nrm x) (q-c)≠0:=fun x hx=>
  hqN _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x,hPfin.mem_toFinset.2 hx,rfl⟩))
 set d:ℝ→Aa:=fun t=>(1-t)•(p-c)+t•(q-c) with hd
 have hd0:d 0=p-c:=by simp [d]
 have hd1:d 1=q-c:=by simp [d]
 have hdne:∀t∈Set.Icc (0:ℝ) 1,d t≠0:=by
  intro t ht h0
  rcases eq_or_lt_of_le ht.1 with h | h
  ·subst h;rw [hd0] at h0;exact hpc h0
  ·have :inner ℝ (nrm p) (d t)=t*inner ℝ (nrm p) (q-c):=by
    simp only [d,inner_add_right,inner_smul_right,(hnrm p).2.1,mul_zero,zero_add]
   rw [h0,inner_zero_right] at this
   exact mul_ne_zero h.ne' hq_star this.symm
 set γ:ℝ→Aa:=fun t=>Hv S hSne u h c (d t) with hγ
 have hγ0:γ 0=p:=by
  simp only [γ,hd0];exact Hy hSne hc haS hpF
 have hγ1:γ 1=q:=by
  simp only [γ,hd1];exact Hy hSne hc hbS hqF
 have hγcont:ContinuousOn γ (Set.Icc 0 1):=by
  have hdc:Continuous d:=by fun_prop
  have hgc:ContinuousOn (fun t=>EG S hSne u h c (d t)) (Set.Icc 0 1):=
   ((EH hSne).comp hdc).continuousOn
  have hginv:ContinuousOn (fun t=>(EG S hSne u h c (d t))⁻¹) (Set.Icc 0 1):=
   hgc.inv₀ fun t ht=>(EJ hSne hc hbdd (hdne t ht)).ne'
  exact continuousOn_const.add (hginv.smul hdc.continuousOn)
 have havoid:∀t∈Set.Icc (0:ℝ) 1,γ t∉P:=by
  intro t ht hP
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  ·subst h0
   rw [hγ0] at hP
   simp only [P,Set.mem_iUnion,Finset.mem_sdiff] at hP
   obtain ⟨i,hi,j,⟨hjS,hjU⟩,hpi,hpj⟩:=hP
   have hij:i≠j:=fun e=>hjU (e▸hi)
   by_cases hia:i=a
   ·subst hia
    have :=hpt2 i haS j hjS (Ne.symm hij)
    rw [hpj.2] at this
    exact lt_irrefl _ this
   ·have :=hpt2 a haS i (hUS hi) hia
    rw [hpi.2] at this
    exact lt_irrefl _ this
  ·set y:=γ t
   have hg:=EJ hSne hc hbdd (hdne t ht)
   have hy:d t=EG S hSne u h c (d t)•(y-c):=by
    simp only [y,γ,Hv,add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
   have :inner ℝ (nrm y) (d t)=t*inner ℝ (nrm y) (q-c):=by
    simp only [d,inner_add_right,inner_smul_right,(hnrm y).2.1,mul_zero,zero_add]
   rw [hy,inner_smul_right,(hnrm y).2.2,mul_zero] at this
   exact mul_ne_zero hpos.ne' (hq_P y hP) this.symm
 set A:Set Aa:= ⋃ i∈U,HL S u h i
 set B:Set Aa:= ⋃ j∈S \ U,HL S u h j
 have hA:IsClosed A:=isClosed_biUnion_finset fun i _=>HM S u h i
 have hB:IsClosed B:=isClosed_biUnion_finset fun j _=>HM S u h j
 have hT1:=hγcont.preimage_isClosed_of_isClosed isClosed_Icc hA
 have hT2:=hγcont.preimage_isClosed_of_isClosed isClosed_Icc hB
 have hcover:Set.Icc (0:ℝ) 1⊆(Set.Icc 0 1∩γ ⁻¹' A)∪(Set.Icc 0 1∩γ ⁻¹' B):=by
  intro t ht
  obtain ⟨k,hk,hkF⟩:=Hw hSne hc hbdd (hdne t ht)
  by_cases hkU:k∈U
  ·exact Or.inl ⟨ht,Set.mem_biUnion hkU hkF⟩
  ·exact Or.inr ⟨ht,Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hk,hkU⟩) hkF⟩
 have h0:(Set.Icc (0:ℝ) 1∩(Set.Icc 0 1∩γ ⁻¹' A)).Nonempty:=
  ⟨0,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,by
    simp only [Set.mem_preimage,hγ0];exact Set.mem_biUnion haU hpF⟩
 have h1:(Set.Icc (0:ℝ) 1∩(Set.Icc 0 1∩γ ⁻¹' B)).Nonempty:=
  ⟨1,⟨by norm_num,by norm_num⟩,⟨by norm_num,by norm_num⟩,by
    simp only [Set.mem_preimage,hγ1]
    exact Set.mem_biUnion (Finset.mem_sdiff.2 ⟨hbS,hbU⟩) hqF⟩
 obtain ⟨t,ht,⟨-,htA⟩,⟨-,htB⟩⟩:=
  isPreconnected_closed_iff.1 isPreconnected_Icc _ _ hT1 hT2 hcover h0 h1
 apply havoid t ht
 simp only [Set.mem_preimage,A,B,Set.mem_iUnion] at htA htB
 obtain ⟨i,hi,hti⟩:=htA
 obtain ⟨j,hj,htj⟩:=htB
 exact Set.mem_biUnion hi (Set.mem_biUnion hj ⟨hti,htj⟩)
end
end PolytopeConnected
section MixedVolume
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
def JZ (x y z:Aa):ℝ:=
 x 0*(y 1*z 2-y 2*z 1)-x 1*(y 0*z 2-y 2*z 0)+x 2*(y 0*z 1-y 1*z 0)
lemma Jf (x y z:Aa):JZ y z x=JZ x y z:=by
 unfold JZ;ring
def Fs (u:ι→Aa) (nbr:ι→ℕ→ι) (i:ι) (f:ι→ℝ) (m:ℕ):ℝ:=
 (f (nbr i m)-inner ℝ (u i) (u (nbr i m))*f i)/ √(1-inner ℝ (u i) (u (nbr i m))^2)
def BJ (cij cik cjk ai bi bj bk ci cj ck:ℝ):ℝ:=
 ai*((bj-cij*bi)*(ck-cik*ci)+(cj-cij*ci)*(bk-cik*bi)-
  (cjk-cij*cik)*((bj-cij*bi)*(cj-cij*ci)/(1-cij^2)+
    (bk-cik*bi)*(ck-cik*ci)/(1-cik^2)))
lemma BK (c12 c13 c23 a1 a2 a3 b1 b2 b3 x1 x2 x3:ℝ)
  (h12:1-c12^2≠0) (h13:1-c13^2≠0) (h23:1-c23^2≠0):
  BJ c12 c13 c23 a1 b1 b2 b3 x1 x2 x3+BJ c23 c12 c13 a2 b2 b3 b1 x2 x3 x1+
    BJ c13 c23 c12 a3 b3 b1 b2 x3 x1 x2=
   BJ c12 c13 c23 b1 a1 a2 a3 x1 x2 x3+BJ c23 c12 c13 b2 a2 a3 a1 x2 x3 x1+
    BJ c13 c23 c12 b3 a3 a1 a2 x3 x1 x2:=by
 unfold BJ
 field_simp
 ring
lemma CD {θ cij cik cjk sij sik V bi bj bk ci cj ck:ℝ}
  (hsij:sij^2=1-cij^2) (hsik:sik^2=1-cik^2)
  (hsij0:sij≠0) (hsik0:sik≠0) (hsin0:sin θ≠0)
  (hsin:sin θ*(sij*sik)=V) (hcos:cos θ*(sij*sik)=cjk-cij*cik):
  CB θ ((bj-cij*bi)/sij) ((bk-cik*bi)/sik) ((cj-cij*ci)/sij)
    ((ck-cik*ci)/sik)=
   BJ cij cik cjk 1 bi bj bk ci cj ck/V:=by
 have hV:V≠0:=by rw [←hsin];exact mul_ne_zero hsin0 (mul_ne_zero hsij0 hsik0)
 have h1:1-cij^2≠0:=by rw [←hsij];exact pow_ne_zero 2 hsij0
 have h2:1-cik^2≠0:=by rw [←hsik];exact pow_ne_zero 2 hsik0
 have hcos':cos θ=(cjk-cij*cik)/(sij*sik):=by
  rw [eq_div_iff (mul_ne_zero hsij0 hsik0)];exact hcos
 have hsin':sin θ=V/(sij*sik):=by
  rw [eq_div_iff (mul_ne_zero hsij0 hsik0)];exact hsin
 unfold CB BJ
 rw [hcos',hsin']
 rw [←hsij,←hsik]
 field_simp
structure AN (S:Finset ι) (u:ι→Aa) (k:ι→ℕ) (nbr:ι→ℕ→ι)
  (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)):Prop where
 nondeg:∀i∈S,∀m<k i,inner ℝ (u i) (u (nbr i m))^2<1
 sin_ne:∀i∈S,∀m<k i,sin (θ i m)≠0
 sin_eq:∀i∈S,∀m<k i,
  sin (θ i m)*(√(1-inner ℝ (u i) (u (nbr i m))^2)*
   √(1-inner ℝ (u i) (u (nbr i ((m+1) % k i)))^2))=
   JZ (u i) (u (nbr i m)) (u (nbr i ((m+1) % k i)))
 cos_eq:∀i∈S,∀m<k i,
  cos (θ i m)*(√(1-inner ℝ (u i) (u (nbr i m))^2)*
   √(1-inner ℝ (u i) (u (nbr i ((m+1) % k i)))^2))=
   inner ℝ (u (nbr i m)) (u (nbr i ((m+1) % k i)))-
    inner ℝ (u i) (u (nbr i m))*inner ℝ (u i) (u (nbr i ((m+1) % k i)))
 tri_nondeg:∀t∈T,inner ℝ (u t.1) (u t.2.1)^2<1∧inner ℝ (u t.1) (u t.2.2)^2<1∧
  inner ℝ (u t.2.1) (u t.2.2)^2<1
 flags:∀F:ι→ι→ι→ℝ,
  ∑i∈S,∑m∈range (k i),F i (nbr i m) (nbr i ((m+1) % k i))=
   ∑t∈T,(F t.1 t.2.1 t.2.2+F t.2.1 t.2.2 t.1+F t.2.2 t.1 t.2.1)
def EC (u:ι→Aa) (a b c:ι→ℝ) (i j j':ι):ℝ:=
 BJ (inner ℝ (u i) (u j)) (inner ℝ (u i) (u j')) (inner ℝ (u j) (u j'))
  (a i) (b i) (b j) (b j') (c i) (c j) (c j')/JZ (u i) (u j) (u j')
lemma Fq {S:Finset ι} {u:ι→Aa} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:AN S u k nbr θ T) (a b c:ι→ℝ):
  ∑i∈S,a i*HI (k i) (θ i) (Fs u nbr i b) (Fs u nbr i c)=
   ∑i∈S,∑m∈range (k i),EC u a b c i (nbr i m) (nbr i ((m+1) % k i)):=by
 refine Finset.sum_congr rfl fun i hi=>?_
 unfold HI
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun m hm=>?_
 have hm':=Finset.mem_range.1 hm
 have hk:0<k i:=by omega
 have hm1:(m+1) % k i<k i:=Nat.mod_lt _ hk
 have hnd:=hL.nondeg i hi m hm'
 have hnd':=hL.nondeg i hi _ hm1
 have hs:∀x:ℝ,x^2<1→ √(1-x^2)^2=1-x^2∧ √(1-x^2)≠0:=fun x hx=>
  ⟨Real.sq_sqrt (by linarith),(Real.sqrt_pos.2 (by linarith)).ne'⟩
 obtain ⟨hs1,hs1'⟩:=hs _ hnd
 obtain ⟨hs2,hs2'⟩:=hs _ hnd'
 unfold Fs EC
 rw [CD hs1 hs2 hs1' hs2' (hL.sin_ne i hi m hm') (hL.sin_eq i hi m hm')
  (hL.cos_eq i hi m hm')]
 unfold BJ
 ring
theorem Fr {S:Finset ι} {u:ι→Aa} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:AN S u k nbr θ T) (a b c:ι→ℝ):
  ∑i∈S,a i*HI (k i) (θ i) (Fs u nbr i b) (Fs u nbr i c)=
   ∑i∈S,b i*HI (k i) (θ i) (Fs u nbr i a) (Fs u nbr i c):=by
 rw [Fq hL,Fq hL,hL.flags,hL.flags]
 refine Finset.sum_congr rfl fun t ht=>?_
 obtain ⟨p,q,r⟩:=t
 obtain ⟨h1,h2,h3⟩:=hL.tri_nondeg _ ht
 simp only at h1 h2 h3⊢
 unfold EC
 have e1:JZ (u q) (u r) (u p)=JZ (u p) (u q) (u r):=Jf _ _ _
 have e2:JZ (u r) (u p) (u q)=JZ (u p) (u q) (u r):=by unfold JZ;ring
 rw [e1,e2]
 rw [real_inner_comm (u p) (u q),real_inner_comm (u p) (u r),real_inner_comm (u q) (u r)]
 rw [←add_div,←add_div,←add_div,←add_div]
 congr 1
 exact BK _ _ _ _ _ _ _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
theorem Df {S:Finset ι} {u:ι→Aa} {k:ι→ℕ} {nbr:ι→ℕ→ι}
  {θ:ι→ℕ→ℝ} {T:Finset (ι×ι×ι)}
  (hL:AN S u k nbr θ T) (M:ι→ι→ℝ) (h:ι→ℝ)
  (hrow:∀f:ι→ℝ,∀i∈S,-∑ j∈S,M i j*f j=
    HI (k i) (θ i) (Fs u nbr i h) (Fs u nbr i f))
  (f:ι→ℝ):
  -Hq S M f=∑i∈S,h i*HN (k i) (θ i) (Fs u nbr i f):=by
 have e1:-Hq S M f=∑i∈S,f i*(-∑ j∈S,M i j*f j):=by
  unfold Hq
  rw [←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [mul_neg,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _=>?_
  ring
 rw [e1]
 rw [Finset.sum_congr rfl fun i hi=>by rw [hrow f i hi],Fr hL]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [HK]
end
end MixedVolume
section FacetLinks
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
def CS (k:ℕ) (θ p:ℕ→ℝ) (m:ℕ):ℝ:=
 (p ((m+k-1) % k)-p m*cos (θ ((m+k-1) % k)))/sin (θ ((m+k-1) % k))+
   (p ((m+1) % k)-p m*cos (θ m))/sin (θ m)
theorem HJ (k:ℕ) (θ p g:ℕ→ℝ):
  HI k θ p g=∑m∈range k,CS k θ p m*g m:=by
 set A:ℕ→ℝ:=fun m=>p ((m+1) % k)/sin (θ m)-cos (θ m)/sin (θ m)*p m
 set B:ℕ→ℝ:=fun m=>p m/sin (θ m)-cos (θ m)/sin (θ m)*p ((m+1) % k)
 have e1:HI k θ p g=
   ∑m∈range k,A m*g m+∑m∈range k,B m*g ((m+1) % k):=by
  unfold HI CB
  rw [←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _=>?_
  simp only [A,B]
  ring
 have e2:∑m∈range k,B m*g ((m+1) % k)=
   ∑m∈range k,B ((m+k-1) % k)*g m:=by
  rw [←J9 k (fun m=>B ((m+k-1) % k)*g m)]
  refine Finset.sum_congr rfl fun m hm=>?_
  have hm':=Finset.mem_range.1 hm
  congr 2
  rcases Nat.lt_or_ge (m+1) k with h | h
  ·rw [Nat.mod_eq_of_lt h,show m+1+k-1=m+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt hm']
  ·have :m+1=k:=by omega
   rw [this,Nat.mod_self,show 0+k-1=m by omega,Nat.mod_eq_of_lt hm']
 rw [e1,e2,←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun m hm=>?_
 have hm':=Finset.mem_range.1 hm
 have hk:0<k:=by omega
 have hidx:((m+k-1) % k+1) % k=m:=by
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  ·subst h0
   rw [show 0+k-1=k-1 by omega,Nat.mod_eq_of_lt (show k-1<k by omega),
    Nat.sub_add_cancel hk,
    Nat.mod_self]
  ·rw [show m+k-1=(m-1)+k by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega:m-1<k),Nat.sub_add_cancel hpos,Nat.mod_eq_of_lt hm']
 simp only [A,B,CS,hidx]
 ring
theorem Hi (S:Finset ι) (u:ι→Aa) (h:ι→ℝ) {i:ι} (hi:i∈S)
  (f:ι→ℝ):
  -∑ j∈S,Hd S u h i j*f j=
   ∑j∈S.erase i,Metric.diam (HL S u h i∩HL S u h j)*
    ((f j-inner ℝ (u i) (u j)*f i)/ √(1-inner ℝ (u i) (u j)^2)):=by
 rw [←Finset.add_sum_erase S _ hi]
 unfold Hd
 rw [if_pos rfl,Finset.sum_mul,neg_add,←Finset.sum_neg_distrib,←Finset.sum_neg_distrib,
  ←Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun j hj=>?_
 rw [if_neg (Finset.ne_of_mem_erase hj).symm]
 ring
theorem Dg {S:Finset ι} {u:ι→Aa} {h:ι→ℝ} {k:ι→ℕ}
  {nbr:ι→ℕ→ι} {θ:ι→ℕ→ℝ} (h':ι→ℝ) {i:ι} (hi:i∈S)
  (hmem:∀m<k i,nbr i m∈S.erase i)
  (hinj:∀m<k i,∀m'<k i,nbr i m=nbr i m'→m=m')
  (hlen:∀m<k i,CS (k i) (θ i) (Fs u nbr i h') m=
    Metric.diam (HL S u h i∩HL S u h (nbr i m)))
  (hzero:∀j∈S.erase i,(∀ m<k i,nbr i m≠j)→
    Metric.diam (HL S u h i∩HL S u h j)=0)
  (f:ι→ℝ):
  -∑ j∈S,Hd S u h i j*f j=
   HI (k i) (θ i) (Fs u nbr i h') (Fs u nbr i f):=by
 rw [Hi S u h hi,HJ]
 set I:=(range (k i)).image (nbr i)
 have hI:I⊆S.erase i:=by
  intro j hj
  obtain ⟨m,hm,rfl⟩:=Finset.mem_image.1 hj
  exact hmem m (Finset.mem_range.1 hm)
 rw [←Finset.sum_subset hI ?_]
 ·rw [Finset.sum_image fun m hm m' hm' e=>
   hinj m (Finset.mem_range.1 hm) m' (Finset.mem_range.1 hm') e]
  refine Finset.sum_congr rfl fun m hm=>?_
  rw [hlen m (Finset.mem_range.1 hm)]
  rfl
 ·intro j hj hjI
  rw [hzero j hj fun m hm e=>hjI (Finset.mem_image.2 ⟨m,Finset.mem_range.2 hm,e⟩),
   zero_mul]
end
end FacetLinks
section SimplicialFan
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
def Dz (v:ι→Aa) (τ:Finset ι):Set Aa:=
 {z | ∃c:ι→ℝ,(∀ i∈τ,0≤ c i)∧z=∑i∈τ,c i•v i}
structure AM (S:Finset ι) (v:ι→Aa) (T:Finset (Finset ι)):Prop where
 subset:∀τ∈T,τ⊆S
 card:∀τ∈T,τ.card=3
 indep:∀τ∈T,LinearIndependent ℝ (fun i:τ=>v i)
 complete:∀z:Aa,∃τ∈T,z∈Dz v τ
 inter:∀τ∈T,∀τ'∈T,Dz v τ∩Dz v τ'=Dz v (τ∩τ')
def A4 (T:Finset (Finset ι)) (i j:ι):Prop:=
 i≠j∧∃τ∈T,i∈τ∧j∈τ
lemma E3 (v:ι→Aa) (r:ι→ℝ) (τ:Finset ι) (hr:∀i∈τ,0< r i):
  Dz (fun i=>r i•v i) τ=Dz v τ:=by
 ext z
 constructor
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨fun i=>c i*r i,fun i hi=>mul_nonneg (hc i hi) (hr i hi).le,?_⟩
  refine Finset.sum_congr rfl fun i _=>?_
  simp [smul_smul]
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨fun i=>c i/r i,fun i hi=>div_nonneg (hc i hi) (hr i hi).le,?_⟩
  refine Finset.sum_congr rfl fun i hi=>?_
  simp only [smul_smul]
  rw [div_mul_cancel₀ _ (hr i hi).ne']
lemma AM.smul {S:Finset ι} {v:ι→Aa} {T:Finset (Finset ι)}
  (hfan:AM S v T) (r:ι→ℝ) (hr:∀i∈S,0< r i):
  AM S (fun i=>r i•v i) T where
 subset:=hfan.subset
 card:=hfan.card
 indep:=by
  intro τ hτ
  have hli:=hfan.indep τ hτ
  have :=hli.units_smul (fun i:τ=>Units.mk0 (r i) (hr i (hfan.subset τ hτ i.2)).ne')
  convert this using 1
  funext i
  rfl
 complete:=by
  intro z
  obtain ⟨τ,hτ,hz⟩:=hfan.complete z
  refine ⟨τ,hτ,?_⟩
  rwa [E3 v r τ fun i hi=>hr i (hfan.subset τ hτ hi)]
 inter:=by
  intro τ hτ τ' hτ'
  rw [E3 v r τ fun i hi=>hr i (hfan.subset τ hτ hi),
   E3 v r τ' fun i hi=>hr i (hfan.subset τ' hτ' hi),
   E3 v r (τ∩τ') fun i hi=>
    hr i (hfan.subset τ hτ (Finset.mem_inter.1 hi).1)]
  exact hfan.inter τ hτ τ' hτ'
end
end SimplicialFan
section FanGeometry
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma Cl {a b c d:Aa} (hind:LinearIndependent ℝ ![a,b,c])
  (ha:inner ℝ a d=0) (hb:inner ℝ b d=0) (hc:inner ℝ c d=0):d=0:=by
 have hspan:=hind.span_eq_top_of_card_eq_finrank (by simp)
 have hd:d∈(Submodule.span ℝ (Set.range ![a,b,c]))ᗮ:=by
  rw [Submodule.mem_orthogonal']
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  ·rintro _ ⟨k,rfl⟩
   fin_cases k<;>simp [real_inner_comm,ha,hb,hc]
  ·simp
  ·intro x y _ _ hx hy;rw [inner_add_right,hx,hy,add_zero]
  ·intro r x _ hx;rw [inner_smul_right,hx,mul_zero]
 rw [hspan,Submodule.top_orthogonal_eq_bot] at hd
 simpa using hd
lemma Ed {a b n:Aa} (ha:‖a‖=1) (hb:‖b‖=1)
  (hab:inner ℝ a b^2<1) (hn:n≠0) (hna:inner ℝ a n=0) (hnb:inner ℝ b n=0):
  LinearIndependent ℝ ![a,b,n] :=by
 rw [Fintype.linearIndependent_iff]
 intro w hw
 simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hw
 have haa:inner ℝ a a=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,ha];norm_num
 have hbb:inner ℝ b b=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hb];norm_num
 have hnn:0< inner ℝ n n:=real_inner_self_pos.2 hn
 have e1:=congrArg (fun v=>inner ℝ a v) hw
 have e2:=congrArg (fun v=>inner ℝ b v) hw
 have e3:=congrArg (fun v=>inner ℝ n v) hw
 simp only [inner_add_right,inner_smul_right,inner_zero_right] at e1 e2 e3
 rw [real_inner_comm a b] at e2
 rw [real_inner_comm a n,real_inner_comm b n] at e3
 rw [haa,hna] at e1
 rw [hbb,hnb] at e2
 rw [hna,hnb] at e3
 have h2:w 2=0:=by
  have :w 2*inner ℝ n n=0:=by linarith
  rcases mul_eq_zero.1 this with h | h
  ·exact h
  ·linarith
 rw [h2] at e1 e2
 set c:=inner ℝ a b
 have h0:w 0*(1-c^2)=0:=by linear_combination e1-c*e2
 have h0':w 0=0:=by
  rcases mul_eq_zero.1 h0 with h | h
  ·exact h
  ·exfalso;linarith
 have h1:w 1=0:=by rw [h0'] at e2;linarith
 intro i;fin_cases i<;>simp [h0',h1,h2]
lemma Cj {a b n d:Aa} (ha:‖a‖=1) (hb:‖b‖=1)
  (hab:inner ℝ a b^2<1) (hn:n≠0) (hna:inner ℝ a n=0) (hnb:inner ℝ b n=0)
  (hda:inner ℝ a d=0) (hdb:inner ℝ b d=0):
  d=(inner ℝ d n/‖n‖^2)•n:=by
 have hind:=Ed ha hb hab hn hna hnb
 have hn2:‖n‖^2≠0:=by positivity
 have :=Cl hind (d:=d-(inner ℝ d n/‖n‖^2)•n)
  (by rw [inner_sub_right,inner_smul_right,hda,hna];ring)
  (by rw [inner_sub_right,inner_smul_right,hdb,hnb];ring)
  (by rw [inner_sub_right,inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm]
      field_simp;ring)
 exact sub_eq_zero.1 this
lemma Ce {a b n v:Aa} (ha:‖a‖=1) (hb:‖b‖=1)
  (hab:inner ℝ a b^2<1) (hn:n≠0) (hna:inner ℝ a n=0) (hnb:inner ℝ b n=0)
  (hv:inner ℝ v n=0):∃α β:ℝ,v=α•a+β•b:=by
 have hind:=Ed ha hb hab hn hna hnb
 set c:=inner ℝ a b with hc
 have hd:(1-c^2)≠0:=by nlinarith
 have haa:inner ℝ a a=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,ha];norm_num
 have hbb:inner ℝ b b=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hb];norm_num
 have hna':inner ℝ n a=0:=by rw [real_inner_comm];exact hna
 have hnb':inner ℝ n b=0:=by rw [real_inner_comm];exact hnb
 have hnv:inner ℝ n v=0:=by rw [real_inner_comm];exact hv
 refine ⟨(inner ℝ a v-c*inner ℝ b v)/(1-c^2),
  (inner ℝ b v-c*inner ℝ a v)/(1-c^2),?_⟩
 have :=Cl hind (d:=v-((inner ℝ a v-c*inner ℝ b v)/(1-c^2))•a
   -((inner ℝ b v-c*inner ℝ a v)/(1-c^2))•b)
  (by simp only [inner_sub_right,inner_smul_right,haa,←hc];field_simp;ring)
  (by simp only [inner_sub_right,inner_smul_right,hbb,real_inner_comm a b,←hc]
      field_simp;ring)
  (by simp only [inner_sub_right,inner_smul_right,hna',hnb',hnv];ring)
 rw [sub_sub,sub_eq_zero] at this
 exact this
lemma Aq {α β c:ℝ} (hc:c<1) (hunit:α^2+β^2+2*α*β*c=1)
  (hpos:¬(0<α∧0<β)):α+β≤1:=by
 by_contra h
 push_neg at h
 rcases le_or_gt α 0 with h1 | h1
 ·nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 (show (0:ℝ)≤β by linarith)]
 ·have :β≤0:=by
   by_contra h2;exact hpos ⟨h1,by linarith⟩
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h1.le this]
lemma Cf {α β c:ℝ} (hc:c<1)
  (hunit:α^2+β^2+2*α*β*c=1) (hsum:α+β=1):
  (α=1∧β=0)∨(α=0∧β=1):=by
 have hab:α*β*(1-c)=0:=by nlinarith
 have hab':α*β=0:=by
  rcases mul_eq_zero.1 hab with h | h
  ·exact h
  ·exfalso;linarith
 rcases mul_eq_zero.1 hab' with h | h
 ·right;constructor<;>linarith
 ·left;constructor<;>linarith
lemma E0 (v:ι→Aa) (τ:Finset ι):Dz v τ=AO.B7 v τ:=by
 ext z;constructor
 ·rintro ⟨c,hc,rfl⟩
  refine ⟨fun k=>if k∈τ then c k else 0,fun k=>?_,?_⟩
  ·by_cases hk:k∈τ
   ·simp only [hk,if_true];exact hc k hk
   ·simp [hk]
  ·exact Finset.sum_congr rfl fun k hk=>by simp [hk]
 ·rintro ⟨c,hc,rfl⟩;exact ⟨c,fun k _=>hc k,rfl⟩
lemma F9 (v:ι→Aa) (τ:Finset ι):IsClosed (Dz v τ):=by
 rw [E0];exact AO.F7 v τ
lemma J1 (v:ι→Aa) {B τ:Finset ι} (hB:B⊆τ) (c:ι→ℝ):
  ∑m∈τ,(if m∈B then c m else 0)•v m=∑m∈B,c m•v m:=by
 simp only [ite_smul,zero_smul]
 rw [Finset.sum_ite_mem,Finset.inter_eq_right.2 hB]
lemma J3 (v:ι→Aa) {τ:Finset ι} {k:ι} (hk:k∈τ):
  ∑m∈τ,(if m=k then (1:ℝ) else 0)•v m=v k:=by
 simp only [ite_smul,zero_smul,one_smul]
 rw [Finset.sum_ite_eq' τ k,if_pos hk]
variable {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)}
lemma AM.coeff_eq_zero (hfan:AM S u T) {τ:Finset ι} (hτ:τ∈T)
  (c:ι→ℝ) (hc:∑k∈τ,c k•u k=0):∀k∈τ,c k=0:=by
 have hli:=hfan.indep τ hτ
 rw [Fintype.linearIndependent_iff] at hli
 intro k hk
 have :=hli (fun i:τ=>c i) (by rw [←hc];exact Finset.sum_coe_sort τ (fun i=>c i•u i))
 exact this ⟨k,hk⟩
lemma AM.I3 (hfan:AM S u T) {k:ι}
  (hk:∃σ∈T,k∈σ) {τ B:Finset ι} (hτ:τ∈T) (hB:B⊆τ) (hkB:k∉B):
  u k∉Dz u B:=by
 rintro ⟨c,hc,hck⟩
 obtain ⟨σ,hσ,hkσ⟩:=hk
 by_cases hkτ:k∈τ
 ·have :=hfan.coeff_eq_zero hτ
   (fun m=>(if m∈B then c m else 0)-if m=k then 1 else 0) (by
     simp only [sub_smul,Finset.sum_sub_distrib]
     rw [J1 u hB,J3 u hkτ,←hck,sub_self]) k hkτ
  simp [hkB] at this
 ·have h1:u k∈Dz u τ:=
   ⟨fun m=>if m∈B then c m else 0,fun m _=>by
     by_cases hm:m∈B
     ·simp only [hm,if_true];exact hc m hm
     ·simp [hm],by rw [J1 u hB];exact hck⟩
  have h2:u k∈Dz u σ:=
   ⟨fun m=>if m=k then 1 else 0,fun m _=>by dsimp only;split_ifs<;>norm_num,
     (J3 u hkσ).symm⟩
  have h3:u k∈Dz u (τ∩σ):=by
   rw [←hfan.inter τ hτ σ hσ];exact ⟨h1,h2⟩
  obtain ⟨d,_,hdk⟩:=h3
  have hsub:τ∩σ⊆σ:=Finset.inter_subset_right
  have :=hfan.coeff_eq_zero hσ
   (fun m=>(if m∈τ∩σ then d m else 0)-if m=k then 1 else 0) (by
     simp only [sub_smul,Finset.sum_sub_distrib]
     rw [J1 u hsub,J3 u hkσ,←hdk,sub_self]) k hkσ
  simp [hkτ] at this
lemma AM.D3 (hfan:AM S u T) {τ:Finset ι}
  (hτ:τ∈T) {i j:ι} (hi:i∈τ) (hj:j∈τ) (hij:i≠j) {n:Aa} (hn:n≠0)
  (hni:inner ℝ (u i) n=0) (hnj:inner ℝ (u j) n=0):
  ∃τ'∈T,i∈τ'∧j∈τ'∧∃b∈τ',inner ℝ (u b) n<0:=by
 set z:=u i+u j
 set y:ℕ→Aa:=fun m=>z-(1/((m:ℝ)+1))•n
 choose τf hτf hyf using fun m:ℕ=>hfan.complete (y m)
 obtain ⟨⟨τ',hτ'⟩,hinf⟩:=Finite.exists_infinite_fiber (fun m:ℕ=>(⟨τf m,hτf m⟩:T))
 have hfib:∀m∈(fun m:ℕ=>(⟨τf m,hτf m⟩:T)) ⁻¹' {⟨τ',hτ'⟩},τf m=τ':=by
  intro m hm
  simpa using hm
 have hlim:Tendsto y atTop (𝓝 z):=by
  have :Tendsto (fun m:ℕ=>(1/((m:ℝ)+1))) atTop (𝓝 0):=
   tendsto_one_div_add_atTop_nhds_zero_nat
  have :=(tendsto_const_nhds (x:=z)).sub (this.smul_const n)
  simpa [y] using this
 have hfreq:∃ᶠ m in atTop,y m∈Dz u τ':=by
  rw [Nat.frequently_atTop_iff_infinite]
  refine (Set.infinite_coe_iff.1 hinf).mono fun m hm=>?_
  have :=hyf m
  rwa [hfib m hm] at this
 have hz:z∈Dz u τ':=(F9 u τ').mem_of_frequently_of_tendsto hfreq hlim
 have hzτ:z∈Dz u τ:=
  ⟨fun m=>(if m=i then 1 else 0)+if m=j then 1 else 0,
    fun m _=>by dsimp only;split_ifs<;>norm_num,by
     simp only [add_smul,Finset.sum_add_distrib]
     rw [J3 u hi,J3 u hj]⟩
 have hzI:z∈Dz u (τ∩τ'):=by rw [←hfan.inter τ hτ τ' hτ'];exact ⟨hzτ,hz⟩
 obtain ⟨d,_,hdz⟩:=hzI
 have hsub:τ∩τ'⊆τ:=Finset.inter_subset_left
 have hrel:∀k∈τ,(if k∈τ∩τ' then d k else 0)-
   ((if k=i then (1:ℝ) else 0)+if k=j then 1 else 0)=0:=by
  refine hfan.coeff_eq_zero hτ _ ?_
  simp only [sub_smul,add_smul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [J1 u hsub,J3 u hi,J3 u hj,←hdz,sub_self]
 have hiτ':i∈τ':=by
  by_contra h
  have :=hrel i hi
  simp [h,hij] at this
 have hjτ':j∈τ':=by
  by_contra h
  have :=hrel j hj
  simp [h,hij.symm] at this
 refine ⟨τ',hτ',hiτ',hjτ',?_⟩
 obtain ⟨m,hm⟩:=(Set.infinite_coe_iff.1 hinf).nonempty
 have hym:=hyf m
 rw [hfib m hm] at hym
 obtain ⟨β,hβ,hβy⟩:=hym
 by_contra hcon
 push_neg at hcon
 have h1:inner ℝ (y m) n=-(1/((m:ℝ)+1))*‖n‖^2:=by
  simp only [y,z,inner_sub_left,inner_add_left,inner_smul_left,hni,hnj,
   real_inner_self_eq_norm_sq,RCLike.conj_to_real]
  ring
 have h2:0≤ inner ℝ (y m) n:=by
  rw [hβy,sum_inner]
  exact Finset.sum_nonneg fun v hv=>by
   rw [inner_smul_left,RCLike.conj_to_real];exact mul_nonneg (hβ v hv) (hcon v hv)
 have h3:0<‖n‖:=norm_pos_iff.2 hn
 have h4:(0:ℝ)<1/((m:ℝ)+1)*‖n‖^2:=by positivity
 linarith
end
end FanGeometry
section FanApprox
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
variable {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)}
lemma CV {ui uj ua ub n p₀ p₁ x y:Aa} {hi hj ha hb t:ℝ}
  (hui:‖ui‖=1) (huj:‖uj‖=1) (hc:inner ℝ ui uj^2<1) (hn:n≠0)
  (hni:inner ℝ ui n=0) (hnj:inner ℝ uj n=0)
  (hna:0< inner ℝ ua n) (hnb:inner ℝ ub n<0)
  (hi0:inner ℝ ui p₀=hi) (hi1:inner ℝ ui p₁=hi)
  (hj0:inner ℝ uj p₀=hj) (hj1:inner ℝ uj p₁=hj)
  (ha0:inner ℝ ua p₀=ha) (ha1:inner ℝ ua p₁≤ha)
  (hb1:inner ℝ ub p₁=hb)
  (hxi:inner ℝ ui x=hi+t) (hxj:inner ℝ uj x=hj+t)
  (hxa:inner ℝ ua x≤ha+t) (hxb:inner ℝ ub x≤hb+t)
  (hyi:inner ℝ ui y=hi+t) (hyj:inner ℝ uj y=hj+t)
  (hya:inner ℝ ua y≤ha+t) (hyb:inner ℝ ub y≤hb+t):
  dist x y≤‖p₀-p₁‖+t*(((1-inner ℝ ua ((1+inner ℝ ui uj)⁻¹•(ui+uj)))/
   inner ℝ ua n-(1-inner ℝ ub ((1+inner ℝ ui uj)⁻¹•(ui+uj)))/inner ℝ ub n)*‖n‖):=by
 set c:=inner ℝ ui uj with hcdef
 have hc1:1+c≠0:=by nlinarith
 set e:Aa:=(1+c)⁻¹•(ui+uj) with he
 have hui':inner ℝ ui ui=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hui];norm_num
 have huj':inner ℝ uj uj=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,huj];norm_num
 have hei:inner ℝ ui e=1:=by
  rw [he,inner_smul_right,inner_add_right,hui',←hcdef];exact inv_mul_cancel₀ hc1
 have hej:inner ℝ uj e=1:=by
  rw [he,inner_smul_right,inner_add_right,huj',real_inner_comm ui uj,←hcdef,add_comm c 1]
  exact inv_mul_cancel₀ hc1
 set A:=inner ℝ ua n
 set B:=inner ℝ ub n
 set Ka:=1-inner ℝ ua e
 set Kb:=1-inner ℝ ub e
 have hperp:∀d:Aa,inner ℝ ui d=0→inner ℝ uj d=0→
  d=(inner ℝ d n/‖n‖^2)•n:=fun d h1 h2=>Cj hui huj hc hn hni hnj h1 h2
 have key:∀w:Aa,inner ℝ ui w=hi+t→inner ℝ uj w=hj+t→
   inner ℝ ua w≤ha+t→inner ℝ ub w≤hb+t→
   w-t•e-p₀=(inner ℝ (w-t•e-p₀) n/‖n‖^2)•n∧
   inner ℝ (w-t•e-p₀) n/‖n‖^2≤t*Ka/A∧
   inner ℝ (p₁-p₀) n/‖n‖^2+t*Kb/B≤ inner ℝ (w-t•e-p₀) n/‖n‖^2:=by
  intro w hwi hwj hwa hwb
  have hd:=hperp (w-t•e-p₀)
   (by rw [inner_sub_right,inner_sub_right,inner_smul_right,hei,hwi,hi0];ring)
   (by rw [inner_sub_right,inner_sub_right,inner_smul_right,hej,hwj,hj0];ring)
  have hd1:=hperp (p₁-p₀) (by rw [inner_sub_right,hi0,hi1,sub_self])
   (by rw [inner_sub_right,hj0,hj1,sub_self])
  refine ⟨hd,?_,?_⟩
  ·have h1:inner ℝ ua (w-t•e-p₀)≤t*Ka:=by
    rw [inner_sub_right,inner_sub_right,inner_smul_right,ha0];simp only [Ka];linarith
   rw [hd,inner_smul_right] at h1
   rw [le_div_iff₀ hna];linarith
  ·have h2:inner ℝ ub (w-t•e-p₀)-inner ℝ ub (p₁-p₀)≤t*Kb:=by
    rw [inner_sub_right,inner_sub_right,inner_smul_right,inner_sub_right]
    simp only [Kb];linarith
   rw [hd,hd1,inner_smul_right,inner_smul_right] at h2
   have :t*Kb/B≤ inner ℝ (w-t•e-p₀) n/‖n‖^2-inner ℝ (p₁-p₀) n/‖n‖^2:=by
    rw [div_le_iff_of_neg hnb];linarith
   linarith
 obtain ⟨hx1,hx2,hx3⟩:=key x hxi hxj hxa hxb
 obtain ⟨hy1,hy2,hy3⟩:=key y hyi hyj hya hyb
 set σx:=inner ℝ (x-t•e-p₀) n/‖n‖^2
 set σy:=inner ℝ (y-t•e-p₀) n/‖n‖^2
 set ρ:=inner ℝ (p₁-p₀) n/‖n‖^2
 have hd1:p₁-p₀=ρ•n:=Cj hui huj hc hn hni hnj
  (by rw [inner_sub_right,hi0,hi1,sub_self]) (by rw [inner_sub_right,hj0,hj1,sub_self])
 have hρ:ρ≤0:=by
  have :inner ℝ ua (p₁-p₀)≤0:=by rw [inner_sub_right];linarith
  rw [hd1,inner_smul_right] at this
  by_contra h;push_neg at h;nlinarith
 have hxy:x-y=(σx-σy)•n:=by
  rw [sub_smul,←hx1,←hy1];abel
 have hp:‖p₀-p₁‖=-ρ*‖n‖:=by
  rw [←neg_sub,norm_neg,hd1,norm_smul,Real.norm_eq_abs,abs_of_nonpos hρ]
 rw [dist_eq_norm,hxy,norm_smul,Real.norm_eq_abs,hp]
 have hab: |σx-σy| ≤t*Ka/A-ρ-t*Kb/B:=by
  rw [abs_le];constructor<;>linarith
 have hn0:0≤‖n‖:=norm_nonneg _
 have :t*((Ka/A-Kb/B)*‖n‖)=(t*Ka/A-t*Kb/B)*‖n‖:=by ring
 rw [this]
 have :=mul_le_mul_of_nonneg_right hab hn0
 linarith
lemma Ey {ui uj:Aa} (hui:‖ui‖=1) (huj:‖uj‖=1)
  (hc:inner ℝ ui uj^2<1):
  inner ℝ ui ((1+inner ℝ ui uj)⁻¹•(ui+uj))=1∧
   inner ℝ uj ((1+inner ℝ ui uj)⁻¹•(ui+uj))=1:=by
 have hc1:1+inner ℝ ui uj≠0:=by nlinarith
 have hui':inner ℝ ui ui=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hui];norm_num
 have huj':inner ℝ uj uj=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,huj];norm_num
 constructor
 ·rw [inner_smul_right,inner_add_right,hui'];exact inv_mul_cancel₀ hc1
 ·rw [inner_smul_right,inner_add_right,huj',real_inner_comm ui uj,add_comm _ (1:ℝ)]
  exact inv_mul_cancel₀ hc1
lemma Cc {S:Finset ι} {u:ι→Aa} {h:ι→ℝ} {i j:ι}
  (hu:∀k∈S,‖u k‖=1) (hiS:i∈S) (hjS:j∈S) (hc:inner ℝ (u i) (u j)^2<1)
  (hcone:∀k∈S,k≠i→k≠j→∀α β:ℝ,u k=α•u i+β•u j→¬(0≤α∧0≤β))
  {p₀ p₁:Aa} (hne:p₀≠p₁) (hp₀:∀k∈S,inner ℝ (u k) p₀≤h k)
  (hp₁:∀k∈S,inner ℝ (u k) p₁≤h k)
  (hi0:inner ℝ (u i) p₀=h i) (hi1:inner ℝ (u i) p₁=h i)
  (hj0:inner ℝ (u j) p₀=h j) (hj1:inner ℝ (u j) p₁=h j)
  {lam:ℝ} (hl0:0<lam) (hl1:lam<1):
  ∀ᶠ t in 𝓝[>] (0:ℝ),p₀+lam•(p₁-p₀)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j))∈
   HL S u (fun k=>h k+t) i∩HL S u (fun k=>h k+t) j:=by
 set c:=inner ℝ (u i) (u j) with hcdef
 set e:Aa:=(1+c)⁻¹•(u i+u j) with he
 set w:=p₀+lam•(p₁-p₀) with hw
 obtain ⟨hei,hej⟩:=Ey (hu i hiS) (hu j hjS) hc
 have hwk:∀k,inner ℝ (u k) w=(1-lam)*inner ℝ (u k) p₀+lam*inner ℝ (u k) p₁:=by
  intro k;rw [hw,inner_add_right,inner_smul_right,inner_sub_right];ring
 have hc1:c<1:=by nlinarith
 have hke:∀k∈S,inner ℝ (u k) p₀=h k→inner ℝ (u k) p₁=h k→inner ℝ (u k) e≤1:=by
  intro k hk hk0 hk1
  by_cases hki:k=i
  ·subst hki;exact hei.le
  by_cases hkj:k=j
  ·subst hkj;exact hej.le
  obtain ⟨n,hn0,hni,hnj⟩:=DK (u i) (u j)
  rw [real_inner_comm] at hni hnj
  have hd:=Cj (hu i hiS) (hu j hjS) hc hn0 hni hnj (d:=p₁-p₀)
   (by rw [inner_sub_right,hi0,hi1,sub_self]) (by rw [inner_sub_right,hj0,hj1,sub_self])
  set ρ:=inner ℝ (p₁-p₀) n/‖n‖^2
  have hρ:ρ≠0:=by
   intro h0;rw [h0,zero_smul,sub_eq_zero] at hd;exact hne hd.symm
  have hkn:inner ℝ (u k) n=0:=by
   have :inner ℝ (u k) (p₁-p₀)=0:=by rw [inner_sub_right,hk0,hk1,sub_self]
   rw [hd,inner_smul_right] at this
   rcases mul_eq_zero.1 this with h0 | h0
   ·exact absurd h0 hρ
   ·exact h0
  obtain ⟨α,β,hab⟩:=Ce (hu i hiS) (hu j hjS) hc hn0 hni hnj hkn
  have hpos:=hcone k hk hki hkj α β hab
  have hii:inner ℝ (u i) (u i)=(1:ℝ):=by
   rw [real_inner_self_eq_norm_sq,hu i hiS];norm_num
  have hjj:inner ℝ (u j) (u j)=(1:ℝ):=by
   rw [real_inner_self_eq_norm_sq,hu j hjS];norm_num
  have hunit:α^2+β^2+2*α*β*c=1:=by
   have h1:inner ℝ (u k) (u k)=(1:ℝ):=by
    rw [real_inner_self_eq_norm_sq,hu k hk];norm_num
   rw [hab] at h1
   simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    RCLike.conj_to_real,hii,hjj,real_inner_comm (u i) (u j),←hcdef] at h1
   linarith
  have hval:inner ℝ (u k) e=α+β:=by
   have h1:inner ℝ (u k) e=α*inner ℝ (u i) e+β*inner ℝ (u j) e:=by
    rw [hab,inner_add_left,inner_smul_left,inner_smul_left];simp
   rw [h1,hei,hej];ring
  rw [hval]
  exact Aq hc1 hunit fun h'=>hpos ⟨h'.1.le,h'.2.le⟩
 have hK:∀ᶠ t in 𝓝[>] (0:ℝ),∀k∈S,inner ℝ (u k) (w+t•e)≤h k+t:=by
  rw [Filter.eventually_all_finset]
  intro k hk
  by_cases hlt:inner ℝ (u k) w<h k
  ·have hcont:Tendsto (fun t:ℝ=>inner ℝ (u k) (w+t•e)-t) (𝓝[>] 0)
     (𝓝 (inner ℝ (u k) w)):=by
    have :=((by fun_prop:Continuous fun t:ℝ=>inner ℝ (u k) (w+t•e)-t).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
   filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with t ht
   linarith
  ·have h0:=hp₀ k hk
   have h1:=hp₁ k hk
   have hwle:inner ℝ (u k) w≤h k:=by rw [hwk];nlinarith
   have heq:inner ℝ (u k) w=h k:=le_antisymm hwle (not_lt.1 hlt)
   rw [hwk] at heq
   have hk0:inner ℝ (u k) p₀=h k:=by nlinarith
   have hk1:inner ℝ (u k) p₁=h k:=by nlinarith
   have :=hke k hk hk0 hk1
   filter_upwards [self_mem_nhdsWithin] with t (ht:0<t)
   rw [inner_add_right,inner_smul_right,hwk,hk0,hk1]
   nlinarith
 filter_upwards [hK] with t ht
 refine ⟨⟨ht,?_⟩,⟨ht,?_⟩⟩
 ·rw [inner_add_right,inner_smul_right,hwk,hi0,hi1,hei];ring
 ·rw [inner_add_right,inner_smul_right,hwk,hj0,hj1,hej];ring
lemma sum_single_smul (v:ι→Aa) {τ:Finset ι} {k:ι} (hk:k∈τ) (a:ℝ):
  ∑m∈τ,(if m=k then a else 0)•v m=a•v k:=by
 simp only [ite_smul,zero_smul]
 rw [Finset.sum_ite_eq' τ k,if_pos hk]
lemma B5 {a b:Aa} (ha:‖a‖=1) (hb:‖b‖=1) (hab:inner ℝ a b^2<1)
  {α β α' β':ℝ} (h:α•a+β•b=α'•a+β'•b):α=α'∧β=β':=by
 have haa:inner ℝ a a=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,ha];norm_num
 have hbb:inner ℝ b b=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hb];norm_num
 have e1:=congrArg (fun v=>inner ℝ a v) h
 have e2:=congrArg (fun v=>inner ℝ b v) h
 simp only [inner_add_right,inner_smul_right,haa,hbb,real_inner_comm a b] at e1 e2
 set c:=inner ℝ a b
 have h1:(α-α')*(1-c^2)=0:=by linear_combination e1-c*e2
 have h2:α=α':=by
  rcases mul_eq_zero.1 h1 with h | h
  ·linarith
  ·exfalso;nlinarith
 refine ⟨h2,?_⟩
 subst h2
 have :(β-β')*(1-c^2)=0:=by linear_combination e2-c*e1
 rcases mul_eq_zero.1 this with h | h
 ·linarith
 ·exfalso;nlinarith
lemma AM.Ez (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1)
  {τ:Finset ι} (hτ:τ∈T) {a b:ι} (ha:a∈τ) (hb:b∈τ) (hab:a≠b):
  inner ℝ (u a) (u b)^2<1:=by
 have hua:=hu a (hfan.subset τ hτ ha)
 have hub:=hu b (hfan.subset τ hτ hb)
 set c:=inner ℝ (u a) (u b) with hc
 by_contra hcon
 push_neg at hcon
 have hcs: |c| ≤1:=by
  have :=abs_real_inner_le_norm (u a) (u b)
  rw [hua,hub,one_mul] at this;exact this
 have hc2:c^2=1:=by nlinarith [abs_nonneg c,sq_abs c]
 have hsq:‖u a-c•u b‖^2=0:=by
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
   RCLike.conj_to_real,real_inner_self_eq_norm_sq,hua,hub,real_inner_comm (u a) (u b),←hc]
  nlinarith
 have hzero:u a-c•u b=0:=by
  rw [←norm_eq_zero];exact (pow_eq_zero_iff two_ne_zero).1 hsq
 have :=hfan.coeff_eq_zero hτ (fun m=>(if m=a then 1 else 0)-if m=b then c else 0) (by
  simp only [sub_smul,Finset.sum_sub_distrib]
  rw [sum_single_smul u ha,sum_single_smul u hb,one_smul];exact hzero) a ha
 simp [hab] at this
lemma AM.Ee (hfan:AM S u T) {p q r:ι}
  (hpq:p≠q) (hpr:p≠r) (hqr:q≠r) (hτ:({p,q,r}:Finset ι)∈T):
  LinearIndependent ℝ ![u p,u q,u r] :=by
 rw [Fintype.linearIndependent_iff]
 intro w hw
 simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
  Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons] at hw
 have hp:p∈({p,q,r}:Finset ι):=by simp
 have hq:q∈({p,q,r}:Finset ι):=by simp
 have hr:r∈({p,q,r}:Finset ι):=by simp
 have key:=hfan.coeff_eq_zero hτ
  (fun m=>((if m=p then w 0 else 0)+(if m=q then w 1 else 0))+
    if m=r then w 2 else 0) (by
    simp only [add_smul,Finset.sum_add_distrib]
    rw [sum_single_smul u hp,sum_single_smul u hq,sum_single_smul u hr];exact hw)
 have h0:=key p hp
 have h1:=key q hq
 have h2:=key r hr
 simp [hpq,hpr,hqr,hpq.symm,hpr.symm,hqr.symm] at h0 h1 h2
 intro m;fin_cases m<;>simp [h0,h1,h2]
lemma IU {ui uj ua:Aa} {α:ℝ} (hui:‖ui‖=1) (huj:‖uj‖=1)
  (hua:‖ua‖=1) (hc:inner ℝ ui uj^2<1) (hz:ui+uj=α•ua):α<2:=by
 have h1:inner ℝ (ui+uj) (ui+uj)=2+2*inner ℝ ui uj:=by
  simp only [inner_add_left,inner_add_right,real_inner_self_eq_norm_sq,hui,huj,
   real_inner_comm ui uj]
  ring
 have h2:inner ℝ (α•ua) (α•ua)=α^2:=by
  simp only [inner_smul_left,inner_smul_right,real_inner_self_eq_norm_sq,hua,
   RCLike.conj_to_real]
  ring
 rw [hz,h2] at h1
 have :inner ℝ ui uj<1:=by nlinarith
 nlinarith
lemma H4 {ui uj ua ub n:Aa} {αa αb:ℝ} (hui:‖ui‖=1) (huj:‖uj‖=1)
  (hua:‖ua‖=1) (hub:‖ub‖=1) (hcij:inner ℝ ui uj^2<1)
  (hcab:inner ℝ ua ub^2<1) (hn:n≠0) (hni:inner ℝ ui n=0)
  (hnj:inner ℝ uj n=0) (hna:inner ℝ ua n=0) (hnb:inner ℝ ub n=0)
  (hz:ui+uj=αa•ua+αb•ub)
  (hi:∀l m:ℝ,ui=l•ua+m•ub→¬(0<l∧0< m))
  (hj:∀l m:ℝ,uj=l•ua+m•ub→¬(0<l∧0< m))
  (hne:¬((ui=ua∧uj=ub)∨(ui=ub∧uj=ua))):αa+αb<2:=by
 obtain ⟨li,mi,hi'⟩:=Ce hua hub hcab hn hna hnb hni
 obtain ⟨lj,mj,hj'⟩:=Ce hua hub hcab hn hna hnb hnj
 set c:=inner ℝ ua ub with hc
 have hc1:c<1:=by nlinarith
 have haa:inner ℝ ua ua=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hua];norm_num
 have hbb:inner ℝ ub ub=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hub];norm_num
 have hunit:∀v:Aa,‖v‖=1→∀l m:ℝ,v=l•ua+m•ub→
   l^2+m^2+2*l*m*c=1:=by
  intro v hv l m hvlm
  have h1:inner ℝ v v=(1:ℝ):=by rw [real_inner_self_eq_norm_sq,hv];norm_num
  rw [hvlm] at h1
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
   RCLike.conj_to_real,haa,hbb,real_inner_comm ua ub,←hc] at h1
  linarith
 have hui1:=hunit ui hui li mi hi'
 have huj1:=hunit uj huj lj mj hj'
 have hcoef:αa=li+lj∧αb=mi+mj:=by
  refine B5 hua hub hcab ?_
  rw [←hz,hi',hj'];module
 have si:=Aq hc1 hui1 (hi li mi hi')
 have sj:=Aq hc1 huj1 (hj lj mj hj')
 rw [hcoef.1,hcoef.2]
 by_contra hcon
 have ei:li+mi=1:=by linarith
 have ej:lj+mj=1:=by linarith
 have hneq:ui≠uj:=by
  intro h;rw [h,real_inner_self_eq_norm_sq,huj] at hcij;norm_num at hcij
 rcases Cf hc1 hui1 ei with ⟨h1,h2⟩ | ⟨h1,h2⟩<;>
 rcases Cf hc1 huj1 ej with ⟨h3,h4⟩ | ⟨h3,h4⟩
 ·exact hneq (by rw [hi',hj',h1,h2,h3,h4])
 ·exact hne (Or.inl ⟨by rw [hi',h1,h2];simp,by rw [hj',h3,h4];simp⟩)
 ·exact hne (Or.inr ⟨by rw [hi',h1,h2];simp,by rw [hj',h3,h4];simp⟩)
 ·exact hneq (by rw [hi',hj',h1,h2,h3,h4])
lemma AM.JS (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1)
  (hinj:∀i∈S,∀j∈S,u i=u j→i=j) (hused:∀i∈S,∃τ∈T,i∈τ)
  {τ:Finset ι} (hτ:τ∈T) {i j a b:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j)
  (hc:inner ℝ (u i) (u j)^2<1) (hne:¬A4 T i j) (ha:a∈τ) (hb:b∈τ)
  (hab:a≠b) {n:Aa} (hn0:n≠0) (hni:inner ℝ (u i) n=0)
  (hnj:inner ℝ (u j) n=0) {αa αb:ℝ} (hαa:0≤αa) (hαb:0≤αb)
  (hpa:0<αa→inner ℝ (u a) n=0) (hpb:0<αb→inner ℝ (u b) n=0)
  (hz:u i+u j=αa•u a+αb•u b):αa+αb<2:=by
 have haS:=hfan.subset τ hτ ha
 have hbS:=hfan.subset τ hτ hb
 rcases eq_or_lt_of_le hαa with h0 | hpa'
 ·rw [←h0,zero_smul,zero_add] at hz
  have :=IU (hu i hiS) (hu j hjS) (hu b hbS) hc hz
  linarith
 rcases eq_or_lt_of_le hαb with h0 | hpb'
 ·rw [←h0,zero_smul,add_zero] at hz
  have :=IU (hu i hiS) (hu j hjS) (hu a haS) hc hz
  linarith
 have hcab:=hfan.Ez hu hτ ha hb hab
 have hcone:∀k∈S,∀l m:ℝ,u k=l•u a+m•u b→¬(0<l∧0< m):=by
  intro k hk l m hlm ⟨hl,hm⟩
  by_cases hka:k=a
  ·subst hka
   have :=(B5 (hu k hk) (hu b hbS) hcab
    (show (1:ℝ)•u k+(0:ℝ)•u b=l•u k+m•u b by rw [←hlm];simp)).2
   linarith
  by_cases hkb:k=b
  ·subst hkb
   have :=(B5 (hu a haS) (hu k hk) hcab
    (show (0:ℝ)•u a+(1:ℝ)•u k=l•u a+m•u k by rw [←hlm];simp)).1
   linarith
  apply hfan.I3 (hused k hk) hτ (B:={a,b})
   (by intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
       rcases hx with rfl | rfl<;>assumption)
   (by simp [hka,hkb])
  refine ⟨fun x=>if x=a then l else m,fun x hx=>by
   dsimp only;split_ifs<;>linarith,?_⟩
  rw [Finset.sum_pair hab];simpa [hab.symm] using hlm
 refine H4 (hu i hiS) (hu j hjS) (hu a haS) (hu b hbS) hc hcab hn0 hni hnj
  (hpa hpa') (hpb hpb') hz (hcone i hiS) (hcone j hjS) ?_
 rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
 ·have e1:=hinj i hiS a haS h1
  have e2:=hinj j hjS b hbS h2
  subst e1;subst e2
  exact hne ⟨hij,τ,hτ,ha,hb⟩
 ·have e1:=hinj i hiS b hbS h1
  have e2:=hinj j hjS a haS h2
  subst e1;subst e2
  exact hne ⟨hij,τ,hτ,hb,ha⟩
lemma AM.Gh (hfan:AM S u T)
  (hu:∀i∈S,‖u i‖=1) (hinj:∀i∈S,∀j∈S,u i=u j→i=j)
  (hused:∀i∈S,∃τ∈T,i∈τ) {g:Finset ι→Aa} {h:ι→ℝ}
  (htight:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k)
  (hle:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤h k)
  {i j:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j) (hc:inner ℝ (u i) (u j)^2<1)
  (hne:¬A4 T i j):
  ∃C:ℝ,∀t:ℝ,0<t→∀x∈HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j,∀y∈HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j,dist x y≤C*t:=by
 obtain ⟨τ,hτ,α,hα,hz⟩:=hfan.complete (u i+u j)
 obtain ⟨n,hn0,hni,hnj⟩:=DK (u i) (u j)
 rw [real_inner_comm] at hni hnj
 set sα:=∑a∈τ,α a with hsα
 have hτS:=hfan.subset τ hτ
 have hslack:∀t:ℝ,∀x∈HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j,
   ∑a∈τ,α a*(h a+t-inner ℝ (u a) x)≤t*(sα-2):=by
  intro t x ⟨⟨_,hxi⟩,⟨_,hxj⟩⟩
  have e1:∑a∈τ,α a*inner ℝ (u a) x=inner ℝ (u i) x+inner ℝ (u j) x:=by
   rw [←inner_add_left,hz,sum_inner]
   exact Finset.sum_congr rfl fun a _=>by rw [inner_smul_left,RCLike.conj_to_real]
  have e2:∑a∈τ,α a*h a=inner ℝ (u i) (g τ)+inner ℝ (u j) (g τ):=by
   rw [←inner_add_left,hz,sum_inner]
   exact Finset.sum_congr rfl fun a ha=>by
    rw [inner_smul_left,RCLike.conj_to_real,htight τ hτ a ha]
  have e3:∑a∈τ,α a*(h a+t-inner ℝ (u a) x)=
    ∑a∈τ,α a*h a+t*sα-∑a∈τ,α a*inner ℝ (u a) x:=by
   rw [hsα,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
   exact Finset.sum_congr rfl fun a _=>by ring
  rw [e3,e1,e2]
  have :=hle τ hτ i hiS
  have :=hle τ hτ j hjS
  simp only at hxi hxj
  linarith
 have hslack_nonneg:∀t:ℝ,∀x∈HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j,∀a∈τ,0≤α a*(h a+t-inner ℝ (u a) x):=by
  intro t x ⟨⟨hxK,_⟩,_⟩ a ha
  have :=hxK a (hτS ha)
  exact mul_nonneg (hα a ha) (by simp only at this;linarith)
 have hsα0:0≤ sα:=Finset.sum_nonneg fun a ha=>hα a ha
 by_cases hA:∃a∈τ,0<α a∧inner ℝ (u a) n≠0
 ·obtain ⟨a,ha,hαa,hna⟩:=hA
  refine ⟨sα/α a/ |inner ℝ (u a) n| *‖n‖,fun t ht x hx y hy=>?_⟩
  have hbound:∀w∈HL S u (fun k=>h k+t) i∩
    HL S u (fun k=>h k+t) j,
    0≤h a+t-inner ℝ (u a) w∧h a+t-inner ℝ (u a) w≤t*sα/α a:=by
   intro w hw
   have h1:=hslack t w hw
   have h2:=Finset.single_le_sum (hslack_nonneg t w hw) ha
   have h3:=hslack_nonneg t w hw a ha
   refine ⟨(mul_nonneg_iff_of_pos_left hαa).1 h3,?_⟩
   rw [le_div_iff₀ hαa];nlinarith
  obtain ⟨hx1,hx2⟩:=hbound x hx
  obtain ⟨hy1,hy2⟩:=hbound y hy
  obtain ⟨⟨_,hxi⟩,⟨_,hxj⟩⟩:=hx
  obtain ⟨⟨_,hyi⟩,⟨_,hyj⟩⟩:=hy
  simp only at hxi hxj hyi hyj
  have hd:=Cj (hu i hiS) (hu j hjS) hc hn0 hni hnj (d:=x-y)
   (by rw [inner_sub_right,hxi,hyi,sub_self]) (by rw [inner_sub_right,hxj,hyj,sub_self])
  set σ:=inner ℝ (x-y) n/‖n‖^2
  have hσ: |σ| * |inner ℝ (u a) n| ≤t*sα/α a:=by
   have :inner ℝ (u a) (x-y)=σ*inner ℝ (u a) n:=by
    conv_lhs=>rw [hd]
    rw [inner_smul_right]
   rw [←abs_mul,←this,inner_sub_right,abs_le]
   constructor<;>linarith
  have hpos:0< |inner ℝ (u a) n| :=abs_pos.2 hna
  rw [dist_eq_norm,hd,norm_smul,Real.norm_eq_abs]
  have : |σ| ≤t*sα/α a/ |inner ℝ (u a) n| :=by rw [le_div_iff₀ hpos];exact hσ
  calc |σ| *‖n‖≤t*sα/α a/ |inner ℝ (u a) n| *‖n‖:=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
   _=sα/α a/ |inner ℝ (u a) n| *‖n‖*t:=by ring
 ·push_neg at hA
  have hlt:sα<2:=by
   obtain ⟨p,q,r,hpq,hpr,hqr,rfl⟩:=Finset.card_eq_three.1 (hfan.card _ hτ)
   have hp:p∈({p,q,r}:Finset ι):=by simp
   have hq:q∈({p,q,r}:Finset ι):=by simp
   have hr:r∈({p,q,r}:Finset ι):=by simp
   have hsum:∀F:ι→Aa,∑m∈({p,q,r}:Finset ι),F m=F p+F q+F r:=by
    intro F
    rw [Finset.sum_insert (by simp [hpq,hpr]),Finset.sum_insert (by simp [hqr]),
     Finset.sum_singleton,add_assoc]
   have hsumR:sα=α p+α q+α r:=by
    rw [hsα,Finset.sum_insert (by simp [hpq,hpr]),Finset.sum_insert (by simp [hqr]),
     Finset.sum_singleton,add_assoc]
   rw [hsum] at hz
   rw [hsumR]
   have two:=fun {a b:ι} (ha:a∈({p,q,r}:Finset ι)) (hb:b∈({p,q,r}:Finset ι))
     (hab:a≠b) (hz':u i+u j=α a•u a+α b•u b)=>
    hfan.JS hu hinj hused hτ hiS hjS hij hc hne ha hb hab hn0 hni hnj
     (hα a ha) (hα b hb) (hA a ha) (hA b hb) hz'
   by_cases hr0:α r=0
   ·rw [hr0,zero_smul,add_zero] at hz
    have :=two hp hq hpq hz;linarith
   by_cases hq0:α q=0
   ·rw [hq0,zero_smul,add_zero] at hz
    have :=two hp hr hpr hz;linarith
   by_cases hp0:α p=0
   ·rw [hp0,zero_smul,zero_add] at hz
    have :=two hq hr hqr hz;linarith
   exfalso
   have hpn:=hA p hp (lt_of_le_of_ne (hα p hp) (Ne.symm hp0))
   have hqn:=hA q hq (lt_of_le_of_ne (hα q hq) (Ne.symm hq0))
   have hrn:=hA r hr (lt_of_le_of_ne (hα r hr) (Ne.symm hr0))
   exact hn0 (Cl (hfan.Ee hpq hpr hqr hτ) hpn hqn hrn)
  refine ⟨0,fun t ht x hx y _=>?_⟩
  exfalso
  have h1:=hslack t x hx
  have h2:=Finset.sum_nonneg (hslack_nonneg t x hx)
  nlinarith
lemma AM.HX (hfan:AM S u T) (h:ι→ℝ):
  Bornology.IsBounded (HW S u h):=by
 choose τf hτf cf hcf hzf using fun y:Aa=>hfan.complete y
 set B:Aa→ℝ:=fun y=>∑a∈τf y,cf y a*h a
 have hB:∀y,∀x∈HW S u h,inner ℝ y x≤B y:=by
  intro y x hx
  conv_lhs=>rw [hzf y]
  rw [sum_inner]
  refine Finset.sum_le_sum fun a ha=>?_
  rw [inner_smul_left,RCLike.conj_to_real]
  exact mul_le_mul_of_nonneg_left (hx a (hfan.subset _ (hτf y) ha)) (hcf y a ha)
 set R:ℝ:=∑m:Fin 3,(|B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)|)
 have hcoord:∀x∈HW S u h,∀m:Fin 3, |x m| ≤R:=by
  intro x hx m
  have h1:=hB (EuclideanSpace.single m 1) x hx
  have h2:=hB (-EuclideanSpace.single m 1) x hx
  rw [EuclideanSpace.inner_single_left] at h1
  rw [inner_neg_left,EuclideanSpace.inner_single_left] at h2
  simp only [map_one,one_mul] at h1 h2
  have hle: |B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)| ≤R:=
   Finset.single_le_sum (f:=fun m:Fin 3=>
    |B (EuclideanSpace.single m 1)| + |B (-EuclideanSpace.single m 1)|)
    (fun _ _=>by positivity) (Finset.mem_univ m)
  rw [abs_le]
  constructor
  ·linarith [le_abs_self (B (-EuclideanSpace.single m 1)),abs_nonneg (B (EuclideanSpace.single m 1))]
  ·linarith [le_abs_self (B (EuclideanSpace.single m 1)),abs_nonneg (B (-EuclideanSpace.single m 1))]
 rw [Metric.isBounded_iff_subset_closedBall 0]
 refine ⟨3*R,fun x hx=>?_⟩
 rw [Metric.mem_closedBall,dist_zero_right]
 have hR:0≤R:=le_trans (abs_nonneg _) (hcoord x hx 0)
 calc ‖x‖= √(∑ m:Fin 3,‖x m‖^2):=EuclideanSpace.norm_eq x
  _≤ √((3*R)^2):=by
     apply Real.sqrt_le_sqrt
     simp only [Fin.sum_univ_three,Real.norm_eq_abs]
     have h0:=hcoord x hx 0
     have h1:=hcoord x hx 1
     have h2:=hcoord x hx 2
     nlinarith [abs_nonneg (x 0),abs_nonneg (x 1),abs_nonneg (x 2),sq_abs (x 0),
      sq_abs (x 1),sq_abs (x 2)]
  _=3*R:=Real.sqrt_sq (by positivity)
lemma Es {a b:Aa} (ha:‖a‖=1) (hb:‖b‖=1) (hab:a≠b):
  inner ℝ a b<1:=by
 have h1:=real_inner_le_norm a b
 rw [ha,hb,mul_one] at h1
 rcases lt_or_eq_of_le h1 with h | h
 ·exact h
 ·exfalso;apply hab
  have :‖a-b‖^2=0:=by
   rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm a b,h,ha,hb]
   ring
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))
lemma Dk (hu:∀i∈S,‖u i‖=1)
  (hinj:∀i∈S,∀j∈S,u i=u j→i=j) (hused:∀i∈S,∃τ∈T,i∈τ)
  {g:Finset ι→Aa} {h:ι→ℝ}
  (htight:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k)
  (hle:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤h k) {t:ℝ} (ht:0<t):
  A3 S u (fun k=>h k+t):=by
 intro i hi
 obtain ⟨τ,hτ,hiτ⟩:=hused i hi
 refine ⟨g τ+t•u i,?_,fun k hk hki=>?_⟩
 ·rw [inner_add_right,inner_smul_right,htight τ hτ i hiτ,real_inner_self_eq_norm_sq,
   hu i hi];ring
 ·have h1:=Es (hu k hk) (hu i hi) fun e=>hki (hinj k hk i hi e)
  rw [inner_add_right,inner_smul_right]
  have :=hle τ hτ k hk
  nlinarith
structure A7 (S:Finset ι) (u:ι→Aa) (T:Finset (Finset ι)) (W:ι→ι→ℝ)
  (g:Finset ι→Aa) (h:ι→ℝ):Prop where
 tight:∀τ∈T,∀k∈τ,inner ℝ (u k) (g τ)=h k
 le:∀τ∈T,∀k∈S,inner ℝ (u k) (g τ)≤h k
 jump:∀τ∈T,∀τ'∈T,τ≠τ'→∀i∈τ,∀j∈τ,i≠j→i∈τ'→j∈τ'→
  ‖g τ-g τ'‖=-W i j* √(1-inner ℝ (u i) (u j)^2)
lemma JM {f:ℝ→ℝ} {L C:ℝ} (hup:∀t,0<t→f t≤L+C*t)
  (hlow:∀δ>0,∀ᶠ t in 𝓝[>] (0:ℝ),L-δ≤f t):
  Tendsto f (𝓝[>] (0:ℝ)) (𝓝 L):=by
 rw [Metric.tendsto_nhds]
 intro ε hε
 have h1:∀ᶠ t in 𝓝[>] (0:ℝ),t<ε/(|C| +1):=
  nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
 filter_upwards [hlow (ε/2) (by positivity),h1,self_mem_nhdsWithin] with t ht1 ht2 ht3
 have ht3':(0:ℝ)<t:=ht3
 rw [Real.dist_eq,abs_lt]
 have hCt:C*t≤ |C| *t:=mul_le_mul_of_nonneg_right (le_abs_self C) ht3'.le
 have : |C| *t<ε:=by
  rw [lt_div_iff₀ (by positivity)] at ht2
  nlinarith [abs_nonneg C]
 constructor
 ·linarith
 ·linarith [hup t ht3']
lemma AM.CT (hfan:AM S u T)
  (hu:∀i∈S,‖u i‖=1) (hused:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} {g:Finset ι→Aa} {h:ι→ℝ} (hs:A7 S u T W g h)
  {i j:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j) (hc:inner ℝ (u i) (u j)^2<1)
  (hE:A4 T i j):
  Tendsto (fun t=>Metric.diam (HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j)) (𝓝[>] (0:ℝ))
   (𝓝 (-W i j* √(1-inner ℝ (u i) (u j)^2))):=by
 obtain ⟨_,τ,hτ,hiτ,hjτ⟩:=hE
 have hijτ:({i,j}:Finset ι)⊆τ:=by
  intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl | rfl<;>assumption
 have hcard:(τ \ {i,j}).card=1:=by
  rw [Finset.card_sdiff_of_subset hijτ,hfan.card τ hτ,Finset.card_pair hij]
 obtain ⟨a,ha⟩:=Finset.card_pos.1 (by rw [hcard];norm_num)
 rw [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at ha
 obtain ⟨haτ,hane⟩:=ha
 push_neg at hane
 obtain ⟨hai,haj⟩:=hane
 have haS:=hfan.subset τ hτ haτ
 obtain ⟨n₀,hn₀,hni₀,hnj₀⟩:=DK (u i) (u j)
 rw [real_inner_comm] at hni₀ hnj₀
 have hna₀:inner ℝ (u a) n₀≠0:=by
  intro h0
  obtain ⟨α,β,hab⟩:=Ce (hu i hiS) (hu j hjS) hc hn₀ hni₀ hnj₀ h0
  have :=hfan.coeff_eq_zero hτ (fun m=>((if m=a then 1 else 0)-if m=i then α else 0)-
   if m=j then β else 0) (by
    simp only [sub_smul,Finset.sum_sub_distrib]
    rw [sum_single_smul u haτ,sum_single_smul u hiτ,sum_single_smul u hjτ,one_smul,hab]
    abel) a haτ
  simp [hai,haj] at this
 obtain ⟨n,hn0,hni,hnj,hna⟩:∃n:Aa,n≠0∧inner ℝ (u i) n=0∧
   inner ℝ (u j) n=0∧0< inner ℝ (u a) n:=by
  rcases lt_or_gt_of_ne hna₀ with h0 | h0
  ·exact ⟨-n₀,neg_ne_zero.2 hn₀,by rw [inner_neg_right,hni₀,neg_zero],
    by rw [inner_neg_right,hnj₀,neg_zero],by rw [inner_neg_right];linarith⟩
  ·exact ⟨n₀,hn₀,hni₀,hnj₀,h0⟩
 obtain ⟨τ',hτ',hiτ',hjτ',b,hbτ',hnb⟩:=hfan.D3 hτ hiτ hjτ hij hn0 hni hnj
 have hbS:=hfan.subset τ' hτ' hbτ'
 have hττ':τ≠τ':=by
  intro heq
  subst heq
  have hbi:b≠i:=by rintro rfl;linarith
  have hbj:b≠j:=by rintro rfl;linarith
  have hba:b≠a:=by rintro rfl;linarith
  have h4:({i,j,a,b}:Finset ι)⊆τ:=by
   intro x hx;simp only [Finset.mem_insert,Finset.mem_singleton] at hx
   rcases hx with rfl | rfl | rfl | rfl<;>assumption
  have :=Finset.card_le_card h4
  rw [hfan.card τ hτ,Finset.card_insert_of_notMem (by simp [hij,hai.symm,hbi.symm]),
   Finset.card_insert_of_notMem (by simp [haj.symm,hbj.symm]),
   Finset.card_pair hba.symm] at this
  omega
 have hL:=hs.jump τ hτ τ' hτ' hττ' i hiτ j hjτ hij hiτ' hjτ'
 rw [←hL]
 set L:=‖g τ-g τ'‖
 set C:=((1-inner ℝ (u a) ((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))/inner ℝ (u a) n-
  (1-inner ℝ (u b) ((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))/inner ℝ (u b) n)*‖n‖
 have hdist:∀t:ℝ,0≤t→∀x∈HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j,∀y∈HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j,dist x y≤L+ |C| *t:=by
  intro t ht x ⟨⟨hxK,hxi⟩,⟨_,hxj⟩⟩ y ⟨⟨hyK,hyi⟩,⟨_,hyj⟩⟩
  have hxa:=hxK a haS
  have hxb:=hxK b hbS
  have hya:=hyK a haS
  have hyb:=hyK b hbS
  simp only at hxi hxj hyi hyj hxa hxb hya hyb
  have :=CV (hu i hiS) (hu j hjS) hc hn0 hni hnj hna hnb
   (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ') (hs.tight τ hτ j hjτ)
   (hs.tight τ' hτ' j hjτ') (hs.tight τ hτ a haτ) (hs.le τ' hτ' a haS)
   (hs.tight τ' hτ' b hbτ') hxi hxj hxa hxb hyi hyj hya hyb
  have :t*C≤ |C| *t:=by rw [mul_comm];exact mul_le_mul_of_nonneg_right (le_abs_self C) ht
  linarith
 have hup:∀t,0<t→Metric.diam (HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j)≤L+ |C| *t:=fun t ht=>
  Metric.diam_le_of_forall_dist_le (by positivity) (hdist t ht.le)
 refine JM hup fun δ hδ=>?_
 by_cases hLδ:L≤δ
 ·exact Filter.Eventually.of_forall fun t=>
   le_trans (by linarith:L-δ≤0) Metric.diam_nonneg
 push_neg at hLδ
 have hLpos:0<L:=hδ.trans hLδ
 have hne:g τ≠g τ':=fun e=>by simp [L,e] at hLpos
 have hcone:∀k∈S,k≠i→k≠j→∀α β:ℝ,u k=α•u i+β•u j→
   ¬(0≤α∧0≤β):=by
  intro k hk hki hkj α β hab ⟨hα,hβ⟩
  refine hfan.I3 (hused k hk) hτ hijτ (by simp [hki,hkj])
   ⟨fun x=>if x=i then α else β,fun x _=>by dsimp only;split_ifs<;>assumption,?_⟩
  rw [Finset.sum_pair hij];simpa [hij.symm] using hab
 set l₁:=δ/(2*L)
 have hl₁:0<l₁:=by positivity
 have hl₁':l₁<1/2:=by
  rw [div_lt_iff₀ (by positivity)];linarith
 have ev1:=Cc hu hiS hjS hc hcone hne (fun k hk=>hs.le τ hτ k hk)
  (fun k hk=>hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
  (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') hl₁ (by linarith)
 have ev2:=Cc hu hiS hjS hc hcone hne (fun k hk=>hs.le τ hτ k hk)
  (fun k hk=>hs.le τ' hτ' k hk) (hs.tight τ hτ i hiτ) (hs.tight τ' hτ' i hiτ')
  (hs.tight τ hτ j hjτ) (hs.tight τ' hτ' j hjτ') (lam:=1-l₁) (by linarith) (by linarith)
 filter_upwards [ev1,ev2,self_mem_nhdsWithin] with t h1 h2 (ht:0<t)
 have hbdd:Bornology.IsBounded (HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j):=
  Metric.isBounded_iff.2 ⟨_,hdist t ht.le⟩
 have hd:=Metric.dist_le_diam_of_mem hbdd h1 h2
 have hcalc:dist (g τ+l₁•(g τ'-g τ)+
   t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))
   (g τ+(1-l₁)•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))=
   (1-2*l₁)*L:=by
  rw [dist_eq_norm]
  have :g τ+l₁•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j))-
   (g τ+(1-l₁)•(g τ'-g τ)+t•((1+inner ℝ (u i) (u j))⁻¹•(u i+u j)))=
   (1-2*l₁)•(g τ-g τ'):=by module
  rw [this,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
 have :(1-2*l₁)*L=L-δ:=by
  simp only [l₁];field_simp
 linarith
lemma AM.Bw (hfan:AM S u T)
  (hu:∀i∈S,‖u i‖=1) (hinj:∀i∈S,∀j∈S,u i=u j→i=j)
  (hused:∀i∈S,∃τ∈T,i∈τ) {W:ι→ι→ℝ}
  (hsupp:∀i∈S,∀j∈S,i≠j→W i j≠0→A4 T i j)
  {g:Finset ι→Aa} {h:ι→ℝ} (hs:A7 S u T W g h)
  {i j:ι} (hiS:i∈S) (hjS:j∈S) (hij:i≠j):
  Tendsto (fun t=>Metric.diam (HL S u (fun k=>h k+t) i∩
   HL S u (fun k=>h k+t) j)/ √(1-inner ℝ (u i) (u j)^2)) (𝓝[>] (0:ℝ))
   (𝓝 (-W i j)):=by
 by_cases hc:inner ℝ (u i) (u j)^2<1
 ·have hs0:0< √(1-inner ℝ (u i) (u j)^2):=Real.sqrt_pos.2 (by linarith)
  have hlim:Tendsto (fun t=>Metric.diam (HL S u (fun k=>h k+t) i∩
    HL S u (fun k=>h k+t) j)) (𝓝[>] (0:ℝ))
    (𝓝 (-W i j* √(1-inner ℝ (u i) (u j)^2))):=by
   by_cases hE:A4 T i j
   ·exact hfan.CT hu hused hs hiS hjS hij hc hE
   ·have hW:W i j=0:=by
     by_contra h0;exact hE (hsupp i hiS j hjS hij h0)
    rw [hW,neg_zero,zero_mul]
    obtain ⟨C,hC⟩:=hfan.Gh hu hinj hused hs.tight hs.le hiS hjS hij hc hE
    refine JM (C:= |C|) (fun t ht=>?_) fun δ hδ=>
     Filter.Eventually.of_forall fun t=>
      le_trans (by linarith:(0:ℝ)-δ≤0) Metric.diam_nonneg
    rw [zero_add]
    exact Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy=>
     (hC t ht x hx y hy).trans (mul_le_mul_of_nonneg_right (le_abs_self C) ht.le)
  have :=hlim.div_const (√(1-inner ℝ (u i) (u j)^2))
  rwa [mul_div_assoc,div_self hs0.ne',mul_one] at this
 ·have hW:W i j=0:=by
   by_contra h0
   obtain ⟨_,τ,hτ,hiτ,hjτ⟩:=hsupp i hiS j hjS hij h0
   exact hc (hfan.Ez hu hτ hiτ hjτ hij)
  have : √(1-inner ℝ (u i) (u j)^2)=0:=Real.sqrt_eq_zero'.2 (by push_neg at hc;linarith)
  simp only [this,div_zero,hW,neg_zero]
  exact tendsto_const_nhds
theorem AM.G4 (hfan:AM S u T)
  (hu:∀i∈S,‖u i‖=1) (hinj:∀i∈S,∀j∈S,u i=u j→i=j)
  (hused:∀i∈S,∃τ∈T,i∈τ) {W:ι→ι→ℝ}
  (hsupp:∀i∈S,∀j∈S,i≠j→W i j≠0→A4 T i j)
  (hker:∀i∈S,∑j∈S,W i j•u j=0)
  {g:Finset ι→Aa} {h:ι→ℝ} (hs:A7 S u T W g h):
  ∀ε>0,∃h':ι→ℝ,Bornology.IsBounded (HW S u h')∧A3 S u h'∧
   ∀i∈S,∀j∈S, |Hd S u h' i j-W i j| <ε:=by
 intro ε hε
 have hent:∀i∈S,∀j∈S,Tendsto (fun t=>Hd S u (fun k=>h k+t) i j)
   (𝓝[>] (0:ℝ)) (𝓝 (W i j)):=by
  intro i hi j hj
  by_cases hij:i=j
  ·subst hij
   have hdiag:W i i=∑k∈S.erase i,-W i k*inner ℝ (u i) (u k):=by
    have h1:=congrArg (fun v=>inner ℝ (u i) v) (hker i hi)
    simp only [inner_sum,inner_smul_right,inner_zero_right] at h1
    rw [←Finset.add_sum_erase S _ hi,real_inner_self_eq_norm_sq,hu i hi] at h1
    have :∑k∈S.erase i,-W i k*inner ℝ (u i) (u k)=
      -∑ k∈S.erase i,W i k*inner ℝ (u i) (u k):=by
     rw [←Finset.sum_neg_distrib];exact Finset.sum_congr rfl fun k _=>by ring
    rw [this];linarith
   rw [hdiag]
   simp only [Hd]
   refine tendsto_finset_sum _ fun k hk=>?_
   exact (hfan.Bw hu hinj hused hsupp hs hi (Finset.mem_of_mem_erase hk)
    (Finset.ne_of_mem_erase hk).symm).mul_const _
  ·simp only [Hd,if_neg hij]
   have :=(hfan.Bw hu hinj hused hsupp hs hi hj hij).neg
   rwa [neg_neg] at this
 have hev:∀ᶠ t in 𝓝[>] (0:ℝ),0<t∧∀i∈S,∀j∈S,
   |Hd S u (fun k=>h k+t) i j-W i j| <ε:=by
  refine (eventually_mem_nhdsWithin).and ?_
  rw [Filter.eventually_all_finset]
  intro i hi
  rw [Filter.eventually_all_finset]
  intro j hj
  exact (Metric.tendsto_nhds.1 (hent i hi j hj) ε hε).mono fun t ht=>by
   rwa [Real.dist_eq] at ht
 obtain ⟨t,ht,hall⟩:=hev.exists
 exact ⟨_,hfan.HX _,Dk hu hinj hused hs.tight hs.le ht,hall⟩
end
end FanApprox
section FanConvexity
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
def BZ (a b:Aa):Aa:=
 !₂[a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def Gy (a b c:Aa):Aa:=
 if 0<JZ a b c then BZ a b else BZ b a
lemma Bf (a b:Aa):BZ a b 0=a 1*b 2-a 2*b 1:=by
 simp [BZ]
lemma Bb (a b:Aa):BZ a b 1=a 2*b 0-a 0*b 2:=by
 simp [BZ]
lemma Bd (a b:Aa):BZ a b 2=a 0*b 1-a 1*b 0:=by
 simp [BZ]
lemma Ek (a b:Aa):inner ℝ a b=a 0*b 0+a 1*b 1+a 2*b 2:=by
 simp only [PiLp.inner_apply,Fin.sum_univ_three,RCLike.inner_apply,conj_trivial];ring
lemma Ef (a b c:Aa):inner ℝ (BZ a b) c=JZ a b c:=by
 simp only [Ek,Bf,Bb,Bd,JZ];ring
lemma Eh (a b:Aa):inner ℝ (BZ a b) a=0:=by
 simp only [Ek,Bf,Bb,Bd];ring
lemma Ei (a b:Aa):inner ℝ (BZ a b) b=0:=by
 simp only [Ek,Bf,Bb,Bd];ring
lemma Gm (a b:Aa):‖BZ a b‖^2=‖a‖^2*‖b‖^2-inner ℝ a b^2:=by
 rw [←real_inner_self_eq_norm_sq (BZ a b),←real_inner_self_eq_norm_sq a,
  ←real_inner_self_eq_norm_sq b]
 simp only [Ek,Bf,Bb,Bd];ring
lemma Bn (a b:Aa):BZ b a=-BZ a b:=by
 ext i;fin_cases i<;>simp [BZ]<;>ring
lemma Eu (a b c:Aa):0≤ inner ℝ (Gy a b c) c:=by
 unfold Gy
 split_ifs with h
 ·rw [Ef];exact h.le
 ·rw [Bn,inner_neg_left,Ef];linarith
lemma Gl {a b:Aa} (ha:‖a‖=1) (hb:‖b‖=1):
  ‖BZ a b‖= √(1-inner ℝ a b^2):=by
 rw [←Real.sqrt_sq (norm_nonneg (BZ a b)),Gm,ha,hb];ring_nf
lemma Gn {a b:Aa} (ha:‖a‖=1) (hb:‖b‖=1) (c:Aa):
  ‖Gy a b c‖= √(1-inner ℝ a b^2):=by
 unfold Gy
 split_ifs
 ·exact Gl ha hb
 ·rw [Bn,norm_neg];exact Gl ha hb
structure A6 (T:Finset (Finset ι)) (u:ι→Aa) (W:ι→ι→ℝ)
  (g:Finset ι→Aa):Prop where
 cont:∀τ∈T,∀τ'∈T,∀k∈τ,k∈τ'→inner ℝ (u k) (g τ)=inner ℝ (u k) (g τ')
 jump:∀τ∈T,∀τ'∈T,τ≠τ'→∀i∈τ,∀j∈τ,i≠j→i∈τ'→j∈τ'→
  ∀b∈τ',b≠i→b≠j→ g τ'-g τ=(-W i j)•Gy (u i) (u j) (u b)
variable {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)} {W:ι→ι→ℝ}
 {g:Finset ι→Aa}
def Dl (T:Finset (Finset ι)) (u:ι→Aa) (g:Finset ι→Aa) (x:Aa):ℝ:=
 if h:∃ρ∈T,x∈Dz u ρ then inner ℝ (g h.choose) x else 0
lemma A6.Dm (hfan:AM S u T) (hg:A6 T u W g)
  {ρ:Finset ι} (hρ:ρ∈T) {x:Aa} (hx:x∈Dz u ρ):
  Dl T u g x=inner ℝ (g ρ) x:=by
 have hex:∃ρ∈T,x∈Dz u ρ:=⟨ρ,hρ,hx⟩
 unfold Dl
 rw [dif_pos hex]
 obtain ⟨hσ,hxσ⟩:=hex.choose_spec
 set σ:=hex.choose
 have hI:x∈Dz u (σ∩ρ):=by rw [←hfan.inter σ hσ ρ hρ];exact ⟨hxσ,hx⟩
 obtain ⟨c,-,hc⟩:=hI
 rw [hc,inner_sum,inner_sum]
 refine Finset.sum_congr rfl fun k hk=>?_
 rw [Finset.mem_inter] at hk
 rw [inner_smul_right,inner_smul_right,real_inner_comm,hg.cont σ hσ ρ hρ k hk.1 hk.2,
  real_inner_comm]
def A5 (S:Finset ι) (u:ι→Aa) (x:Aa):Prop:=
 x≠0∧∀m∈S,∀s:ℝ,x≠s•u m
lemma AM.CZ (hfan:AM S u T) {ρ ρ':Finset ι}
  (hρ:ρ∈T) (hρ':ρ'∈T) {x:Aa} (hx:A5 S u x) (hxρ:x∈Dz u ρ)
  (hxρ':x∈Dz u ρ'):∃i∈ρ∩ρ',∃j∈ρ∩ρ',i≠j:=by
 have hI:x∈Dz u (ρ∩ρ'):=by rw [←hfan.inter ρ hρ ρ' hρ'];exact ⟨hxρ,hxρ'⟩
 obtain ⟨c,-,hc⟩:=hI
 by_contra hcon
 push_neg at hcon
 rcases (ρ∩ρ').eq_empty_or_nonempty with h0 | ⟨m,hm⟩
 ·rw [h0,Finset.sum_empty] at hc;exact hx.1 hc
 ·have h1:ρ∩ρ'={m}:=Finset.eq_singleton_iff_unique_mem.2 ⟨hm,fun a ha=>hcon a ha m hm⟩
  rw [h1,Finset.sum_singleton] at hc
  exact hx.2 m (hfan.subset ρ hρ (Finset.mem_inter.1 hm).1) (c m) hc
lemma A6.En (hfan:AM S u T) (hg:A6 T u W g)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0) {ρ ρ':Finset ι} (hρ:ρ∈T) (hρ':ρ'∈T)
  {i j:ι} (hi:i∈ρ∩ρ') (hj:j∈ρ∩ρ') (hij:i≠j) {y:Aa}
  (hy:y∈Dz u ρ):inner ℝ (g ρ') y≤ inner ℝ (g ρ) y:=by
 by_cases hrr:ρ'=ρ
 ·rw [hrr]
 rw [Finset.mem_inter] at hi hj
 obtain ⟨c,hc0,hc⟩:=hy
 rw [←sub_nonneg,←inner_sub_left,hc,inner_sum]
 refine Finset.sum_nonneg fun m hm=>?_
 rw [inner_smul_right]
 refine mul_nonneg (hc0 m hm) ?_
 by_cases hmi:m=i
 ·subst hmi
  rw [inner_sub_left,real_inner_comm,hg.cont ρ hρ ρ' hρ' m hi.1 hi.2,real_inner_comm,
   sub_self]
 by_cases hmj:m=j
 ·subst hmj
  rw [inner_sub_left,real_inner_comm,hg.cont ρ hρ ρ' hρ' m hj.1 hj.2,real_inner_comm,
   sub_self]
 rw [hg.jump ρ' hρ' ρ hρ hrr i hi.2 j hj.2 hij hi.1 hj.1 m hm hmi hmj,inner_smul_left]
 have hW:=hneg i (hfan.subset ρ hρ hi.1) j (hfan.subset ρ hρ hj.1) hij
 have :=Eu (u i) (u j) (u m)
 simp only [RCLike.conj_to_real]
 nlinarith
lemma A6.Ft (hfan:AM S u T) (hg:A6 T u W g)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0) {x:Aa} (hx:A5 S u x):
  ∃r>0,∃F⊆T,∀y:Aa,dist y x< r→
   (∀ ρ∈F,inner ℝ (g ρ) y≤Dl T u g y)∧∃ρ∈F,Dl T u g y=inner ℝ (g ρ) y:=by
 set F:=T.filter (fun ρ=>x∈Dz u ρ)
 have hU:IsOpen (⋂ ρ∈T.filter (fun ρ=>x∉Dz u ρ),(Dz u ρ)ᶜ):=
  isOpen_biInter_finset fun ρ _=>(F9 u ρ).isOpen_compl
 have hxU:x∈ ⋂ ρ∈T.filter (fun ρ=>x∉Dz u ρ),(Dz u ρ)ᶜ:=by
  simp only [Set.mem_iInter,Set.mem_compl_iff]
  intro ρ hρ
  exact (Finset.mem_filter.1 hρ).2
 obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.1 hU x hxU
 refine ⟨r,hr,F,Finset.filter_subset _ _,fun y hy=>?_⟩
 obtain ⟨ρ,hρ,hyρ⟩:=hfan.complete y
 have hρF:ρ∈F:=by
  rw [Finset.mem_filter]
  refine ⟨hρ,by_contra fun hxρ=>?_⟩
  have :=hball (Metric.mem_ball.2 hy)
  simp only [Set.mem_iInter,Set.mem_compl_iff] at this
  exact this ρ (Finset.mem_filter.2 ⟨hρ,hxρ⟩) hyρ
 have hH:=hg.Dm hfan hρ hyρ
 refine ⟨fun ρ' hρ'=>?_,ρ,hρF,hH⟩
 rw [hH]
 obtain ⟨hρ'T,hxρ'⟩:=Finset.mem_filter.1 hρ'
 obtain ⟨i,hi,j,hj,hij⟩:=
  hfan.CZ hρ hρ'T hx (Finset.mem_filter.1 hρF).2 hxρ'
 exact hg.En hfan hneg hρ hρ'T hi hj hij hyρ
lemma A6.Fu (hfan:AM S u T) (hg:A6 T u W g)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0) {x:Aa} (hx:A5 S u x):
  ∃r>0,ConvexOn ℝ (Metric.ball x r) (Dl T u g):=by
 obtain ⟨r,hr,F,-,hF⟩:=hg.Ft hfan hneg hx
 refine ⟨r,hr,convex_ball x r,fun y hy z hz a b ha hb hab=>?_⟩
 have hyz:a•y+b•z∈Metric.ball x r:=convex_ball x r hy hz ha hb hab
 obtain ⟨ρ,hρ,hval⟩:=(hF _ (Metric.mem_ball.1 hyz)).2
 rw [hval,inner_add_right,inner_smul_right,inner_smul_right]
 have h1:=(hF y (Metric.mem_ball.1 hy)).1 ρ hρ
 have h2:=(hF z (Metric.mem_ball.1 hz)).1 ρ hρ
 simp only [smul_eq_mul]
 nlinarith
lemma Gi {φ:ℝ→ℝ}
  (hloc:∀t∈Set.Ioo (0:ℝ) 1,∃ε>0,ConvexOn ℝ (Set.Ioo (t-ε) (t+ε)) φ)
  {δ:ℝ} (hδ:0<δ) (hzero:∀t∈Set.Ioo (0:ℝ) δ,φ t=0):
  ∀t∈Set.Ioo (0:ℝ) 1,0≤φ t:=by
 have hcont:ContinuousOn φ (Set.Ioo 0 1):=by
  intro t ht
  obtain ⟨ε,hε,hc⟩:=hloc t ht
  have h1:=hc.continuousOn_interior
  rw [interior_Ioo] at h1
  exact ((h1 t ⟨by linarith,by linarith⟩).continuousAt
   (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
 intro t1 ht1
 by_contra hneg
 push_neg at hneg
 obtain ⟨ht10,ht11⟩:=ht1
 set m:=min δ t1 with hm
 have hm0:0< m:=lt_min hδ ht10
 have hmδ:m≤δ:=min_le_left _ _
 have hmt:m≤t1:=min_le_right _ _
 set a:=m/3 with ha
 set b:=2*m/3 with hb
 have hat:a<t1:=by linarith
 set ψ:ℝ→ℝ:=fun t=>φ t-φ t1*(t-a)/(t1-a) with hψ
 have hsub:Set.Icc a t1⊆Set.Ioo 0 1:=fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
 have hψc:ContinuousOn ψ (Set.Icc a t1):=by
  refine ((hcont.mono hsub).sub ?_)
  exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).div continuousOn_const
   fun _ _=>by linarith
 have hψa:ψ a=0:=by
  simp only [hψ,sub_self,mul_zero,zero_div,sub_zero]
  exact hzero a ⟨by positivity,by linarith⟩
 have hψt:ψ t1=0:=by
  simp only [hψ]
  rw [mul_div_assoc,div_self (by linarith),mul_one,sub_self]
 have hψb:0<ψ b:=by
  simp only [hψ]
  rw [hzero b ⟨by positivity,by linarith⟩,zero_sub,neg_pos]
  apply div_neg_of_neg_of_pos _ (by linarith)
  exact mul_neg_of_neg_of_pos hneg (by linarith)
 obtain ⟨c,hc,hcmax⟩:=isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hat.le) hψc
 set M:=ψ c
 have hbI:b∈Set.Icc a t1:=⟨by linarith,by linarith⟩
 have hMpos:0<M:=lt_of_lt_of_le hψb (hcmax hbI)
 set A:=Set.Icc a t1∩ψ ⁻¹' {M} with hA
 have hAc:IsClosed A:=hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
 have hAne:A.Nonempty:=⟨c,hc,rfl⟩
 have hAbdd:BddBelow A:=⟨a,fun t ht=>ht.1.1⟩
 set m0:=sInf A
 have hm0A:m0∈A:=hAc.csInf_mem hAne hAbdd
 have hm0M:ψ m0=M:=hm0A.2
 have hm0a:a< m0:=by
  rcases eq_or_lt_of_le hm0A.1.1 with h | h
  ·rw [←h,hψa] at hm0M;linarith
  ·exact h
 have hm0t:m0<t1:=by
  rcases eq_or_lt_of_le hm0A.1.2 with h | h
  ·rw [h,hψt] at hm0M;linarith
  ·exact h
 obtain ⟨ε,hε,hconv⟩:=hloc m0 (hsub hm0A.1)
 set η:=min ε (min (m0-a) (t1-m0))/2 with hη
 have hη0:0<η:=by
  have :0< min ε (min (m0-a) (t1-m0)):=lt_min hε (lt_min (by linarith) (by linarith))
  linarith
 have hηε:η<ε:=by
  have :=min_le_left ε (min (m0-a) (t1-m0));linarith
 have hηa:η< m0-a:=by
  have :=min_le_right ε (min (m0-a) (t1-m0))
  have :=min_le_left (m0-a) (t1-m0);linarith
 have hηt:η<t1-m0:=by
  have :=min_le_right ε (min (m0-a) (t1-m0))
  have :=min_le_right (m0-a) (t1-m0);linarith
 have hconvin:=hconv.2 (show m0-η∈Set.Ioo (m0-ε) (m0+ε) from
  ⟨by linarith,by linarith⟩) (show m0+η∈Set.Ioo (m0-ε) (m0+ε) from
  ⟨by linarith,by linarith⟩) (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
  (show (1/2:ℝ)+1/2=1 by norm_num)
 simp only [smul_eq_mul] at hconvin
 have hmid:1/2*(m0-η)+1/2*(m0+η)=m0:=by ring
 rw [hmid] at hconvin
 have hl:ψ (m0-η)≤M:=hcmax ⟨by linarith,by linarith⟩
 have hr:ψ (m0+η)≤M:=hcmax ⟨by linarith,by linarith⟩
 have hlin:ψ m0≤1/2*ψ (m0-η)+1/2*ψ (m0+η):=by
  simp only [hψ]
  have :φ t1*(m0-a)/(t1-a)=1/2*(φ t1*(m0-η-a)/(t1-a))+
    1/2*(φ t1*(m0+η-a)/(t1-a)):=by
   field_simp;ring
  linarith
 have heq:ψ (m0-η)=M:=by linarith
 have hmem:m0-η∈A:=⟨⟨by linarith,by linarith⟩,heq⟩
 have :=csInf_le hAbdd hmem
 linarith
lemma DJ (a b:Aa):
  ∃n:Aa,n≠0∧inner ℝ a n=0∧inner ℝ b n=0:=by
 set K:Submodule ℝ Aa:=Submodule.span ℝ {a,b}
 have h1:Module.finrank ℝ K≤2:=by
  have :=finrank_span_le_card (R:=ℝ) ({a,b}:Set Aa)
  have h2:({a,b}:Set Aa).toFinset.card≤2:=by
   rw [Set.toFinset_insert,Set.toFinset_singleton];exact Finset.card_le_two
  exact this.trans h2
 have h3:=Submodule.finrank_add_finrank_orthogonal K
 rw [finrank_euclideanSpace,Fintype.card_fin] at h3
 have hne:Kᗮ≠⊥:=by
  intro h;rw [h,finrank_bot] at h3;omega
 obtain ⟨n,hn,hn0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hne
 refine ⟨n,hn0,?_,?_⟩
 ·exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
 ·exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hn
open Polynomial in
lemma DD (hfan:AM S u T) {τ:Finset ι} (hτ:τ∈T)
  {k:ι} (hk:k∈S):
  ∃x₀∈Dz u τ,(∀ ρ∈T,x₀∈Dz u ρ→ρ=τ)∧
   ∀t:ℝ,t<1→A5 S u (x₀+t•(u k-x₀)):=by
 classical
 obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.1 (hfan.card _ hτ)
 have hind:=hfan.Ee hab hac hbc hτ
 choose n hn0 hnk hnm using fun m:ι=>DJ (u k) (u m)
 set P:ι→ℝ[X] :=fun m=>C (inner ℝ (n m) (u a))+C (inner ℝ (n m) (u b))*X+
  C (inner ℝ (n m) (u c))*X^2 with hP
 have hPeval:∀m s,(P m).eval s=inner ℝ (n m) (u a)+inner ℝ (n m) (u b)*s+
   inner ℝ (n m) (u c)*s^2:=by
  intro m s;simp [hP]
 have hPne:∀m,P m≠0:=by
  intro m h
  have h0:=congrArg (fun p=>Polynomial.coeff p 0) h
  have h1:=congrArg (fun p=>Polynomial.coeff p 1) h
  have h2:=congrArg (fun p=>Polynomial.coeff p 2) h
  simp [hP,Polynomial.coeff_X,Polynomial.coeff_C] at h0 h1 h2
  apply hn0 m
  exact Cl hind (by rw [real_inner_comm];exact h0)
   (by rw [real_inner_comm];exact h1) (by rw [real_inner_comm];exact h2)
 have hfin:(⋃ m∈S,{s:ℝ | (P m).IsRoot s}).Finite:=
  Set.Finite.biUnion S.finite_toSet fun m _=>Polynomial.finite_setOf_isRoot (hPne m)
 obtain ⟨s,hs0,hsP⟩:=((Set.Ioi_infinite (0:ℝ)).diff hfin).nonempty
 simp only [Set.mem_Ioi] at hs0
 simp only [Set.mem_iUnion,Set.mem_setOf_eq,Polynomial.IsRoot.def,not_exists] at hsP
 have hPs:∀m∈S,inner ℝ (n m) (u a)+inner ℝ (n m) (u b)*s+
  inner ℝ (n m) (u c)*s^2≠0:=fun m hm=>by rw [←hPeval];exact hsP m hm
 have ha:a∈({a,b,c}:Finset ι):=by simp
 have hb:b∈({a,b,c}:Finset ι):=by simp
 have hc:c∈({a,b,c}:Finset ι):=by simp
 set w:ι→ℝ:=fun m=>((if m=a then 1 else 0)+(if m=b then s else 0))+
  if m=c then s^2 else 0 with hw
 set x₀:Aa:=u a+s•u b+s^2•u c with hx₀
 have hsum:∑m∈({a,b,c}:Finset ι),w m•u m=x₀:=by
  simp only [hw,add_smul,Finset.sum_add_distrib]
  rw [sum_single_smul u ha,sum_single_smul u hb,sum_single_smul u hc,one_smul]
 refine ⟨x₀,⟨w,fun m _=>by simp only [hw];split_ifs<;>positivity,hsum.symm⟩,?_,?_⟩
 ·intro ρ hρ hxρ
  have hI:x₀∈Dz u ({a,b,c}∩ρ):=by
   rw [←hfan.inter _ hτ ρ hρ]
   exact ⟨⟨w,fun m _=>by simp only [hw];split_ifs<;>positivity,hsum.symm⟩,hxρ⟩
  obtain ⟨d,-,hd⟩:=hI
  have hsub:({a,b,c}:Finset ι)∩ρ⊆{a,b,c}:=Finset.inter_subset_left
  have key:=hfan.coeff_eq_zero hτ (fun m=>(if m∈({a,b,c}:Finset ι)∩ρ then d m else 0)-w m)
   (by simp only [sub_smul,Finset.sum_sub_distrib];rw [J1 u hsub,←hd,hsum,sub_self])
  have hsubρ:({a,b,c}:Finset ι)⊆ρ:=by
   intro m hm
   by_contra hmρ
   have :=key m hm
   have hm':m∉({a,b,c}:Finset ι)∩ρ:=fun h=>hmρ (Finset.mem_inter.1 h).2
   simp only [hm',if_false,zero_sub,neg_eq_zero,hw] at this
   simp only [Finset.mem_insert,Finset.mem_singleton] at hm
   rcases hm with rfl | rfl | rfl
   ·simp [hab,hac] at this
   ·simp [hab.symm,hbc] at this;exact hs0.ne' this
   ·simp [hac.symm,hbc.symm] at this;exact hs0.ne' this
  exact (Finset.eq_of_subset_of_card_le hsubρ (by rw [hfan.card _ hτ,hfan.card _ hρ])).symm
 ·intro t ht
  have hval:∀m∈S,inner ℝ (n m) (x₀+t•(u k-x₀))≠0:=by
   intro m hm
   have e:inner ℝ (n m) (x₀+t•(u k-x₀))=(1-t)*(inner ℝ (n m) (u a)+
     inner ℝ (n m) (u b)*s+inner ℝ (n m) (u c)*s^2):=by
    have hk':inner ℝ (n m) (u k)=0:=by rw [real_inner_comm];exact hnk m
    simp only [hx₀,inner_add_right,inner_smul_right,inner_sub_right,hk']
    ring
   rw [e]
   exact mul_ne_zero (by linarith) (hPs m hm)
  refine ⟨fun h0=>hval k hk (by rw [h0,inner_zero_right]),fun m hm r hr=>hval m hm ?_⟩
  rw [hr,inner_smul_right,real_inner_comm,hnm m,mul_zero]
lemma AM.Cz (hfan:AM S u T) (x:Aa):
  ∃r>0,∀y:Aa,dist y x< r→
   ∃ρ∈T,x∈Dz u ρ∧y∈Dz u ρ:=by
 have hU:IsOpen (⋂ ρ∈T.filter (fun ρ=>x∉Dz u ρ),(Dz u ρ)ᶜ):=
  isOpen_biInter_finset fun ρ _=>(F9 u ρ).isOpen_compl
 have hxU:x∈ ⋂ ρ∈T.filter (fun ρ=>x∉Dz u ρ),(Dz u ρ)ᶜ:=by
  simp only [Set.mem_iInter,Set.mem_compl_iff]
  intro ρ hρ
  exact (Finset.mem_filter.1 hρ).2
 obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.1 hU x hxU
 refine ⟨r,hr,fun y hy=>?_⟩
 obtain ⟨ρ,hρ,hyρ⟩:=hfan.complete y
 refine ⟨ρ,hρ,by_contra fun hxρ=>?_,hyρ⟩
 have :=hball (Metric.mem_ball.2 hy)
 simp only [Set.mem_iInter,Set.mem_compl_iff] at this
 exact this ρ (Finset.mem_filter.2 ⟨hρ,hxρ⟩) hyρ
lemma I2 {τ:Finset ι} {k:ι} (hk:k∈τ):u k∈Dz u τ:=
 ⟨fun m=>if m=k then 1 else 0,fun m _=>by dsimp only;split_ifs<;>norm_num,
   (J3 u hk).symm⟩
lemma A6.GV (hfan:AM S u T) (hg:A6 T u W g)
  {k:ι} (hk:∃σ∈T,k∈σ):
  ∃r>0,∀y:Aa,dist y (u k)< r→∃ρ∈T,k∈ρ∧Dl T u g y=inner ℝ (g ρ) y:=by
 obtain ⟨r,hr,hball⟩:=hfan.Cz (u k)
 refine ⟨r,hr,fun y hy=>?_⟩
 obtain ⟨ρ,hρ,hkρ,hyρ⟩:=hball y hy
 refine ⟨ρ,hρ,by_contra fun h=>hfan.I3 hk hρ subset_rfl h hkρ,
  hg.Dm hfan hρ hyρ⟩
theorem A6.El (hfan:AM S u T) (hg:A6 T u W g)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0) {τ:Finset ι} (hτ:τ∈T) {k:ι} (hk:k∈S)
  (hkσ:∃σ∈T,k∈σ):
  inner ℝ (g τ) (u k)≤Dl T u g (u k):=by
 obtain ⟨x₀,hx₀τ,hx₀uniq,hgen⟩:=DD hfan hτ hk
 set v:Aa:=u k-x₀ with hv
 set x:ℝ→Aa:=fun t=>x₀+t•v with hx
 set φ:ℝ→ℝ:=fun t=>Dl T u g (x t)-inner ℝ (g τ) (x t) with hφ
 have hdist:∀t t':ℝ,dist (x t') (x t)= |t'-t| *‖v‖:=by
  intro t t'
  rw [dist_eq_norm]
  have :x t'-x t=(t'-t)•v:=by simp only [hx,sub_smul];abel
  rw [this,norm_smul,Real.norm_eq_abs]
 have hxaff:∀t1 t2 a b:ℝ,a+b=1→x (a*t1+b*t2)=a•x t1+b•x t2:=by
  intro t1 t2 a b hab
  simp only [hx,smul_add,smul_smul,add_smul]
  rw [←add_assoc,add_add_add_comm,←add_smul,hab,one_smul]
  abel
 have hloc:∀t∈Set.Ioo (0:ℝ) 1,∃ε>0,ConvexOn ℝ (Set.Ioo (t-ε) (t+ε)) φ:=by
  intro t ht
  obtain ⟨r,hr,hconv⟩:=hg.Fu hfan hneg (hgen t ht.2)
  refine ⟨r/(‖v‖+1),by positivity,convex_Ioo _ _,fun t1 ht1 t2 ht2 a b ha hb hab=>?_⟩
  have hball:∀t'∈Set.Ioo (t-r/(‖v‖+1)) (t+r/(‖v‖+1)),x t'∈Metric.ball (x t) r:=by
   intro t' ht'
   rw [Metric.mem_ball,hdist]
   have h1: |t'-t| < r/(‖v‖+1):=abs_sub_lt_iff.2 ⟨by linarith [ht'.2],by linarith [ht'.1]⟩
   have h2: |t'-t| *‖v‖≤ |t'-t| *(‖v‖+1):=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
   have h3: |t'-t| *(‖v‖+1)< r:=by
    rwa [lt_div_iff₀ (by positivity)] at h1
   linarith
  have hc:=hconv.2 (hball t1 ht1) (hball t2 ht2) ha hb hab
  simp only [smul_eq_mul] at hc⊢
  simp only [hφ]
  rw [hxaff t1 t2 a b hab]
  rw [inner_add_right,inner_smul_right,inner_smul_right]
  nlinarith
 have hzero:∃δ>0,∀t∈Set.Ioo (0:ℝ) δ,φ t=0:=by
  obtain ⟨r,hr,hball⟩:=hfan.Cz x₀
  refine ⟨r/(‖v‖+1),by positivity,fun t ht=>?_⟩
  have hd:dist (x t) (x 0)< r:=by
   rw [hdist,sub_zero,abs_of_pos ht.1]
   have h3:t*(‖v‖+1)< r:=by rw [←lt_div_iff₀ (by positivity)];exact ht.2
   nlinarith [norm_nonneg v]
  have hx0:x 0=x₀:=by simp [hx]
  rw [hx0] at hd
  obtain ⟨ρ,hρ,hx₀ρ,hxρ⟩:=hball (x t) hd
  rw [hx₀uniq ρ hρ hx₀ρ] at hxρ
  simp only [hφ]
  rw [hg.Dm hfan hτ hxρ,sub_self]
 obtain ⟨δ,hδ,hz⟩:=hzero
 have hnn:=Gi hloc hδ hz
 obtain ⟨r,hr,hray⟩:=hg.GV hfan hkσ
 by_contra hcon
 push_neg at hcon
 set D:=Dl T u g (u k)-inner ℝ (g τ) (u k) with hD
 have hDneg:D <0:=by linarith
 set C:=∑ρ∈T, |inner ℝ (g ρ-g τ) v| with hC
 have hC0:0≤C:=Finset.sum_nonneg fun ρ _=>abs_nonneg _
 set η:=min (1/2) (min (r/(‖v‖+1)) (-D /(C+1)))/2 with hη
 have hm0:0< min (1/2:ℝ) (min (r/(‖v‖+1)) (-D /(C+1))):=
  lt_min (by norm_num) (lt_min (by positivity) (div_pos (by linarith) (by linarith)))
 have hη0:0<η:=by linarith
 have hη1:η<1/2:=by
  have :=min_le_left (1/2:ℝ) (min (r/(‖v‖+1)) (-D /(C+1)));linarith
 have hηr:η< r/(‖v‖+1):=by
  have :=min_le_right (1/2:ℝ) (min (r/(‖v‖+1)) (-D /(C+1)))
  have :=min_le_left (r/(‖v‖+1)) (-D /(C+1));linarith
 have hηD:η< -D /(C+1):=by
  have :=min_le_right (1/2:ℝ) (min (r/(‖v‖+1)) (-D /(C+1)))
  have :=min_le_right (r/(‖v‖+1)) (-D /(C+1));linarith
 have hxt:x (1-η)=u k-η•v:=by
  simp only [hx,hv,sub_smul,one_smul];abel
 have hd:dist (x (1-η)) (u k)< r:=by
  rw [hxt,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
   abs_of_pos hη0]
  have h3:η*(‖v‖+1)< r:=by rw [←lt_div_iff₀ (by positivity)];exact hηr
  nlinarith [norm_nonneg v]
 obtain ⟨ρ,hρ,hkρ,hval⟩:=hray _ hd
 have hφt:=hnn (1-η) ⟨by linarith,by linarith⟩
 have hHk:Dl T u g (u k)=inner ℝ (g ρ) (u k):=hg.Dm hfan hρ (I2 hkρ)
 have hexp:φ (1-η)=D -η*inner ℝ (g ρ-g τ) v:=by
  simp only [hφ,hD]
  rw [hval,hHk,hxt,inner_sub_right,inner_sub_right,inner_smul_right,inner_smul_right,
   inner_sub_left]
  ring
 have hle: |inner ℝ (g ρ-g τ) v| ≤C:=
  Finset.single_le_sum (f:=fun ρ=> |inner ℝ (g ρ-g τ) v|) (fun _ _=>abs_nonneg _) hρ
 have h1:η*(C+1)< -D:=by rw [←lt_div_iff₀ (by linarith)];exact hηD
 have h2:-(η*inner ℝ (g ρ-g τ) v)≤η*C:=by
  have :=neg_abs_le (inner ℝ (g ρ-g τ) v)
  nlinarith
 rw [hexp] at hφt
 nlinarith
theorem A6.Dr (hfan:AM S u T) (hg:A6 T u W g)
  (hu:∀i∈S,‖u i‖=1) (hused:∀i∈S,∃τ∈T,i∈τ)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0):
  ∃h:ι→ℝ,A7 S u T W g h:=by
 refine ⟨fun k=>if hk:∃σ∈T,k∈σ then inner ℝ (u k) (g hk.choose) else 0,?_,?_,?_⟩
 ·intro τ hτ k hk
  have hex:∃σ∈T,k∈σ:=⟨τ,hτ,hk⟩
  simp only [dif_pos hex]
  exact hg.cont τ hτ _ hex.choose_spec.1 k hk hex.choose_spec.2
 ·intro τ hτ k hk
  have hex:∃σ∈T,k∈σ:=hused k hk
  simp only [dif_pos hex]
  have h1:=hg.El hfan hneg hτ hk hex
  rw [hg.Dm hfan hex.choose_spec.1 (I2 hex.choose_spec.2)] at h1
  rw [real_inner_comm (u k),real_inner_comm (u k)] at h1
  exact h1
 ·intro τ hτ τ' hτ' hne i hi j hj hij hi' hj'
  have hcard:((τ'.erase i).erase j).card=1:=by
   rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hij,hj'⟩),
    Finset.card_erase_of_mem hi',hfan.card τ' hτ']
  obtain ⟨b,hb⟩:=Finset.card_eq_one.1 hcard
  have hbmem:b∈(τ'.erase i).erase j:=by rw [hb];exact Finset.mem_singleton_self b
  simp only [Finset.mem_erase] at hbmem
  obtain ⟨hbj,hbi,hbτ'⟩:=hbmem
  have hiS:=hfan.subset τ hτ hi
  have hjS:=hfan.subset τ hτ hj
  rw [norm_sub_rev,hg.jump τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hbτ' hbi hbj,norm_smul,
   Gn (hu i hiS) (hu j hjS),Real.norm_eq_abs,
   abs_of_nonneg (by linarith [hneg i hiS j hjS hij])]
end
end FanConvexity
section FanCrossing
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
lemma Ja (p q:ℝ) (x y b c:Aa):
  JZ (p•x+q•y) b c=p*JZ x b c+q*JZ y b c:=by
 simp only [JZ,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma Jb (p q:ℝ) (a x y c:Aa):
  JZ a (p•x+q•y) c=p*JZ a x c+q*JZ a y c:=by
 simp only [JZ,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma Jc (p q:ℝ) (a b x y:Aa):
  JZ a b (p•x+q•y)=p*JZ a b x+q*JZ a b y:=by
 simp only [JZ,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];ring
lemma BY (a b c z:Aa):
  JZ a b c•z=JZ z b c•a+JZ a z c•b+JZ a b z•c:=by
 ext k;fin_cases k<;>simp [JZ]<;>ring
lemma Jg (a b z:Aa):JZ a b z=inner ℝ (BZ a b) z:=
 (Ef a b z).symm
lemma Je (a b:Aa):JZ a b (BZ a b)=‖BZ a b‖^2:=by
 rw [Jg,real_inner_self_eq_norm_sq]
lemma Jq (a b c x y:Aa):
  JZ x b c*JZ a y c-JZ y b c*JZ a x c=JZ a b c*JZ x y c:=by
 unfold JZ;ring
lemma Jr (a b c x y:Aa):
  JZ a x c*JZ a b y-JZ a y c*JZ a b x=JZ a b c*JZ x y a:=by
 unfold JZ;ring
lemma Js (a b c x y:Aa):
  JZ a b x*JZ y b c-JZ a b y*JZ x b c=JZ a b c*JZ x y b:=by
 unfold JZ;ring
lemma Jt (a b c z:Aa):
  JZ a b c*JZ z b (BZ a b)=
   JZ z b c*JZ a b (BZ a b)+JZ a b z*JZ c b (BZ a b):=by
 simp only [JZ,Bf,Bb,Bd];ring
lemma Ju (a b c z:Aa):
  JZ a b c*JZ a z (BZ a b)=
   JZ a z c*JZ a b (BZ a b)+JZ a b z*JZ a c (BZ a b):=by
 simp only [JZ,Bf,Bb,Bd];ring
def Ij (C0 C1 A0 A1 B0 B1:ℝ):ℝ:=
 if C0<0∧0<C1∧0<C1*A0-C0*A1∧0<C1*B0-C0*B1 then 1
 else if C1<0∧0<C0∧0<C0*A1-C1*A0∧0<C0*B1-C1*B0 then -1 else 0
set_option maxHeartbeats 4000000 in
theorem Ik {A0 A1 B0 B1 C0 C1:ℝ} (hA0:A0≠0) (hA1:A1≠0) (hB0:B0≠0)
  (hB1:B1≠0) (hC0:C0≠0) (hC1:C1≠0) (h1:A0*B1-A1*B0≠0)
  (h2:B0*C1-B1*C0≠0) (h3:C0*A1-C1*A0≠0):
  ((if 0<A1∧0<B1∧0<C1 then 1 else 0)-
     (if 0<A0∧0<B0∧0<C0 then 1 else 0):ℝ)=
    Ij A0 A1 B0 B1 C0 C1+Ij B0 B1 C0 C1 A0 A1+
     Ij C0 C1 A0 A1 B0 B1:=by
 have e1:A1*(B0*C1-B1*C0)+B1*(C0*A1-C1*A0)+
  C1*(A0*B1-A1*B0)=0:=by ring
 have e0:A0*(B0*C1-B1*C0)+B0*(C0*A1-C1*A0)+
  C0*(A0*B1-A1*B0)=0:=by ring
 unfold Ij
 have r1:A1*B0-A0*B1=-(A0*B1-A1*B0):=by ring
 have r2:A1*C0-A0*C1=(C0*A1-C1*A0):=by ring
 have r3:B1*C0-B0*C1=-(B0*C1-B1*C0):=by ring
 have r4:B1*A0-B0*A1=(A0*B1-A1*B0):=by ring
 have r5:C1*A0-C0*A1=-(C0*A1-C1*A0):=by ring
 have r6:C1*B0-C0*B1=(B0*C1-B1*C0):=by ring
 have s1:A0*C1-A1*C0=-(C0*A1-C1*A0):=by ring
 have s3:B0*A1-B1*A0=-(A0*B1-A1*B0):=by ring
 have s5:C0*B1-C1*B0=-(B0*C1-B1*C0):=by ring
 rw [r1,r2,r3,r4,r5,r6,s1,s3,s5]
 generalize A0*B1-A1*B0=p at *
 generalize B0*C1-B1*C0=q at *
 generalize C0*A1-C1*A0=r at *
 rcases hA0.lt_or_gt with a0 | a0<;>rcases hA1.lt_or_gt with a1 | a1<;>
 rcases hB0.lt_or_gt with b0 | b0<;>rcases hB1.lt_or_gt with b1 | b1<;>
 rcases hC0.lt_or_gt with c0 | c0<;>rcases hC1.lt_or_gt with c1 | c1<;>
 rcases h1.lt_or_gt with d1 | d1<;>rcases h2.lt_or_gt with d2 | d2<;>
 rcases h3.lt_or_gt with d3 | d3<;>
 simp [a0,a1,b0,b1,c0,c1,d1,d2,d3,a0.not_gt,a1.not_gt,b0.not_gt,b1.not_gt,
  c0.not_gt,c1.not_gt,d1.not_gt,d2.not_gt,d3.not_gt]<;>nlinarith
def K1 (a b x y:Aa):ℝ:=
 if JZ a b x<0∧0<JZ a b y∧
     0<JZ (JZ a b y•x-JZ a b x•y) b (BZ a b)∧
     0<JZ a (JZ a b y•x-JZ a b x•y) (BZ a b) then 1
 else if JZ a b y<0∧0<JZ a b x∧
  JZ (JZ a b y•x-JZ a b x•y) b (BZ a b)<0∧
  JZ a (JZ a b y•x-JZ a b x•y) (BZ a b)<0 then -1 else 0
def IM (D:ℝ):ℝ:=if 0<D then 1 else -1
lemma IN (D:ℝ):IM D *IM D =1:=by
 unfold IM;split_ifs<;>norm_num
def Eb (a b c z:Aa):Prop:=
 0<JZ a b c*JZ z b c∧0<JZ a b c*JZ a z c∧0<JZ a b c*JZ a b z
lemma Ea {D X:ℝ} (hD:0<D):(0<D *X↔0<X)∧(D *X<0↔X<0):=
 ⟨⟨fun h=>pos_of_mul_pos_right h hD.le,fun h=>mul_pos hD h⟩,
   ⟨fun h=>by nlinarith,fun h=>mul_neg_of_pos_of_neg hD h⟩⟩
lemma EZ {D X:ℝ} (hD:D <0):(0<D *X↔X<0)∧(D *X<0↔0<X):=
 ⟨⟨fun h=>by nlinarith,fun h=>mul_pos_of_neg_of_neg hD h⟩,
   ⟨fun h=>by nlinarith,fun h=>mul_neg_of_neg_of_pos hD h⟩⟩
lemma FJ {P1 P2 Q1 Q2:Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
  [Decidable Q2] (h1:P1↔Q1) (h2:P2↔Q2):
  (if P1 then (1:ℝ) else if P2 then -1 else 0)=if Q1 then 1 else if Q2 then -1 else 0:=by
 by_cases a:P1
 ·rw [if_pos a,if_pos (h1.1 a)]
 ·rw [if_neg a,if_neg (fun b=>a (h1.2 b))]
  by_cases c:P2
  ·rw [if_pos c,if_pos (h2.1 c)]
  ·rw [if_neg c,if_neg (fun b=>c (h2.2 b))]
lemma FK {P1 P2 Q1 Q2:Prop} [Decidable P1] [Decidable P2] [Decidable Q1]
  [Decidable Q2] (h1:P1↔Q2) (h2:P2↔Q1) (hex:¬(Q1∧Q2)):
  (if P1 then (1:ℝ) else if P2 then -1 else 0)=
    -1*if Q1 then 1 else if Q2 then -1 else 0:=by
 by_cases a:Q1
 ·have :¬Q2:=fun b=>hex ⟨a,b⟩
  rw [if_neg (fun b=>this (h1.1 b)),if_pos (h2.2 a),if_pos a];ring
 ·rw [if_neg a]
  by_cases c:Q2
  ·rw [if_pos (h1.2 c),if_pos c];ring
  ·rw [if_neg (fun b=>c (h1.1 b)),if_neg (fun b=>a (h2.1 b)),if_neg c];ring
lemma K6 {D M p q Z1 Z2 X Y:ℝ} (hD:D ≠0) (hM:0<M)
  (hZ1:D *Z1=M*X) (hZ2:D *Z2=M*Y):
  (if p<0∧0<q∧0<Z1∧0<Z2 then (1:ℝ)
    else if q<0∧0<p∧Z1<0∧Z2<0 then -1 else 0)=
  IM D *(if D *p<0∧0<D *q∧0<D^2*X∧0<D^2*Y then 1
   else if D *q<0∧0<D *p∧0<D^2*(-X)∧0<D^2*(-Y) then -1 else 0):=by
 have hD2:0<D^2:=by positivity
 have jX:=Ea hD2 (X:=X)
 have jX':=Ea hD2 (X:=-X)
 have jY:=Ea hD2 (X:=Y)
 have jY':=Ea hD2 (X:=-Y)
 rw [neg_pos] at jX' jY'
 have kX:=Ea hM (X:=X)
 have kY:=Ea hM (X:=Y)
 rcases hD.lt_or_gt with hneg | hpos
 ·have hs:IM D =-1:=by unfold IM;rw [if_neg (by linarith)]
  rw [hs]
  have i1:=EZ hneg (X:=p)
  have i2:=EZ hneg (X:=q)
  have iZ1:(0<Z1↔X<0)∧(Z1<0↔0<X):=by
   have :=EZ hneg (X:=Z1)
   rw [hZ1,kX.1,kX.2] at this
   exact ⟨this.2.symm,this.1.symm⟩
  have iZ2:(0<Z2↔Y<0)∧(Z2<0↔0<Y):=by
   have :=EZ hneg (X:=Z2)
   rw [hZ2,kY.1,kY.2] at this
   exact ⟨this.2.symm,this.1.symm⟩
  refine FK ?_ ?_ ?_
  ·simp only [i1.1,i2.2,iZ1.1,iZ2.1,jX'.1,jY'.1]
   exact ⟨fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩,fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩⟩
  ·simp only [i1.2,i2.1,iZ1.2,iZ2.2,jX.1,jY.1]
   exact ⟨fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩,fun ⟨a,b,c,d⟩=>⟨b,a,c,d⟩⟩
  ·rintro ⟨⟨h1,-⟩,⟨-,h2,-⟩⟩;linarith
 ·have hs:IM D =1:=by unfold IM;rw [if_pos hpos]
  rw [hs,one_mul]
  have i1:=Ea hpos (X:=p)
  have i2:=Ea hpos (X:=q)
  have iZ1:(0<Z1↔0<X)∧(Z1<0↔X<0):=by
   have :=Ea hpos (X:=Z1)
   rw [hZ1,kX.1,kX.2] at this
   exact ⟨this.1.symm,this.2.symm⟩
  have iZ2:(0<Z2↔0<Y)∧(Z2<0↔Y<0):=by
   have :=Ea hpos (X:=Z2)
   rw [hZ2,kY.1,kY.2] at this
   exact ⟨this.1.symm,this.2.symm⟩
  refine FJ ?_ ?_
  ·simp only [i1.2,i2.1,iZ1.1,iZ2.1,jX.1,jY.1]
  ·simp only [i1.1,i2.2,iZ1.2,iZ2.2,jX'.1,jY'.1]
lemma Bh {a b c:Aa} (hD:JZ a b c≠0):BZ a b≠0:=by
 intro h;apply hD;rw [Jg,h,inner_zero_left]
lemma Jd {a b:Aa} (h:BZ a b≠0):0<JZ a b (BZ a b):=by
 rw [Je];positivity
theorem K4 {a b c:Aa} (hD:JZ a b c≠0) (x y:Aa):
  K1 a b x y=IM (JZ a b c)*
   Ij (JZ a b c*JZ a b x) (JZ a b c*JZ a b y)
    (JZ a b c*JZ x b c) (JZ a b c*JZ y b c)
    (JZ a b c*JZ a x c) (JZ a b c*JZ a y c):=by
 have hz':JZ a b y•x-JZ a b x•y=JZ a b y•x+(-JZ a b x)•y:=by
  rw [neg_smul,sub_eq_add_neg]
 have hFc:JZ a b (JZ a b y•x-JZ a b x•y)=0:=by
  rw [hz',Jc];ring
 have hZ1:JZ a b c*JZ (JZ a b y•x-JZ a b x•y) b (BZ a b)=
   JZ a b (BZ a b)*(JZ a b y*JZ x b c-JZ a b x*JZ y b c):=by
  rw [Jt,hFc,hz',Ja];ring
 have hZ2:JZ a b c*JZ a (JZ a b y•x-JZ a b x•y) (BZ a b)=
   JZ a b (BZ a b)*(JZ a b y*JZ a x c-JZ a b x*JZ a y c):=by
  rw [Ju,hFc,hz',Jb];ring
 have key:=K6 (p:=JZ a b x) (q:=JZ a b y) hD
  (Jd (Bh hD)) hZ1 hZ2
 unfold K1 Ij
 rw [key]
 congr 2<;>ring_nf
lemma FH (a b c z:Aa):(if Eb a b c z then (1:ℝ) else 0)=
  if 0<JZ a b c*JZ z b c∧0<JZ a b c*JZ a z c∧0<JZ a b c*JZ a b z
  then 1 else 0:=
 if_congr Iff.rfl rfl rfl
theorem Ec {a b c x y:Aa} (hD:JZ a b c≠0)
  (hxa:JZ x b c≠0) (hxb:JZ a x c≠0) (hxc:JZ a b x≠0)
  (hya:JZ y b c≠0) (hyb:JZ a y c≠0) (hyc:JZ a b y≠0)
  (hxy_a:JZ x y a≠0) (hxy_b:JZ x y b≠0) (hxy_c:JZ x y c≠0):
  ((if Eb a b c y then 1 else 0)-(if Eb a b c x then 1 else 0):ℝ)=
    IM (JZ a b c)*(K1 a b x y+K1 b c x y+K1 c a x y):=by
 have c1:JZ b c a=JZ a b c:=by unfold JZ;ring
 have c2:JZ c a b=JZ a b c:=by unfold JZ;ring
 have e1:=K4 hD x y
 have e2:=K4 (a:=b) (b:=c) (c:=a) (by rw [c1];exact hD) x y
 have e3:=K4 (a:=c) (b:=a) (c:=b) (by rw [c2];exact hD) x y
 have r1:JZ b c x=JZ x b c:=by unfold JZ;ring
 have r2:JZ b c y=JZ y b c:=by unfold JZ;ring
 have r3:JZ x c a=JZ a x c:=by unfold JZ;ring
 have r4:JZ y c a=JZ a y c:=by unfold JZ;ring
 have r5:JZ b x a=JZ a b x:=by unfold JZ;ring
 have r6:JZ b y a=JZ a b y:=by unfold JZ;ring
 have r7:JZ c a x=JZ a x c:=by unfold JZ;ring
 have r8:JZ c a y=JZ a y c:=by unfold JZ;ring
 have r9:JZ x a b=JZ a b x:=by unfold JZ;ring
 have r10:JZ y a b=JZ a b y:=by unfold JZ;ring
 have r11:JZ c x b=JZ x b c:=by unfold JZ;ring
 have r12:JZ c y b=JZ y b c:=by unfold JZ;ring
 rw [c1,r1,r2,r3,r4,r5,r6] at e2
 rw [c2,r7,r8,r9,r10,r11,r12] at e3
 rw [e1,e2,e3]
 have hstep:=Ik (A0:=JZ a b c*JZ x b c) (A1:=JZ a b c*JZ y b c)
  (B0:=JZ a b c*JZ a x c) (B1:=JZ a b c*JZ a y c)
  (C0:=JZ a b c*JZ a b x) (C1:=JZ a b c*JZ a b y)
  (mul_ne_zero hD hxa) (mul_ne_zero hD hya) (mul_ne_zero hD hxb) (mul_ne_zero hD hyb)
  (mul_ne_zero hD hxc) (mul_ne_zero hD hyc)
  (by
    have :JZ a b c*JZ x b c*(JZ a b c*JZ a y c)-
      JZ a b c*JZ y b c*(JZ a b c*JZ a x c)=
      JZ a b c^2*(JZ a b c*JZ x y c):=by
     linear_combination JZ a b c^2*Jq a b c x y
    rw [this];exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_c))
  (by
    have :JZ a b c*JZ a x c*(JZ a b c*JZ a b y)-
      JZ a b c*JZ a y c*(JZ a b c*JZ a b x)=
      JZ a b c^2*(JZ a b c*JZ x y a):=by
     linear_combination JZ a b c^2*Jr a b c x y
    rw [this];exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_a))
  (by
    have :JZ a b c*JZ a b x*(JZ a b c*JZ y b c)-
      JZ a b c*JZ a b y*(JZ a b c*JZ x b c)=
      JZ a b c^2*(JZ a b c*JZ x y b):=by
     linear_combination JZ a b c^2*Js a b c x y
    rw [this];exact mul_ne_zero (pow_ne_zero 2 hD) (mul_ne_zero hD hxy_b))
 rw [FH,FH]
 have :=IN (JZ a b c)
 linear_combination hstep-(Ij (JZ a b c*JZ a b x) (JZ a b c*JZ a b y)
  (JZ a b c*JZ x b c) (JZ a b c*JZ y b c) (JZ a b c*JZ a x c)
  (JZ a b c*JZ a y c)+
  Ij (JZ a b c*JZ x b c) (JZ a b c*JZ y b c) (JZ a b c*JZ a x c)
   (JZ a b c*JZ a y c) (JZ a b c*JZ a b x) (JZ a b c*JZ a b y)+
  Ij (JZ a b c*JZ a x c) (JZ a b c*JZ a y c) (JZ a b c*JZ a b x)
   (JZ a b c*JZ a b y) (JZ a b c*JZ x b c) (JZ a b c*JZ y b c))*this
lemma Jn (r:ℝ) (w b c:Aa):JZ (r•w) b c=r*JZ w b c:=by
 simp only [JZ,PiLp.smul_apply,smul_eq_mul];ring
lemma Jo (r:ℝ) (a w c:Aa):JZ a (r•w) c=r*JZ a w c:=by
 simp only [JZ,PiLp.smul_apply,smul_eq_mul];ring
lemma IL {p q:ℝ} (hpq:q-p≠0) (x y:Aa):
  q•x-p•y=(q-p)•(x+(-p/(q-p))•(y-x)):=by
 ext k
 simp only [PiLp.sub_apply,PiLp.smul_apply,PiLp.add_apply,smul_eq_mul]
 field_simp
 ring
theorem K5 {a b x y:Aa} (h:K1 a b x y≠0):
  ∃t:ℝ,0≤t∧t≤1∧∃α β:ℝ,0≤α∧0≤β∧x+t•(y-x)=α•a+β•b:=by
 set p:=JZ a b x
 set q:=JZ a b y
 set N:=BZ a b
 set z:=q•x-p•y with hz
 have hz':z=q•x+(-p)•y:=by rw [hz,neg_smul,sub_eq_add_neg]
 have hFc:JZ a b z=0:=by rw [hz',Jc];ring
 have key:JZ a b N•z=JZ z b N•a+JZ a z N•b:=by
  rw [BY a b N z,hFc,zero_smul,add_zero]
 have hNpos:∀r:ℝ,r≠0→JZ z b N=r→0<JZ a b N:=by
  intro r hr hzr
  refine Jd fun hN0=>hr ?_
  rw [←hzr,show N=BZ a b from rfl,hN0];unfold JZ;simp
 unfold K1 at h
 have main:∀(hpq:q-p≠0),0<JZ a b N→
   0≤JZ z b N/(JZ a b N*(q-p))→0≤JZ a z N/(JZ a b N*(q-p))→
   0≤-p/(q-p)→-p/(q-p)≤1→
   ∃t:ℝ,0≤t∧t≤1∧∃α β:ℝ,0≤α∧0≤β∧x+t•(y-x)=α•a+β•b:=by
  intro hpq hM hα hβ ht0 ht1
  refine ⟨-p/(q-p),ht0,ht1,_,_,hα,hβ,?_⟩
  have e:=IL hpq x y
  rw [←hz] at e
  have :(JZ a b N*(q-p))•(x+(-p/(q-p))•(y-x))=
    JZ z b N•a+JZ a z N•b:=by
   rw [mul_smul,←e,key]
  have hne:JZ a b N*(q-p)≠0:=mul_ne_zero hM.ne' hpq
  calc x+(-p/(q-p))•(y-x)
    =(JZ a b N*(q-p))⁻¹•((JZ a b N*(q-p))•
     (x+(-p/(q-p))•(y-x))):=by rw [smul_smul,inv_mul_cancel₀ hne,one_smul]
   _=_:=by
     rw [this,smul_add,smul_smul,smul_smul,div_eq_inv_mul,div_eq_inv_mul]
 split_ifs at h with h1 h2
 ·obtain ⟨hp,hq,hZ1,hZ2⟩:=h1
  have hM:=hNpos _ hZ1.ne' rfl
  have hqp:0<q-p:=by linarith
  refine main hqp.ne' hM (div_nonneg hZ1.le (by positivity)) (div_nonneg hZ2.le (by positivity))
   (div_nonneg (by linarith) hqp.le) ?_
  rw [div_le_one hqp];linarith
 ·obtain ⟨hq,hp,hZ1,hZ2⟩:=h2
  have hM:=hNpos _ hZ1.ne rfl
  have hqp:q-p<0:=by linarith
  refine main hqp.ne hM (div_nonneg_of_nonpos hZ1.le (mul_neg_of_pos_of_neg hM hqp).le)
   (div_nonneg_of_nonpos hZ2.le (mul_neg_of_pos_of_neg hM hqp).le)
   (div_nonneg_of_nonpos (by linarith) hqp.le) ?_
  rw [div_le_one_of_neg hqp];linarith
 ·exact absurd rfl h
theorem K3 {a b x y:Aa} (hp:JZ a b x<0) (hq:0<JZ a b y)
  (hseg:∀t:ℝ,0≤t→t≤1→0<JZ (x+t•(y-x)) b (BZ a b)∧
    0<JZ a (x+t•(y-x)) (BZ a b)):K1 a b x y=1:=by
 have hqp:0<JZ a b y-JZ a b x:=by linarith
 have e:=IL hqp.ne' x y
 have ht0:0≤-JZ a b x/(JZ a b y-JZ a b x):=div_nonneg (by linarith) hqp.le
 have ht1:-JZ a b x/(JZ a b y-JZ a b x)≤1:=by rw [div_le_one hqp];linarith
 obtain ⟨h1,h2⟩:=hseg _ ht0 ht1
 unfold K1
 rw [if_pos ⟨hp,hq,by rw [e,Jn];exact mul_pos hqp h1,
  by rw [e,Jo];exact mul_pos hqp h2⟩]
theorem K2 {a b x y:Aa} (hp:0<JZ a b x) (hq:JZ a b y<0)
  (hseg:∀t:ℝ,0≤t→t≤1→0<JZ (x+t•(y-x)) b (BZ a b)∧
    0<JZ a (x+t•(y-x)) (BZ a b)):K1 a b x y=-1:=by
 have hqp:JZ a b y-JZ a b x<0:=by linarith
 have e:=IL hqp.ne x y
 have ht0:0≤-JZ a b x/(JZ a b y-JZ a b x):=
  div_nonneg_of_nonpos (by linarith) hqp.le
 have ht1:-JZ a b x/(JZ a b y-JZ a b x)≤1:=by
  rw [div_le_one_of_neg hqp];linarith
 obtain ⟨h1,h2⟩:=hseg _ ht0 ht1
 unfold K1
 rw [if_neg (fun h=>by linarith [h.1]),if_pos ⟨hq,hp,
  by rw [e,Jn];exact mul_neg_of_neg_of_pos hqp h1,
  by rw [e,Jo];exact mul_neg_of_neg_of_pos hqp h2⟩]
open MeasureTheory in
theorem Cy {U:Set Aa} (hU:IsOpen U) (hne:U.Nonempty)
  (Ns:Finset Aa):∃x∈U,∀n∈Ns,n≠0→inner ℝ n x≠0:=by
 by_contra hcon
 push_neg at hcon
 have hnull:∀n∈Ns,n≠0→volume {x:Aa | inner ℝ n x=0}=0:=by
  intro n _ hn
  have hker:{x:Aa | inner ℝ n x=0}=(LinearMap.ker (innerₛₗ ℝ n):Set Aa):=by
   ext x;simp
  rw [hker]
  apply Measure.addHaar_submodule
  intro htop
  have :n∈LinearMap.ker (innerₛₗ ℝ n):=by rw [htop];trivial
  simp at this
  exact hn this
 have hsub:U⊆ ⋃ n∈Ns.filter (· ≠0),{x:Aa | inner ℝ n x=0}:=by
  intro x hx
  obtain ⟨n,hn,hn0,hx0⟩:=hcon x hx
  simp only [Set.mem_iUnion,Set.mem_setOf_eq,Finset.mem_filter]
  exact ⟨n,⟨hn,hn0⟩,hx0⟩
 have h0:volume (⋃ n∈Ns.filter (· ≠0),{x:Aa | inner ℝ n x=0})=0:=by
  refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) (zero_le)
  rw [Finset.sum_eq_zero]
  intro n hn
  rw [Finset.mem_filter] at hn
  exact hnull n hn.1 hn.2
 have hpos:=hU.measure_pos volume hne
 exact hpos.ne' (measure_mono_null hsub h0)
end
end FanCrossing
end E99.AW
end
section
namespace E99.AW
section FanIntegration
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma Ba (a b c:Aa):BZ a (b+c)=BZ a b+BZ a c:=by
 ext k;fin_cases k<;>simp [BZ]<;>ring
lemma Bk (a b:Aa) (r:ℝ):BZ a (r•b)=r•BZ a b:=by
 ext k;fin_cases k<;>simp [BZ]<;>ring
lemma Bp (a:Aa):BZ a 0=0:=by
 ext k;fin_cases k<;>simp [BZ]
lemma Bj (a:Aa):BZ a a=0:=by
 ext k;fin_cases k<;>simp [BZ]<;>ring
lemma Bm (a:Aa) (s:Finset ι) (c:ι→ℝ) (v:ι→Aa):
  BZ a (∑ j∈s,c j•v j)=∑j∈s,c j•BZ a (v j):=by
 induction s using Finset.induction_on with
 | empty=>simp [Bp]
 | insert k s hk ih=>
   rw [Finset.sum_insert hk,Finset.sum_insert hk,Ba,Bk,ih]
lemma Bl (a:Aa) (s:Finset ι) (c:ι→ℝ) (v:ι→Aa):
  BZ (∑ j∈s,c j•v j) a=∑j∈s,c j•BZ (v j) a:=by
 rw [Bn,Bm,←Finset.sum_neg_distrib]
 refine Finset.sum_congr rfl fun j _=>?_
 rw [Bn a (v j),smul_neg]
variable (S:Finset ι) (u:ι→Aa) (W:ι→ι→ℝ) (d:Aa)
def Dn (x:Aa):Aa:=
 ∑i∈S,∑j∈S,if Eb (u i) (u j) d x then
  (-(1/2)*W i j*IM (JZ (u i) (u j) d))•BZ (u i) (u j) else 0
def AA (x:Aa):Prop:=
 (∀ i∈S,∀j∈S,BZ (u i) (u j)≠0→JZ (u i) (u j) x≠0)∧
   ∀i∈S,JZ (u i) x d≠0
def A9 (x y:Aa):Prop:=
 AA S u d x∧AA S u d y∧(∀ i∈S,JZ x y (u i)≠0)∧JZ x y d≠0
variable {S u W d}
lemma FI (P Q:Prop) [Decidable P] [Decidable Q] (v:Aa):
  ((if P then v else 0)-if Q then v else 0)=
    ((if P then (1:ℝ) else 0)-if Q then 1 else 0)•v:=by
 split_ifs<;>simp
theorem Dq (hd:∀i∈S,∀j∈S,BZ (u i) (u j)≠0→JZ (u i) (u j) d≠0)
  (hWs:∀i j,W i j=W j i) (hker:∀i∈S,∑j∈S,W i j•u j=0) {x y:Aa}
  (hxy:A9 S u d x y):
  Dn S u W d y-Dn S u W d x=
   ∑i∈S,∑j∈S,(-(1/2)*W i j*K1 (u i) (u j) x y)•BZ (u i) (u j):=by
 obtain ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩,hxyu,hxyd⟩:=hxy
 have hterm:∀i∈S,∀j∈S,
   ((if Eb (u i) (u j) d y then
     (-(1/2)*W i j*IM (JZ (u i) (u j) d))•BZ (u i) (u j) else 0)-
   if Eb (u i) (u j) d x then
    (-(1/2)*W i j*IM (JZ (u i) (u j) d))•BZ (u i) (u j) else 0)=
   (-(1/2)*W i j*K1 (u i) (u j) x y)•BZ (u i) (u j)+
   (-(1/2)*K1 (u j) d x y)•(W i j•BZ (u i) (u j))+
   (-(1/2)*K1 d (u i) x y)•(W i j•BZ (u i) (u j)):=by
  intro i hi j hj
  rw [FI]
  by_cases hN:BZ (u i) (u j)=0
  ·simp [hN]
  have hD:=hd i hi j hj hN
  have swap:∀z,JZ z (u j) d=-JZ (u j) z d:=fun z=>by unfold JZ;ring
  have step:=Ec (x:=x) (y:=y) hD
   (by rw [swap];exact neg_ne_zero.2 (hx2 j hj)) (hx2 i hi) (hx1 i hi j hj hN)
   (by rw [swap];exact neg_ne_zero.2 (hy2 j hj)) (hy2 i hi) (hy1 i hi j hj hN)
   (hxyu i hi) (hxyu j hj) hxyd
  rw [step,smul_smul]
  have hs:=IN (JZ (u i) (u j) d)
  simp only [smul_smul,←add_smul]
  congr 1
  linear_combination (-(1/2)*W i j*(K1 (u i) (u j) x y+
   K1 (u j) d x y+K1 d (u i) x y))*hs
 unfold Dn
 rw [←Finset.sum_sub_distrib]
 simp_rw [←Finset.sum_sub_distrib]
 rw [Finset.sum_congr rfl fun i hi=>Finset.sum_congr rfl fun j hj=>hterm i hi j hj]
 simp only [Finset.sum_add_distrib]
 have h3:∑i∈S,∑j∈S,
   (-(1/2)*K1 d (u i) x y)•(W i j•BZ (u i) (u j))=0:=by
  refine Finset.sum_eq_zero fun i hi=>?_
  rw [←Finset.smul_sum,←Bm,hker i hi,Bp,smul_zero]
 have h2:∑i∈S,∑j∈S,
   (-(1/2)*K1 (u j) d x y)•(W i j•BZ (u i) (u j))=0:=by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj=>?_
  rw [←Finset.smul_sum]
  have :∑i∈S,W i j•BZ (u i) (u j)=BZ (∑ i∈S,W j i•u i) (u j):=by
   rw [Bl]
   exact Finset.sum_congr rfl fun i _=>by rw [hWs]
  rw [this,hker j hj,Bn,Bp,neg_zero,smul_zero]
 rw [h2,h3,add_zero,add_zero]
end
end FanIntegration
section FanCones
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*} {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)}
lemma Bo (a:Aa):BZ 0 a=0:=by
 ext k;fin_cases k<;>simp [BZ]
lemma Bg (a b:Aa):
  BZ (BZ a b) a=(inner ℝ a a)•b-(inner ℝ a b)•a:=by
 rw [Ek a a,Ek a b]
 ext k;fin_cases k<;>simp [BZ]<;>ring
lemma Jj {a b c:Aa} (h:LinearIndependent ℝ ![a,b,c]):
  JZ a b c≠0:=by
 intro h0
 have hab:BZ a b=0:=Cl h
  (by rw [real_inner_comm,Eh]) (by rw [real_inner_comm,Ei])
  (by rw [real_inner_comm,Ef,h0])
 have ha:a≠0:=by simpa using h.ne_zero 0
 have key:=Bg a b
 rw [hab,Bo] at key
 rw [Fintype.linearIndependent_iff] at h
 have h1:=h ![-(inner ℝ a b),inner ℝ a a,0] (by
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,
   Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,zero_smul,add_zero,neg_smul]
  rw [key];abel) 1
 simp only [Matrix.cons_val_one] at h1
 exact ha (inner_self_eq_zero.1 h1)
lemma BE (b c:Aa):Continuous fun z=>JZ z b c:=by
 have :(fun z=>JZ z b c)=fun z=>inner ℝ (BZ b c) z:=by
  funext z;rw [Ef];unfold JZ;ring
 rw [this];exact continuous_const.inner continuous_id
lemma BF (a c:Aa):Continuous fun z=>JZ a z c:=by
 have :(fun z=>JZ a z c)=fun z=>inner ℝ (BZ c a) z:=by
  funext z;rw [Ef];unfold JZ;ring
 rw [this];exact continuous_const.inner continuous_id
lemma BG (a b:Aa):Continuous fun z=>JZ a b z:=by
 have :(fun z=>JZ a b z)=fun z=>inner ℝ (BZ a b) z:=by
  funext z;rw [Ef]
 rw [this];exact continuous_const.inner continuous_id
lemma JF {M:Type*} [AddCommMonoid M] (f:ι→M) {a b c:ι} (hab:a≠b)
  (hac:a≠c) (hbc:b≠c):∑k∈({a,b,c}:Finset ι),f k=f a+f b+f c:=by
 rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),
  Finset.sum_singleton,add_assoc]
lemma AM.DT (hfan:AM S u T) {τ:Finset ι} (hτ:τ∈T)
  {i j:ι} (hi:i∈τ) (hj:j∈τ) (hij:i≠j):
  ∃a,a≠i∧a≠j∧τ={i,j,a}:=by
 have hj':j∈τ.erase i:=Finset.mem_erase.2 ⟨hij.symm,hj⟩
 have h1:((τ.erase i).erase j).card=1:=by
  rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,hfan.card τ hτ]
 obtain ⟨a,ha⟩:=Finset.card_eq_one.1 h1
 have haτ:a∈(τ.erase i).erase j:=by rw [ha];simp
 simp only [Finset.mem_erase] at haτ
 refine ⟨a,haτ.2.1,haτ.1,?_⟩
 rw [←Finset.insert_erase hi,←Finset.insert_erase hj',ha]
lemma AM.DU (hfan:AM S u T) {τ:Finset ι}
  (hτ:τ∈T) {k:ι} (hk:k∈τ):
  ∃p q,p≠k∧q≠k∧p≠q∧τ={k,p,q}:=by
 have h1:(τ.erase k).card=2:=by rw [Finset.card_erase_of_mem hk,hfan.card τ hτ]
 obtain ⟨p,q,hpq,he⟩:=Finset.card_eq_two.1 h1
 have hp:p∈τ.erase k:=by rw [he];simp
 have hq:q∈τ.erase k:=by rw [he];simp
 refine ⟨p,q,(Finset.mem_erase.1 hp).1,(Finset.mem_erase.1 hq).1,hpq,?_⟩
 rw [←Finset.insert_erase hk,he]
lemma AM.Ji (hfan:AM S u T) {a b c:ι} (hab:a≠b)
  (hac:a≠c) (hbc:b≠c) (hτ:({a,b,c}:Finset ι)∈T):
  JZ (u a) (u b) (u c)≠0:=
 Jj (hfan.Ee hab hac hbc hτ)
def F1 (u:ι→Aa) (τ:Finset ι):Set Aa:=
 {z | ∃c:ι→ℝ,(∀ k∈τ,0<c k)∧z=∑k∈τ,c k•u k}
lemma F3 (τ:Finset ι):F1 u τ⊆Dz u τ:=by
 rintro z ⟨c,hc,rfl⟩;exact ⟨c,fun k hk=>(hc k hk).le,rfl⟩
lemma E1 {B C:Finset ι} (hBC:B⊆C):Dz u B⊆Dz u C:=by
 rintro z ⟨c,hc,rfl⟩
 refine ⟨fun m=>if m∈B then c m else 0,fun m _=>?_,(J1 u hBC c).symm⟩
 dsimp only;split_ifs with h
 ·exact hc m h
 ·exact le_refl 0
lemma GA {i j:ι} (hij:i≠j) {α β:ℝ} (hα:0≤α) (hβ:0≤β):
  α•u i+β•u j∈Dz u {i,j}:=by
 refine ⟨fun m=>if m=i then α else β,fun m _=>by dsimp only;split_ifs<;>assumption,?_⟩
 rw [Finset.sum_pair hij];simp [hij.symm]
lemma GF {a b c:ι} (hab:a≠b) (hac:a≠c) (hbc:b≠c)
  {α β γ:ℝ} (hα:0<α) (hβ:0<β) (hγ:0<γ):
  α•u a+β•u b+γ•u c∈F1 u {a,b,c}:=by
 refine ⟨fun m=>if m=a then α else if m=b then β else γ,fun m hm=>?_,?_⟩
 ·dsimp only;split_ifs<;>assumption
 ·rw [JF _ hab hac hbc];simp [hab.symm,hac.symm,hbc.symm]
lemma GG {a b c : ι} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
  (hD : JZ (u a) (u b) (u c) ≠ 0) (z : Aa) :
  z ∈ F1 u {a, b, c} ↔ 0 < JZ z (u b) (u c) / JZ (u a) (u b) (u c) ∧
    0 < JZ (u a) z (u c) / JZ (u a) (u b) (u c) ∧
    0 < JZ (u a) (u b) z / JZ (u a) (u b) (u c) := by
 constructor
 ·rintro ⟨w, hw, rfl⟩
  rw [JF _ hab hac hbc]
  have e1 : JZ (w a • u a + w b • u b + w c • u c) (u b) (u c) =
    w a * JZ (u a) (u b) (u c) := by
   simp only [JZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e2 : JZ (u a) (w a • u a + w b • u b + w c • u c) (u c) =
    w b * JZ (u a) (u b) (u c) := by
   simp only [JZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have e3 : JZ (u a) (u b) (w a • u a + w b • u b + w c • u c) =
    w c * JZ (u a) (u b) (u c) := by
   simp only [JZ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e1, e2, e3, mul_div_cancel_right₀ _ hD, mul_div_cancel_right₀ _ hD,
   mul_div_cancel_right₀ _ hD]
  exact ⟨hw a (by simp), hw b (by simp), hw c (by simp)⟩
 ·rintro ⟨h1, h2, h3⟩
  have hz : z = (JZ z (u b) (u c) / JZ (u a) (u b) (u c)) • u a +
    (JZ (u a) z (u c) / JZ (u a) (u b) (u c)) • u b +
    (JZ (u a) (u b) z / JZ (u a) (u b) (u c)) • u c := by
   have hc := BY (u a) (u b) (u c) z
   calc z = (JZ (u a) (u b) (u c))⁻¹ • (JZ (u a) (u b) (u c) • z) := by
         rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
    _ = _ := by
        rw [hc, smul_add, smul_add, smul_smul, smul_smul, smul_smul, div_eq_inv_mul,
         div_eq_inv_mul, div_eq_inv_mul]
  rw [hz]; exact GF hab hac hbc h1 h2 h3
lemma AM.FD (hfan:AM S u T) {τ:Finset ι}
  (hτ:τ∈T):IsOpen (F1 u τ):=by
 obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.1 (hfan.card _ hτ)
 have hD:=hfan.Ji hab hac hbc hτ
 have :F1 u {a,b,c}={z | 0<JZ z (u b) (u c)/JZ (u a) (u b) (u c)}∩
   {z | 0<JZ (u a) z (u c)/JZ (u a) (u b) (u c)}∩
   {z | 0<JZ (u a) (u b) z/JZ (u a) (u b) (u c)}:=by
  ext z;rw [GG hab hac hbc hD];simp [and_assoc]
 rw [this]
 refine ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_)).inter
  (isOpen_lt continuous_const ?_)
 ·exact (BE _ _).div_const _
 ·exact (BF _ _).div_const _
 ·exact (BG _ _).div_const _
lemma F2 {τ:Finset ι} {x y:Aa} (hx:x∈F1 u τ)
  (hy:y∈F1 u τ) {t:ℝ} (ht0:0≤t) (ht1:t≤1):
  x+t•(y-x)∈F1 u τ:=by
 obtain ⟨c,hc,rfl⟩:=hx
 obtain ⟨c',hc',rfl⟩:=hy
 refine ⟨fun k=>(1-t)*c k+t*c' k,fun k hk=>?_,?_⟩
 ·rcases ht1.lt_or_eq with h | h
  ·have :=mul_pos (sub_pos.2 h) (hc k hk)
   have :=mul_nonneg ht0 (hc' k hk).le
   dsimp only;linarith
  ·subst h;simp [hc' k hk]
 ·simp only [add_smul,mul_smul,Finset.sum_add_distrib,←Finset.smul_sum]
  module
lemma AM.B6 (hfan:AM S u T) {σ B:Finset ι}
  (hσ:σ∈T) (hB:B⊆σ) {z:Aa} (hz:z∈Dz u B) (c:ι→ℝ)
  (hzc:z=∑e∈σ,c e•u e):∀e∈σ,e∉B→c e=0:=by
 obtain ⟨w,-,hw⟩:=hz
 intro e he heB
 have :=hfan.coeff_eq_zero hσ (fun m=>(if m∈B then w m else 0)-c m) (by
  simp only [sub_smul,Finset.sum_sub_distrib]
  rw [J1 u hB,←hw,←hzc,sub_self]) e he
 simpa [heB] using this
lemma AM.Iy (hfan:AM S u T) {τ B:Finset ι}
  (hτ:τ∈T) {z:Aa} (hz:z∈F1 u τ) (hB:B⊆τ) (hzB:z∈Dz u B):
  τ⊆B:=by
 obtain ⟨c,hc,hzc⟩:=hz
 intro k hk
 by_contra hkB
 have :=hfan.B6 hτ hB hzB c hzc k hk hkB
 linarith [hc k hk]
lemma AM.Gs (hfan:AM S u T) {τ:Finset ι}
  (hτ:τ∈T) {z:Aa} (hz:z∈F1 u τ) {k l:ι} (hkl:A4 T k l)
  (hzkl:z∈Dz u {k,l}):False:=by
 obtain ⟨hne,σ,hσ,hk,hl⟩:=hkl
 have hsub:({k,l}:Finset ι)⊆σ:=by
  intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 have hI:z∈Dz u (τ∩σ):=by
  rw [←hfan.inter τ hτ σ hσ]
  exact ⟨F3 τ hz,E1 hsub hzkl⟩
 have h1:=hfan.Iy hτ hz Finset.inter_subset_left hI
 have hτσ:τ=σ:=Finset.eq_of_subset_of_card_le (h1.trans Finset.inter_subset_right)
  (by rw [hfan.card σ hσ,hfan.card τ hτ])
 subst hτσ
 have h2:=Finset.card_le_card (hfan.Iy hτ hz hsub hzkl)
 rw [hfan.card τ hτ] at h2
 have :=Finset.card_le_two (a:=k) (b:=l)
 omega
lemma AM.CY (hfan:AM S u T) {i j k l:ι}
  (hij:A4 T i j) (hkl:A4 T k l) (hne:({k,l}:Finset ι)≠{i,j}):
  u i+u j∉Dz u {k,l}:=by
 intro hm
 obtain ⟨hij',ρ,hρ,hiρ,hjρ⟩:=hij
 obtain ⟨hkl',σ,hσ,hkσ,hlσ⟩:=hkl
 have hsub:({k,l}:Finset ι)⊆σ:=by
  intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 have hrep:∀τ:Finset ι,i∈τ→j∈τ→
   u i+u j=∑e∈τ,((if e=i then (1:ℝ) else 0)+if e=j then 1 else 0)•u e:=by
  intro τ hi hj
  simp only [add_smul,Finset.sum_add_distrib]
  rw [J3 u hi,J3 u hj]
 have hmρ:u i+u j∈Dz u ρ:=
  ⟨_,fun e _=>by split_ifs<;>norm_num,hrep ρ hiρ hjρ⟩
 have hI:u i+u j∈Dz u (ρ∩σ):=by
  rw [←hfan.inter ρ hρ σ hσ];exact ⟨hmρ,E1 hsub hm⟩
 have hiσ:i∈σ:=by
  by_contra h
  have :=hfan.B6 hρ Finset.inter_subset_left hI _ (hrep ρ hiρ hjρ) i hiρ
   (fun h'=>h (Finset.mem_inter.1 h').2)
  simp [hij'] at this
 have hjσ:j∈σ:=by
  by_contra h
  have :=hfan.B6 hρ Finset.inter_subset_left hI _ (hrep ρ hiρ hjρ) j hjρ
   (fun h'=>h (Finset.mem_inter.1 h').2)
  simp [hij'.symm] at this
 have hi:i∈({k,l}:Finset ι):=by
  by_contra h
  have :=hfan.B6 hσ hsub hm _ (hrep σ hiσ hjσ) i hiσ h
  simp [hij'] at this
 have hj:j∈({k,l}:Finset ι):=by
  by_contra h
  have :=hfan.B6 hσ hsub hm _ (hrep σ hiσ hjσ) j hjσ h
  simp [hij'.symm] at this
 apply hne
 symm
 refine Finset.eq_of_subset_of_card_le ?_ ?_
 ·intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | rfl<;>assumption
 ·rw [Finset.card_pair hij'];exact Finset.card_le_two
lemma AM.Gx (hfan:AM S u T) {i j a b:ι}
  (hij:i≠j) (hai:a≠i) (haj:a≠j) (hbi:b≠i) (hbj:b≠j) (hab:a≠b)
  (hτ:({i,j,a}:Finset ι)∈T) (hτ':({i,j,b}:Finset ι)∈T):
  JZ (u i) (u j) (u a)*JZ (u i) (u j) (u b)<0:=by
 have hPa:=hfan.Ji hij hai.symm haj.symm hτ
 have hPb:=hfan.Ji hij hbi.symm hbj.symm hτ'
 by_contra hcon
 push_neg at hcon
 have hprod:0<JZ (u i) (u j) (u a)*JZ (u i) (u j) (u b):=
  lt_of_le_of_ne hcon (mul_ne_zero hPa hPb).symm
 set Pb:=JZ (u i) (u j) (u b)
 set α:=JZ (u a) (u j) (u b)/Pb
 set β:=JZ (u i) (u a) (u b)/Pb
 set γ:=JZ (u i) (u j) (u a)/Pb
 have hγ:0<γ:=by
  have :γ=JZ (u i) (u j) (u a)*Pb/Pb^2:=by
   simp only [γ];field_simp
  rw [this];exact div_pos hprod (by positivity)
 have hua:u a=α•u i+β•u j+γ•u b:=by
  have hc:=BY (u i) (u j) (u b) (u a)
  calc u a=Pb⁻¹•(Pb•u a):=by rw [smul_smul,inv_mul_cancel₀ hPb,one_smul]
   _=_:=by
     rw [hc,smul_add,smul_add,smul_smul,smul_smul,smul_smul]
     simp only [α,β,γ,div_eq_inv_mul]
 set ε:=1/(1+ |α| + |β|)
 have hden:0<1+ |α| + |β| :=by positivity
 have hε:0<ε:=by positivity
 have hεα:0<1+ε*α:=by
  have :ε* |α| <1:=by
   rw [div_mul_eq_mul_div,one_mul,div_lt_one hden];linarith [abs_nonneg β]
  nlinarith [neg_abs_le α,abs_nonneg α]
 have hεβ:0<1+ε*β:=by
  have :ε* |β| <1:=by
   rw [div_mul_eq_mul_div,one_mul,div_lt_one hden];linarith [abs_nonneg α]
  nlinarith [neg_abs_le β,abs_nonneg β]
 set w:=(1:ℝ)•u i+(1:ℝ)•u j+ε•u a
 have hw:w∈F1 u {i,j,a}:=
  GF hij hai.symm haj.symm one_pos one_pos hε
 have hw':w∈F1 u {i,j,b}:=by
  have :w=(1+ε*α)•u i+(1+ε*β)•u j+(ε*γ)•u b:=by
   simp only [w,hua];module
  rw [this];exact GF hij hbi.symm hbj.symm hεα hεβ (mul_pos hε hγ)
 have hI:w∈Dz u ({i,j,a}∩{i,j,b}):=by
  rw [←hfan.inter _ hτ _ hτ']
  exact ⟨F3 _ hw,F3 _ hw'⟩
 have hsub:=hfan.Iy hτ hw Finset.inter_subset_left hI
 have :a∈({i,j,b}:Finset ι):=(Finset.mem_inter.1 (hsub (by simp))).2
 simp only [Finset.mem_insert,Finset.mem_singleton] at this
 rcases this with h | h | h
 ·exact hai h
 ·exact haj h
 ·exact hab h
end
end FanCones
section FanGradientExists
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*} {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)} {W:ι→ι→ℝ}
 {d:Aa}
lemma Jh (a z c:Aa):JZ a z c=inner ℝ (BZ c a) z:=by
 rw [Ef];unfold JZ;ring
lemma DB (hdS:∀i∈S,BZ d (u i)≠0) (hSne:S.Nonempty) {U:Set Aa}
  (hU:IsOpen U) (hne:U.Nonempty) (xs:Finset Aa) (hxs:∀x∈xs,AA S u d x):
  ∃y∈U,AA S u d y∧∀x∈xs,A9 S u d x y:=by
 obtain ⟨y,hyU,hy⟩:=Cy hU hne
  ((S ×ˢ S).image (fun p=>BZ (u p.1) (u p.2))∪S.image (fun i=>BZ d (u i))∪
    (xs ×ˢ S).image (fun p=>BZ (u p.2) p.1)∪xs.image (fun x=>BZ d x))
 have hgy:AA S u d y:=by
  refine ⟨fun i hi j hj hN=>?_,fun i hi=>?_⟩
  ·rw [Jg]
   exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem (fun p:ι×ι=>BZ (u p.1) (u p.2))
      (show (i,j)∈S ×ˢ S from Finset.mem_product.2 ⟨hi,hj⟩))))) hN
  ·rw [Jh]
   exact hy _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun i=>BZ d (u i)) hi)))) (hdS i hi)
 refine ⟨y,hyU,hgy,fun x hx=>⟨hxs x hx,hgy,fun i hi=>?_,?_⟩⟩
 ·have e:JZ x y (u i)=inner ℝ (BZ (u i) x) y:=by
   rw [Ef];unfold JZ;ring
  rw [e]
  refine hy _ (Finset.mem_union_left _ (Finset.mem_union_right _
   (Finset.mem_image_of_mem (fun p:Aa×ι=>BZ (u p.2) p.1)
     (show (x,i)∈xs ×ˢ S from Finset.mem_product.2 ⟨hx,hi⟩)))) ?_
  intro h0
  apply (hxs x hx).2 i hi
  rw [Jg,h0,inner_zero_left]
 ·have e:JZ x y d=inner ℝ (BZ d x) y:=by rw [Ef];unfold JZ;ring
  rw [e]
  refine hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x=>BZ d x) hx)) ?_
  intro h0
  obtain ⟨i0,hi0⟩:=hSne
  apply (hxs x hx).2 i0 hi0
  have :JZ (u i0) x d=-inner ℝ (BZ d x) (u i0):=by
   rw [Ef];unfold JZ;ring
  rw [this,h0,inner_zero_left,neg_zero]
lemma Dp
  (hd:∀i∈S,∀j∈S,BZ (u i) (u j)≠0→JZ (u i) (u j) d≠0)
  (hWs:∀i j,W i j=W j i) (hker:∀i∈S,∑j∈S,W i j•u j=0) {x y:Aa}
  (hxy:A9 S u d x y)
  (hno:∀i∈S,∀j∈S,i≠j→W i j≠0→∀t:ℝ,0≤t→t≤1→
    x+t•(y-x)∉Dz u {i,j}):
  Dn S u W d y=Dn S u W d x:=by
 rw [←sub_eq_zero,Dq hd hWs hker hxy]
 refine Finset.sum_eq_zero fun i hi=>Finset.sum_eq_zero fun j hj=>?_
 by_cases hij:i=j
 ·subst hij;rw [Bj,smul_zero]
 by_cases hW:W i j=0
 ·simp [hW]
 have :K1 (u i) (u j) x y=0:=by
  by_contra h
  obtain ⟨t,ht0,ht1,α,β,hα,hβ,he⟩:=K5 h
  exact hno i hi j hj hij hW t ht0 ht1 (by rw [he];exact GA hij hα hβ)
 simp [this]
lemma CA {M:Type*} [AddCommMonoid M] (S:Finset ι) {i j:ι} (hi:i∈S)
  (hj:j∈S) (A:M):∑i'∈S,∑j'∈S,(if i'=i∧j'=j then A else 0)=A:=by
 rw [Finset.sum_eq_single i,Finset.sum_eq_single j]
 ·simp
 ·intro b _ hb;simp [hb]
 ·intro h;exact absurd hj h
 ·intro b _ hb;simp [hb]
 ·intro h;exact absurd hi h
lemma Gz {i j i' j':ι} (hij:i'≠j') (h1:¬(i'=i∧j'=j))
  (h2:¬(i'=j∧j'=i)):({i',j'}:Finset ι)≠{i,j}:=by
 intro heq
 have hi':i'∈({i,j}:Finset ι):=heq▸(by simp)
 have hj':j'∈({i,j}:Finset ι):=heq▸(by simp)
 simp only [Finset.mem_insert,Finset.mem_singleton] at hi' hj'
 rcases hi' with rfl | rfl<;>rcases hj' with rfl | rfl<;>tauto
lemma C3 (c v:Aa) {r:ℝ} (hr:0< r):
  dist (c+(r/(2*(‖v‖+1)))•v) c< r:=by
 rw [dist_eq_norm,add_sub_cancel_left,norm_smul,
  Real.norm_of_nonneg (by positivity)]
 rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
 nlinarith [norm_nonneg v]
theorem Ds (hfan:AM S u T) (hused:∀i∈S,∃τ∈T,i∈τ)
  (hWs:∀i j,W i j=W j i)
  (hsupp:∀i∈S,∀j∈S,i≠j→W i j≠0→A4 T i j)
  (hker:∀i∈S,∑j∈S,W i j•u j=0):
  ∃g:Finset ι→Aa,A6 T u W g:=by
 obtain ⟨τ0,hτ0,-⟩:=hfan.complete 0
 have hSne:S.Nonempty:=by
  obtain ⟨a,b,c,-,-,-,he⟩:=Finset.card_eq_three.1 (hfan.card _ hτ0)
  exact ⟨a,hfan.subset _ hτ0 (by rw [he];simp)⟩
 obtain ⟨d,-,hd0⟩:=Cy isOpen_univ Set.univ_nonempty
  ((S ×ˢ S).image fun p=>BZ (u p.1) (u p.2))
 have hd:∀i∈S,∀j∈S,BZ (u i) (u j)≠0→JZ (u i) (u j) d≠0:=
  fun i hi j hj hN=>by
   rw [Jg]
   exact hd0 _ (Finset.mem_image_of_mem (fun p:ι×ι=>BZ (u p.1) (u p.2))
    (show (i,j)∈S ×ˢ S from Finset.mem_product.2 ⟨hi,hj⟩)) hN
 have hdS:∀i∈S,BZ d (u i)≠0:=by
  intro i hi h0
  obtain ⟨τ,hτ,hiτ⟩:=hused i hi
  obtain ⟨p,q,hpi,hqi,hpq,rfl⟩:=hfan.DU hτ hiτ
  have hD:=hfan.Ji hpi.symm hqi.symm hpq hτ
  have hp:p∈S:=hfan.subset _ hτ (by simp)
  apply hd i hi p hp (Bh hD)
  have :JZ (u i) (u p) d=inner ℝ (BZ d (u i)) (u p):=by
   rw [Ef];unfold JZ;ring
  rw [this,h0,inner_zero_left]
 have hex:∀τ∈T,∃x∈F1 u τ,AA S u d x:=by
  intro τ hτ
  have hne:(F1 u τ).Nonempty:=by
   obtain ⟨a,b,c,hab,hac,hbc,rfl⟩:=Finset.card_eq_three.1 (hfan.card _ hτ)
   exact ⟨_,GF (u:=u) hab hac hbc one_pos one_pos one_pos⟩
  obtain ⟨x,hx,hgx,-⟩:=DB hdS hSne (hfan.FD hτ) hne ∅
   (by simp)
  exact ⟨x,hx,hgx⟩
 choose! xτ hxτ hgxτ using hex
 have hconst:∀τ∈T,∀x∈F1 u τ,AA S u d x→
   Dn S u W d x=Dn S u W d (xτ τ):=by
  intro τ hτ x hx hgx
  obtain ⟨y,hy,-,hpair⟩:=DB hdS hSne (hfan.FD hτ) ⟨x,hx⟩
   {x,xτ τ} (by
     intro z hz
     simp only [Finset.mem_insert,Finset.mem_singleton] at hz
     rcases hz with rfl | rfl
     exacts [hgx,hgxτ τ hτ])
  have key:∀z∈F1 u τ,A9 S u d z y→Dn S u W d y=Dn S u W d z:=by
   intro z hz hzy
   refine Dp hd hWs hker hzy fun i hi j hj hij hW t ht0 ht1 hmem=>?_
   exact hfan.Gs hτ (F2 hz hy ht0 ht1)
    (hsupp i hi j hj hij hW) hmem
  rw [←key x hx (hpair x (by simp)),key (xτ τ) (hxτ τ hτ) (hpair _ (by simp))]
 refine ⟨fun τ=>Dn S u W d (xτ τ),⟨?_,?_⟩⟩
 ·
  intro τ hτ τ' hτ' k hk hk'
  set P:=(S ×ˢ S).filter fun p:ι×ι=>p.1≠p.2∧W p.1 p.2≠0∧p.1≠k∧p.2≠k
  have hQ:IsClosed (⋃ p∈P,Dz u {p.1,p.2}):=
   isClosed_biUnion_finset fun p _=>F9 u _
  have hkQ:u k∉ ⋃ p∈P,Dz u {p.1,p.2}:=by
   simp only [Set.mem_iUnion,not_exists]
   intro p hp hmem
   rw [Finset.mem_filter,Finset.mem_product] at hp
   obtain ⟨⟨h1,h2⟩,hne,hW,hk1,hk2⟩:=hp
   obtain ⟨-,σ,hσ,hp1,hp2⟩:=hsupp _ h1 _ h2 hne hW
   refine hfan.I3 ⟨τ,hτ,hk⟩ hσ (B:={p.1,p.2}) ?_ ?_ hmem
   ·intro m hm;simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl<;>assumption
   ·simp [Ne.symm hk1,Ne.symm hk2]
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.1 hQ.isOpen_compl (u k) hkQ
  have hne_int:∀σ∈T,k∈σ→(F1 u σ∩Metric.ball (u k) r).Nonempty:=by
   intro σ hσ hkσ
   obtain ⟨p,q,hpk,hqk,hpq,rfl⟩:=hfan.DU hσ hkσ
   set ε:=r/(2*(‖u p+u q‖+1))
   have hε:0<ε:=by positivity
   refine ⟨(1:ℝ)•u k+ε•u p+ε•u q,
    GF hpk.symm hqk.symm hpq one_pos hε hε,?_⟩
   have :(1:ℝ)•u k+ε•u p+ε•u q=u k+ε•(u p+u q):=by module
   rw [Metric.mem_ball,this]
   exact C3 _ _ hr
  obtain ⟨x,⟨hx,hxb⟩,hgx,-⟩:=DB hdS hSne
   ((hfan.FD hτ).inter Metric.isOpen_ball) (hne_int τ hτ hk) ∅ (by simp)
  obtain ⟨y,⟨hy,hyb⟩,-,hpair⟩:=DB hdS hSne
   ((hfan.FD hτ').inter Metric.isOpen_ball) (hne_int τ' hτ' hk') {x}
   (by simpa using hgx)
  have hxy:=hpair x (Finset.mem_singleton_self x)
  show inner ℝ (u k) (Dn S u W d (xτ τ))=inner ℝ (u k) (Dn S u W d (xτ τ'))
  rw [←hconst τ hτ x hx hgx,←hconst τ' hτ' y hy hxy.2.1,eq_comm,←sub_eq_zero,
   ←inner_sub_right,
   Dq hd hWs hker hxy,inner_sum]
  refine Finset.sum_eq_zero fun i hi=>?_
  rw [inner_sum]
  refine Finset.sum_eq_zero fun j hj=>?_
  rw [inner_smul_right]
  by_cases hik:i=k
  ·subst hik;rw [real_inner_comm,Eh,mul_zero]
  by_cases hjk:j=k
  ·subst hjk;rw [real_inner_comm,Ei,mul_zero]
  by_cases hij:i=j
  ·subst hij;rw [Bj,inner_zero_right,mul_zero]
  by_cases hW:W i j=0
  ·simp [hW]
  have :K1 (u i) (u j) x y=0:=by
   by_contra h
   obtain ⟨t,ht0,ht1,α,β,hα,hβ,he⟩:=K5 h
   have hmem:x+t•(y-x)∈Metric.ball (u k) r:=
    (convex_ball (u k) r).add_smul_sub_mem hxb hyb ⟨ht0,ht1⟩
   apply hball hmem
   simp only [Set.mem_iUnion]
   exact ⟨(i,j),Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi,hj⟩,hij,hW,hik,hjk⟩,
    by rw [he];exact GA hij hα hβ⟩
  simp [this]
 ·
  intro τ hτ τ' hτ' hne i hi j hj hij hi' hj' b hb hbi hbj
  obtain ⟨a,hai,haj,rfl⟩:=hfan.DT hτ hi hj hij
  obtain ⟨b',hb'i,hb'j,rfl⟩:=hfan.DT hτ' hi' hj' hij
  have hbb:b=b':=by
   simp only [Finset.mem_insert,Finset.mem_singleton] at hb
   rcases hb with h | h | h
   ·exact absurd h hbi
   ·exact absurd h hbj
   ·exact h
  subst hbb
  have hab:a≠b:=fun h=>hne (by rw [h])
  have hiS:i∈S:=hfan.subset _ hτ (by simp)
  have hjS:j∈S:=hfan.subset _ hτ (by simp)
  have hPa:=hfan.Ji hij hai.symm haj.symm hτ
  have hPb:=hfan.Ji hij hbi.symm hbj.symm hτ'
  have hopp:=hfan.Gx hij hai haj hbi hbj hab hτ hτ'
  have hN:BZ (u i) (u j)≠0:=Bh hPa
  have hNpos:0<JZ (u i) (u j) (BZ (u i) (u j)):=Jd hN
  have hN'pos:0<JZ (u j) (u i) (BZ (u j) (u i)):=
   Jd (by rw [Bn];exact neg_ne_zero.2 hN)
  set P:=(S ×ˢ S).filter fun p:ι×ι=>
   p.1≠p.2∧W p.1 p.2≠0∧({p.1,p.2}:Finset ι)≠{i,j}
  have hQ:IsClosed (⋃ p∈P,Dz u {p.1,p.2}):=
   isClosed_biUnion_finset fun p _=>F9 u _
  have hmQ:u i+u j∉ ⋃ p∈P,Dz u {p.1,p.2}:=by
   simp only [Set.mem_iUnion,not_exists]
   intro p hp hmem
   rw [Finset.mem_filter,Finset.mem_product] at hp
   obtain ⟨⟨h1,h2⟩,hne',hW,hpair⟩:=hp
   exact hfan.CY ⟨hij,_,hτ,by simp,by simp⟩ (hsupp _ h1 _ h2 hne' hW)
    hpair hmem
  set O:=(⋃ p∈P,Dz u {p.1,p.2})ᶜ∩
   {w | 0<JZ w (u j) (BZ (u i) (u j))}∩{w | 0<JZ (u i) w (BZ (u i) (u j))}∩
   {w | 0<JZ w (u i) (BZ (u j) (u i))}∩{w | 0<JZ (u j) w (BZ (u j) (u i))}
  have hO:IsOpen O:=
   (((hQ.isOpen_compl.inter (isOpen_lt continuous_const (BE _ _))).inter
     (isOpen_lt continuous_const (BF _ _))).inter
     (isOpen_lt continuous_const (BE _ _))).inter
     (isOpen_lt continuous_const (BF _ _))
  have hmO:u i+u j∈O:=by
   refine ⟨⟨⟨⟨hmQ,?_⟩,?_⟩,?_⟩,?_⟩
   ·show 0<JZ (u i+u j) (u j) (BZ (u i) (u j))
    have :JZ (u i+u j) (u j) (BZ (u i) (u j))=
      JZ (u i) (u j) (BZ (u i) (u j)):=by
     simp only [JZ,PiLp.add_apply];ring
    rw [this];exact hNpos
   ·show 0<JZ (u i) (u i+u j) (BZ (u i) (u j))
    have :JZ (u i) (u i+u j) (BZ (u i) (u j))=
      JZ (u i) (u j) (BZ (u i) (u j)):=by
     simp only [JZ,PiLp.add_apply];ring
    rw [this];exact hNpos
   ·show 0<JZ (u i+u j) (u i) (BZ (u j) (u i))
    have :JZ (u i+u j) (u i) (BZ (u j) (u i))=
      JZ (u j) (u i) (BZ (u j) (u i)):=by
     simp only [JZ,PiLp.add_apply];ring
    rw [this];exact hN'pos
   ·show 0<JZ (u j) (u i+u j) (BZ (u j) (u i))
    have :JZ (u j) (u i+u j) (BZ (u j) (u i))=
      JZ (u j) (u i) (BZ (u j) (u i)):=by
     simp only [JZ,PiLp.add_apply];ring
    rw [this];exact hN'pos
  obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.1 hO _ hmO
  have hne_int:∀c,c≠i→c≠j→({i,j,c}:Finset ι)∈T→
    (F1 u {i,j,c}∩Metric.ball (u i+u j) r).Nonempty:=by
   intro c hci hcj _
   set ε:=r/(2*(‖u c‖+1))
   have hε:0<ε:=by positivity
   refine ⟨(1:ℝ)•u i+(1:ℝ)•u j+ε•u c,
    GF hij hci.symm hcj.symm one_pos one_pos hε,?_⟩
   have :(1:ℝ)•u i+(1:ℝ)•u j+ε•u c=(u i+u j)+ε•u c:=by module
   rw [Metric.mem_ball,this]
   exact C3 _ _ hr
  obtain ⟨x,⟨hx,hxb⟩,hgx,-⟩:=DB hdS hSne
   ((hfan.FD hτ).inter Metric.isOpen_ball) (hne_int a hai haj hτ) ∅ (by simp)
  obtain ⟨y,⟨hy,hyb⟩,-,hpair⟩:=DB hdS hSne
   ((hfan.FD hτ').inter Metric.isOpen_ball) (hne_int b hbi hbj hτ') {x}
   (by simpa using hgx)
  have hxy:=hpair x (Finset.mem_singleton_self x)
  have hseg:∀t:ℝ,0≤t→t≤1→x+t•(y-x)∈O:=fun t ht0 ht1=>
   hball ((convex_ball _ r).add_smul_sub_mem hxb hyb ⟨ht0,ht1⟩)
  have hsum:Dn S u W d y-Dn S u W d x=
    (-(1/2)*W i j*K1 (u i) (u j) x y)•BZ (u i) (u j)+
    (-(1/2)*W j i*K1 (u j) (u i) x y)•BZ (u j) (u i):=by
   rw [Dq hd hWs hker hxy]
   rw [←CA S hiS hjS ((-(1/2)*W i j*K1 (u i) (u j) x y)•
       BZ (u i) (u j)),
    ←CA S hjS hiS ((-(1/2)*W j i*K1 (u j) (u i) x y)•
     BZ (u j) (u i)),←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun i' hi'=>?_
   rw [←Finset.sum_add_distrib]
   refine Finset.sum_congr rfl fun j' hj'=>?_
   by_cases h1:i'=i∧j'=j
   ·obtain ⟨rfl,rfl⟩:=h1
    rw [if_pos ⟨rfl,rfl⟩,if_neg (fun h=>hij h.1),add_zero]
   by_cases h2:i'=j∧j'=i
   ·obtain ⟨rfl,rfl⟩:=h2
    rw [if_neg h1,if_pos ⟨rfl,rfl⟩,zero_add]
   rw [if_neg h1,if_neg h2,add_zero]
   by_cases hij':i'=j'
   ·subst hij';rw [Bj,smul_zero]
   by_cases hW:W i' j'=0
   ·simp [hW]
   have :K1 (u i') (u j') x y=0:=by
    by_contra h
    obtain ⟨t,ht0,ht1,α,β,hα,hβ,he⟩:=K5 h
    apply (hseg t ht0 ht1).1.1.1.1
    simp only [Set.mem_iUnion]
    exact ⟨(i',j'),Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi',hj'⟩,hij',hW,
     Gz hij' h1 h2⟩,by rw [he];exact GA hij' hα hβ⟩
   simp [this]
  have hsegij:∀t:ℝ,0≤t→t≤1→
    0<JZ (x+t•(y-x)) (u j) (BZ (u i) (u j))∧
    0<JZ (u i) (x+t•(y-x)) (BZ (u i) (u j)):=
   fun t ht0 ht1=>⟨(hseg t ht0 ht1).1.1.1.2,(hseg t ht0 ht1).1.1.2⟩
  have hsegji:∀t:ℝ,0≤t→t≤1→
    0<JZ (x+t•(y-x)) (u i) (BZ (u j) (u i))∧
    0<JZ (u j) (x+t•(y-x)) (BZ (u j) (u i)):=
   fun t ht0 ht1=>⟨(hseg t ht0 ht1).1.2,(hseg t ht0 ht1).2⟩
  have hxs:=((GG hij hai.symm haj.symm hPa x).1 hx).2.2
  have hys:=((GG hij hbi.symm hbj.symm hPb y).1 hy).2.2
  have hswap:∀z,JZ (u j) (u i) z=-JZ (u i) (u j) z:=fun z=>by unfold JZ;ring
  show Dn S u W d (xτ {i,j,b})-Dn S u W d (xτ {i,j,a})=
   (-W i j)•Gy (u i) (u j) (u b)
  rw [←hconst _ hτ x hx hgx,←hconst _ hτ' y hy hxy.2.1,hsum,hWs j i,Bn (u i) (u j)]
  rcases hPb.lt_or_gt with hPbneg | hPbpos
  ·
   have hPapos:0<JZ (u i) (u j) (u a):=by
    by_contra h;push_neg at h;nlinarith [mul_nonneg_of_nonpos_of_nonpos h hPbneg.le]
   have hx0:0<JZ (u i) (u j) x:=by
    rcases div_pos_iff.1 hxs with h | h
    ·exact h.1
    ·exact absurd h.2 (not_lt.2 hPapos.le)
   have hy0:JZ (u i) (u j) y<0:=by
    rcases div_pos_iff.1 hys with h | h
    ·exact absurd h.2 (not_lt.2 hPbneg.le)
    ·exact h.1
   rw [K2 hx0 hy0 hsegij,
    K3 (by rw [hswap];linarith) (by rw [hswap];linarith) hsegji]
   unfold Gy
   rw [if_neg (not_lt.2 hPbneg.le),Bn (u i) (u j)]
   module
  ·
   have hPaneg:JZ (u i) (u j) (u a)<0:=by
    by_contra h;push_neg at h;nlinarith [mul_nonneg h hPbpos.le]
   have hx0:JZ (u i) (u j) x<0:=by
    rcases div_pos_iff.1 hxs with h | h
    ·exact absurd h.2 (not_lt.2 hPaneg.le)
    ·exact h.1
   have hy0:0<JZ (u i) (u j) y:=by
    rcases div_pos_iff.1 hys with h | h
    ·exact h.1
    ·exact absurd h.2 (not_lt.2 hPbpos.le)
   rw [K3 hx0 hy0 hsegij,
    K2 (by rw [hswap];linarith) (by rw [hswap];linarith) hsegji]
   unfold Gy
   rw [if_pos hPbpos]
   module
end
end FanGradientExists
section FacetFrame
open scoped BigOperators Real
noncomputable section
open Classical Real
lemma DA {a:Aa} (ha:‖a‖=1):∃e1 e2:Aa,
  inner ℝ e1 a=0∧inner ℝ e2 a=0∧
  (∀ x:Aa,x=inner ℝ a x•a+inner ℝ e1 x•e1+inner ℝ e2 x•e2)∧
  (∀ x y:Aa,JZ a x y=inner ℝ e1 x*inner ℝ e2 y-inner ℝ e2 x*inner ℝ e1 y):=by
 obtain ⟨n,hn0,hna,-⟩:=DK a a
 set e:=‖n‖⁻¹•n with he_def
 have hnpos:0<‖n‖:=norm_pos_iff.2 hn0
 have hE:inner ℝ e e=1:=by
  rw [real_inner_self_eq_norm_sq,he_def,norm_smul,norm_inv,norm_norm,
   inv_mul_cancel₀ hnpos.ne'];norm_num
 have hP:inner ℝ a e=0:=by
  rw [he_def,inner_smul_right,real_inner_comm,hna,mul_zero]
 have hA:inner ℝ a a=1:=by rw [real_inner_self_eq_norm_sq,ha];norm_num
 have hP':inner ℝ e a=0:=by rw [real_inner_comm];exact hP
 rw [Ek] at hE hP hA
 refine ⟨e,BZ a e,hP',Eh a e,fun x=>?_,fun x y=>?_⟩
 ·ext k
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Ek]
  fin_cases k
  ·simp only [Fin.zero_eta,Bf,Bb,
    Bd]
   linear_combination (-(x 0)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 0)*hA+
    (-(x 0)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 0)*hE+
    (x 0*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 0-(a 0*x 0+a 1*x 1+a 2*x 2)*e 0)*hP
  ·simp only [Fin.mk_one,Bf,Bb,
    Bd]
   linear_combination (-(x 1)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 1)*hA+
    (-(x 1)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 1)*hE+
    (x 1*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 1-(a 0*x 0+a 1*x 1+a 2*x 2)*e 1)*hP
  ·simp only [Fin.reduceFinMk,Bf,Bb,
    Bd]
   linear_combination (-(x 2)*(e 0*e 0+e 1*e 1+e 2*e 2)+(e 0*x 0+e 1*x 1+e 2*x 2)*e 2)*hA+
    (-(x 2)+(a 0*x 0+a 1*x 1+a 2*x 2)*a 2)*hE+
    (x 2*(a 0*e 0+a 1*e 1+a 2*e 2)-(e 0*x 0+e 1*x 1+e 2*x 2)*a 2-(a 0*x 0+a 1*x 1+a 2*x 2)*e 2)*hP
 ·simp only [Ek,Bf,Bb,Bd,JZ]
  linear_combination (norm:=skip) (-(JZ a x y))*hE+(JZ e x y)*hP
  simp only [JZ];ring
def HA (e1 e2 x:Aa):ℂ:=⟨inner ℝ e1 x,inner ℝ e2 x⟩
section Frame
variable {a e1 e2:Aa}
 (hC:∀x:Aa,x=inner ℝ a x•a+inner ℝ e1 x•e1+inner ℝ e2 x•e2)
 (hV:∀x y:Aa,JZ a x y=inner ℝ e1 x*inner ℝ e2 y-inner ℝ e2 x*inner ℝ e1 y)
include hC in
lemma EE (x y:Aa):inner ℝ x y=
  inner ℝ a x*inner ℝ a y+inner ℝ e1 x*inner ℝ e1 y+inner ℝ e2 x*inner ℝ e2 y:=by
 conv_lhs=>rw [hC x]
 simp only [inner_add_left,inner_smul_left,RCLike.conj_to_real]
include hC in
lemma HC (x:Aa):‖HA e1 e2 x‖^2=‖x‖^2-inner ℝ a x^2:=by
 rw [Complex.sq_norm,Complex.normSq_apply,←real_inner_self_eq_norm_sq,EE hC x x]
 simp only [HA]
 ring
include hC in
lemma HB {x:Aa} (hx:‖x‖=1):
  ‖HA e1 e2 x‖= √(1-inner ℝ a x^2):=by
 have :=HC hC x
 rw [hx,one_pow] at this
 rw [←this,Real.sqrt_sq (norm_nonneg _)]
lemma HG (x:Aa):
  ‖HA e1 e2 x‖*Real.cos (Complex.arg (HA e1 e2 x))=inner ℝ e1 x∧
   ‖HA e1 e2 x‖*Real.sin (Complex.arg (HA e1 e2 x))=inner ℝ e2 x:=
 ⟨Complex.norm_mul_cos_arg _,Complex.norm_mul_sin_arg _⟩
include hV in
lemma IP (x y:Aa):
  Real.sin (Complex.arg (HA e1 e2 y)-Complex.arg (HA e1 e2 x))*
   (‖HA e1 e2 x‖*‖HA e1 e2 y‖)=JZ a x y:=by
 obtain ⟨h1,h2⟩:=HG (e1:=e1) (e2:=e2) x
 obtain ⟨h3,h4⟩:=HG (e1:=e1) (e2:=e2) y
 rw [hV,←h1,←h2,←h3,←h4,Real.sin_sub]
 ring
include hC in
lemma BL (x y:Aa):
  Real.cos (Complex.arg (HA e1 e2 y)-Complex.arg (HA e1 e2 x))*
   (‖HA e1 e2 x‖*‖HA e1 e2 y‖)=inner ℝ x y-inner ℝ a x*inner ℝ a y:=by
 obtain ⟨h1,h2⟩:=HG (e1:=e1) (e2:=e2) x
 obtain ⟨h3,h4⟩:=HG (e1:=e1) (e2:=e2) y
 rw [EE hC x y,←h1,←h2,←h3,←h4,Real.cos_sub]
 ring
include hC in
lemma ED {v w:Aa} (h0:inner ℝ a v=inner ℝ a w) (h1:inner ℝ e1 v=inner ℝ e1 w)
  (h2:inner ℝ e2 v=inner ℝ e2 w):v=w:=by
 rw [hC v,hC w,h0,h1,h2]
end Frame
end
end FacetFrame
section CircleOrder
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
lemma DR {ι:Type*} {N:Finset ι} (hN:N.Nonempty) (φ:ι→ℝ)
  (hinj:Set.InjOn φ N):
  ∃e:ℕ→ι,(∀ m<N.card,e m∈N)∧
   (∀ m<N.card,∀m'<N.card,m< m'→φ (e m)<φ (e m'))∧
   (∀ j∈N,∃m<N.card,e m=j):=by
 set s:=N.image φ with hs_def
 have hs:s.card=N.card:=Finset.card_image_of_injOn hinj
 set f:=s.orderEmbOfFin hs
 have hmem:∀m:Fin N.card,∃j∈N,φ j=f m:=fun m=>
  Finset.mem_image.1 (Finset.orderEmbOfFin_mem s hs m)
 choose g hgN hgφ using hmem
 have hpos:0<N.card:=Finset.card_pos.2 hN
 refine ⟨fun m=>if h:m<N.card then g ⟨m,h⟩ else g ⟨0,hpos⟩,?_,?_,?_⟩
 ·intro m hm
  simp only [hm,dif_pos]
  exact hgN _
 ·intro m hm m' hm' hlt
  simp only [hm,hm',dif_pos,hgφ]
  exact f.strictMono (Fin.mk_lt_mk.2 hlt)
 ·intro j hj
  have :φ j∈Set.range f:=by
   rw [Finset.range_orderEmbOfFin]
   exact Finset.mem_image_of_mem φ hj
  obtain ⟨m,hm⟩:=this
  refine ⟨m,m.2,?_⟩
  simp only [m.2,dif_pos,Fin.eta]
  exact hinj (hgN m) hj (by rw [hgφ,hm])
lemma IS {x:ℝ} (h2:x≤2*π) (hs:0<Real.sin x):
  x<π:=by
 by_contra hc
 push_neg at hc
 have :=Real.sin_nonpos_of_nonpos_of_neg_pi_le (x:=x-2*π) (by linarith) (by linarith)
 rw [Real.sin_sub_two_pi] at this
 linarith
lemma IQ {x:ℝ} (h0:x<0) (hs:0<Real.sin x):
  x< -π:=by
 have :=IS (x:=x+2*π) (by linarith)
  (by rwa [Real.sin_add_two_pi])
 linarith
lemma IT {x:ℝ} (h1:x< -π) (h2:-(2*π)<x):0<Real.sin x:=by
 rw [←Real.sin_add_two_pi]
 exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
lemma B2 {ι:Type*} {N:Finset ι} (hN:N.Nonempty) (φ:ι→ℝ)
  (hφ:∀j∈N,-π<φ j∧φ j≤π) (hinj:Set.InjOn φ N)
  (hnext:∀j∈N,∃b∈N,0<Real.sin (φ b-φ j)∧
    ∀l∈N,¬(0<Real.sin (φ l-φ j)∧0<Real.sin (φ b-φ l))):
  ∃(k:ℕ) (e:ℕ→ι) (θ:ℕ→ℝ),Ah k θ∧(∀ m<k,e m∈N)∧
   (∀ m<k,∀m'<k,e m=e m'→m=m')∧(∀ j∈N,∃m<k,e m=j)∧
   (∀ m<k,∃n:ℤ,θ m=φ (e ((m+1) % k))-φ (e m)+n*(2*π))∧
   (∀ m<k,∀b∈N,0<Real.sin (φ b-φ (e m))→
     (∀ l∈N,¬(0<Real.sin (φ l-φ (e m))∧0<Real.sin (φ b-φ l)))→
       b=e ((m+1) % k))∧
   (∀ ψ:ℝ,-π<ψ→ψ≤π→∃m<k,∃t:ℝ,0≤t∧t≤θ m∧
     ∃n:ℤ,ψ=φ (e m)+t+n*(2*π)):=by
 obtain ⟨e,heN,hmono,hsurj⟩:=DR hN φ hinj
 set k:=N.card with hk_def
 have hkpos:0<k:=Finset.card_pos.2 hN
 set F:ℕ→ℝ:=fun m=>φ (e m) with hF
 have hFr:∀m<k,-π<F m∧F m≤π:=fun m hm=>hφ _ (heN m hm)
 have hFle:∀m<k,∀m'<k,m≤ m'→F m≤F m':=by
  intro m hm m' hm' hle
  rcases hle.lt_or_eq with h | h
  ·exact (hmono m hm m' hm' h).le
  ·rw [h]
 have heinj:∀m<k,∀m'<k,e m=e m'→m=m':=by
  intro m hm m' hm' he
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  ·have :=hmono m hm m' hm' h;rw [he] at this;exact lt_irrefl _ this
  ·have :=hmono m' hm' m hm h;rw [he] at this;exact lt_irrefl _ this
 have hsucc_lt:∀m<k,(m+1) % k<k:=fun m _=>Nat.mod_lt _ hkpos
 have key:∀m<k,∀b∈N,0<Real.sin (φ b-φ (e m))→
   (∀ l∈N,¬(0<Real.sin (φ l-φ (e m))∧0<Real.sin (φ b-φ l)))→
     b=e ((m+1) % k):=by
  intro m hm b hb hsb hnone
  obtain ⟨m',hm',rfl⟩:=hsurj b hb
  have hmm':m'≠m:=by
   rintro rfl;simp at hsb
  by_contra hne
  have hm'n:m'≠(m+1) % k:=fun h=>hne (by rw [h])
  apply hnone (e ((m+1) % k)) (heN _ (hsucc_lt m hm))
  have hb1:=hFr m' hm'
  have hj1:=hFr m hm
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·rw [Nat.mod_eq_of_lt hlt] at hm'n⊢
   have hn1:=hFr (m+1) hlt
   have hjn:F m<F (m+1):=hmono m hm (m+1) hlt (by omega)
   rcases Nat.lt_or_gt_of_ne hm'n with h1 | h1
   ·
    have h2:m'< m:=by omega
    have hbj:F m'<F m:=hmono m' hm' m hm h2
    have hd:=IQ (x:=F m'-F m) (by linarith) hsb
    refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
     IT (by linarith) (by linarith)⟩
   ·have hnb:F (m+1)<F m':=hmono (m+1) hlt m' hm' h1
    have hd:=IS (x:=F m'-F m) (by linarith) hsb
    exact ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith),
     Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
  ·have hmk:m+1=k:=by omega
   rw [hmk,Nat.mod_self] at hm'n⊢
   have h0:=hFr 0 hkpos
   have h2:0< m':=Nat.pos_of_ne_zero hm'n
   have h3:m'< m:=by omega
   have hnb:F 0<F m':=hmono 0 hkpos m' hm' h2
   have hbj:F m'<F m:=hmono m' hm' m hm h3
   have hd:=IQ (x:=F m'-F m) (by linarith) hsb
   exact ⟨IT (by linarith) (by linarith),
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)⟩
 set θ:ℕ→ℝ:=fun m=>if m+1<k then F (m+1)-F m else F 0-F m+2*π with hθ
 have hθcong:∀m<k,∃n:ℤ,θ m=φ (e ((m+1) % k))-φ (e m)+n*(2*π):=by
  intro m hm
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·refine ⟨0,?_⟩
   simp only [hθ,hlt,if_true,Nat.mod_eq_of_lt hlt,hF];simp
  ·refine ⟨1,?_⟩
   have hmk:m+1=k:=by omega
   simp only [hθ,hmk,Nat.mod_self,hF];simp
 have hθsin:∀m<k,0<Real.sin (θ m):=by
  intro m hm
  obtain ⟨b,hb,hsb,hnone⟩:=hnext (e m) (heN m hm)
  have hbe:=key m hm b hb hsb hnone
  obtain ⟨n,hn⟩:=hθcong m hm
  rw [hn,←hbe,Real.sin_add_int_mul_two_pi]
  exact hsb
 have hθpos:∀m<k,0<θ m∧θ m≤2*π:=by
  intro m hm
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·have :=hmono m hm (m+1) hlt (by omega)
   have h1:=hFr m hm
   have h2:=hFr (m+1) hlt
   simp only [hθ,hlt,if_true]
   constructor<;>linarith
  ·have :=hFle 0 hkpos m hm (Nat.zero_le _)
   have h1:=hFr m hm
   have h2:=hFr 0 hkpos
   simp only [hθ,show ¬(m+1<k) by omega,if_false]
   constructor<;>linarith
 have hθlt:∀m<k,θ m<π:=fun m hm=>
  IS (hθpos m hm).2 (hθsin m hm)
 have hsum:∑m∈range k,θ m=2*π:=by
  obtain ⟨k',hk'⟩:∃k',k=k'+1:=⟨k-1,by omega⟩
  rw [hk',Finset.sum_range_succ]
  have h1:∑m∈range k',θ m=∑m∈range k',(F (m+1)-F m):=by
   refine Finset.sum_congr rfl fun m hm=>?_
   have :m+1<k:=by rw [hk'];simp at hm;omega
   simp only [hθ,this,if_true]
  rw [h1,Finset.sum_range_sub]
  simp only [hθ,show ¬(k'+1<k) by omega,if_false]
  ring
 have hk3:3≤k:=by
  by_contra hc
  push_neg at hc
  have :∑m∈range k,θ m<∑m∈range k,π:=
   Finset.sum_lt_sum_of_nonempty (by simp;omega) fun m hm=>hθlt m (Finset.mem_range.1 hm)
  rw [hsum,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at this
  have hk2:(k:ℝ)≤2:=by exact_mod_cast (by omega:k≤2)
  nlinarith [Real.pi_pos]
 refine ⟨k,e,θ,⟨hk3,fun m hm=>(hθpos m hm).1,hθlt,hsum⟩,heN,heinj,hsurj,hθcong,key,
  ?_⟩
 intro ψ hψ1 hψ2
 have h0:=hFr 0 hkpos
 by_cases hψ0:ψ<F 0
 ·refine ⟨k-1,by omega,ψ+2*π-F (k-1),?_,?_,-1,by push_cast;ring⟩
  ·have :=hFr (k-1) (by omega);linarith
  ·simp only [hθ,show ¬(k-1+1<k) by omega,if_false]
   linarith
 ·push_neg at hψ0
  set A:=(range k).filter (fun m=>F m≤ψ) with hA
  have hAne:A.Nonempty:=⟨0,by simp [hA,hkpos,hψ0]⟩
  set m:=A.max' hAne with hm_def
  have hmA:m∈A:=A.max'_mem hAne
  simp only [hA,Finset.mem_filter,Finset.mem_range] at hmA
  refine ⟨m,hmA.1,ψ-F m,by linarith [hmA.2],?_,0,by push_cast;ring⟩
  rcases Nat.lt_or_ge (m+1) k with hlt | hge
  ·simp only [hθ,hlt,if_true]
   have :¬(F (m+1)≤ψ):=by
    intro h
    have :m+1∈A:=by simp [hA,hlt,h]
    have :=A.le_max' _ this
    omega
   push_neg at this
   linarith
  ·simp only [hθ,show ¬(m+1<k) by omega,if_false]
   linarith
end
end CircleOrder
section FanLink
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*} {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)}
lemma Jk (a c:Aa):JZ a a c=0:=by unfold JZ;ring
lemma Jm (a b:Aa):JZ a b b=0:=by unfold JZ;ring
lemma Jl (a b:Aa):JZ a b a=0:=by unfold JZ;ring
lemma AM.F0 (hfan:AM S u T)
  (hu:∀i∈S,‖u i‖=1) {i j:ι} (hij:A4 T i j):inner ℝ (u i) (u j)^2<1:=by
 obtain ⟨hne,τ,hτ,hiτ,hjτ⟩:=hij
 exact hfan.Ez hu hτ hiτ hjτ hne
lemma GU {a b c:Aa} (h:0<JZ a b c):a≠b∧a≠c∧b≠c:=by
 refine ⟨?_,?_,?_⟩<;>rintro rfl
 ·rw [Jk] at h;exact lt_irrefl _ h
 ·rw [Jl] at h;exact lt_irrefl _ h
 ·rw [Jm] at h;exact lt_irrefl _ h
lemma GS {i j b:ι} (h:0<JZ (u i) (u j) (u b)):i≠j∧i≠b∧j≠b:=by
 obtain ⟨h1,h2,h3⟩:=GU h
 exact ⟨fun e=>h1 (by rw [e]),fun e=>h2 (by rw [e]),fun e=>h3 (by rw [e])⟩
lemma AM.exists_next (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1)
  {i j:ι} (hij:A4 T i j):
  ∃b,({i,j,b}:Finset ι)∈T∧0<JZ (u i) (u j) (u b):=by
 have hc:=hfan.F0 hu hij
 obtain ⟨hne,τ,hτ,hiτ,hjτ⟩:=hij
 have hi:=hfan.subset τ hτ hiτ
 have hj:=hfan.subset τ hτ hjτ
 set n:=-BZ (u i) (u j) with hn_def
 have hn:n≠0:=by
  intro h0
  have h1:BZ (u i) (u j)=0:=neg_eq_zero.1 h0
  have h2:=Gm (u i) (u j)
  rw [h1,hu i hi,hu j hj,norm_zero] at h2
  nlinarith
 have hni:inner ℝ (u i) n=0:=by
  rw [hn_def,inner_neg_right,real_inner_comm,Eh,neg_zero]
 have hnj:inner ℝ (u j) n=0:=by
  rw [hn_def,inner_neg_right,real_inner_comm,Ei,neg_zero]
 obtain ⟨τ',hτ',hiτ',hjτ',b,hbτ',hb⟩:=
  hfan.D3 hτ hiτ hjτ hne hn hni hnj
 have hv:0<JZ (u i) (u j) (u b):=by
  rw [hn_def,inner_neg_right,real_inner_comm,Ef] at hb
  linarith
 obtain ⟨-,hbi,hbj⟩:=GS hv
 obtain ⟨a,hai,haj,rfl⟩:=hfan.DT hτ' hiτ' hjτ' hne
 have hba:b=a:=by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hbτ'
  rcases hbτ' with h | h | h
  ·exact absurd h.symm hbi
  ·exact absurd h.symm hbj
  ·exact h
 subst hba
 exact ⟨b,hτ',hv⟩
lemma AM.Gf (hfan:AM S u T) {i j b l:ι}
  (hτ:({i,j,b}:Finset ι)∈T) (hv:0<JZ (u i) (u j) (u b)) (hl:A4 T i l)
  (h1:0<JZ (u i) (u j) (u l)) (h2:0<JZ (u i) (u l) (u b)):False:=by
 obtain ⟨hij,hib,hjb⟩:=GS hv
 set D:=JZ (u i) (u j) (u b)
 set V':=JZ (u l) (u j) (u b)
 set ε:=D /(2*(|V'| +1)) with hε_def
 have hε:0<ε:=by positivity
 have hεV:ε* |V'| ≤D /2:=by
  rw [hε_def,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [abs_nonneg V']
 set z:=(1:ℝ)•u i+ε•u l with hz_def
 have hz:z∈F1 u {i,j,b}:=by
  rw [GG hij hib hjb hv.ne']
  refine ⟨div_pos ?_ hv,div_pos ?_ hv,div_pos ?_ hv⟩
  ·rw [hz_def,Ja]
   have :=neg_abs_le V'
   nlinarith
  ·rw [hz_def,Jb,Jk]
   nlinarith
  ·rw [hz_def,Jc,Jl]
   nlinarith
 exact hfan.Gs hτ hz hl (GA hl.1 zero_le_one hε.le)
theorem AM.DG (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1)
  (hused:∀i∈S,∃τ∈T,i∈τ) {i:ι} (hi:i∈S):
  ∃(k:ℕ) (e:ℕ→ι) (θ:ℕ→ℝ),Ah k θ∧
   (∀ m<k,e m∈S.erase i)∧
   (∀ m<k,∀m'<k,e m=e m'→m=m')∧
   (∀ m<k,inner ℝ (u i) (u (e m))^2<1)∧
   (∀ m<k,Real.sin (θ m)*(√(1-inner ℝ (u i) (u (e m))^2)*
     √(1-inner ℝ (u i) (u (e ((m+1) % k)))^2))=
       JZ (u i) (u (e m)) (u (e ((m+1) % k))))∧
   (∀ m<k,Real.cos (θ m)*(√(1-inner ℝ (u i) (u (e m))^2)*
     √(1-inner ℝ (u i) (u (e ((m+1) % k)))^2))=
       inner ℝ (u (e m)) (u (e ((m+1) % k)))-
        inner ℝ (u i) (u (e m))*inner ℝ (u i) (u (e ((m+1) % k))))∧
   (∀ m<k,({i,e m,e ((m+1) % k)}:Finset ι)∈T)∧
   (∀ m<k,0<JZ (u i) (u (e m)) (u (e ((m+1) % k))))∧
   (∀ j b,({i,j,b}:Finset ι)∈T→0<JZ (u i) (u j) (u b)→
     ∃m<k,e m=j∧e ((m+1) % k)=b)∧
   (∀ x:Aa,∃m<k,∃γ α β:ℝ,0≤α∧0≤β∧
     x=γ•u i+α•u (e m)+β•u (e ((m+1) % k))):=by
 obtain ⟨e1,e2,he1a,he2a,hC,hV⟩:=DA (hu i hi)
 have haa:inner ℝ (u i) (u i)=1:=by
  rw [real_inner_self_eq_norm_sq,hu i hi];norm_num
 set N:=S.filter (fun j=>A4 T i j) with hN_def
 have hmemN:∀{j},j∈N↔j∈S∧A4 T i j:=by intro j;simp [hN_def]
 set z:ι→ℂ:=fun j=>HA e1 e2 (u j) with hz_def
 set φ:ι→ℝ:=fun j=>Complex.arg (z j) with hφ_def
 have hnd:∀j∈N,inner ℝ (u i) (u j)^2<1:=fun j hj=>
  hfan.F0 hu (hmemN.1 hj).2
 have hznorm:∀j∈N,‖z j‖= √(1-inner ℝ (u i) (u j)^2):=fun j hj=>
  HB hC (hu j (hmemN.1 hj).1)
 have hzpos:∀j∈N,0<‖z j‖:=fun j hj=>by
  rw [hznorm j hj];exact Real.sqrt_pos.2 (by linarith [hnd j hj])
 have hsinv:∀j l,Real.sin (φ l-φ j)*(‖z j‖*‖z l‖)=JZ (u i) (u j) (u l):=
  fun j l=>IP hV (u j) (u l)
 have hcosv:∀j l,Real.cos (φ l-φ j)*(‖z j‖*‖z l‖)=
   inner ℝ (u j) (u l)-inner ℝ (u i) (u j)*inner ℝ (u i) (u l):=
  fun j l=>BL hC (u j) (u l)
 have hsign:∀j∈N,∀l∈N,(0<Real.sin (φ l-φ j)↔0<JZ (u i) (u j) (u l)):=by
  intro j hj l hl
  rw [←hsinv j l]
  have :=mul_pos (hzpos j hj) (hzpos l hl)
  exact (mul_pos_iff_of_pos_right this).symm
 have hNne:N.Nonempty:=by
  obtain ⟨τ,hτ,hiτ⟩:=hused i hi
  obtain ⟨p,q,hpi,-,-,rfl⟩:=hfan.DU hτ hiτ
  exact ⟨p,hmemN.2 ⟨hfan.subset _ hτ (by simp),hpi.symm,_,hτ,by simp,by simp⟩⟩
 have hφr:∀j∈N,-π<φ j∧φ j≤π:=fun j _=>
  ⟨Complex.neg_pi_lt_arg _,Complex.arg_le_pi _⟩
 have hinj:Set.InjOn φ N:=by
  intro j hj l hl hφeq
  by_contra hjl
  have hjN:=hmemN.1 hj
  have hlN:=hmemN.1 hl
  set r:=‖z l‖/‖z j‖ with hr_def
  have hr:0< r:=div_pos (hzpos l hl) (hzpos j hj)
  obtain ⟨hj1,hj2⟩:=HG (e1:=e1) (e2:=e2) (u j)
  obtain ⟨hl1,hl2⟩:=HG (e1:=e1) (e2:=e2) (u l)
  have hφeq':Complex.arg (HA e1 e2 (u l))=Complex.arg (HA e1 e2 (u j)):=
   hφeq.symm
  have hzj:‖HA e1 e2 (u j)‖≠0:=(hzpos j hj).ne'
  have hre:inner ℝ e1 (u l)=r*inner ℝ e1 (u j):=by
   rw [←hj1,←hl1,hφeq'];simp only [hr_def,hz_def];field_simp
  have him:inner ℝ e2 (u l)=r*inner ℝ e2 (u j):=by
   rw [←hj2,←hl2,hφeq'];simp only [hr_def,hz_def];field_simp
  set γ:=inner ℝ (u i) (u l)-r*inner ℝ (u i) (u j) with hγ
  have hlin:u l=γ•u i+r•u j:=by
   apply ED hC
   ·simp only [inner_add_right,inner_smul_right,haa,hγ];ring
   ·simp only [inner_add_right,inner_smul_right,he1a,hre];ring
   ·simp only [inner_add_right,inner_smul_right,he2a,him];ring
  obtain ⟨hij,τ,hτ,hiτ,hjτ⟩:=hjN.2
  obtain ⟨hil,σ,hσ,hiσ,hlσ⟩:=hlN.2
  by_cases hγ0:0≤γ
  ·apply hfan.I3 ⟨σ,hσ,hlσ⟩ hτ (B:={i,j})
    (by intro x hx;simp at hx;rcases hx with rfl | rfl<;>assumption)
    (by simp;exact ⟨hil.symm,Ne.symm hjl⟩)
   rw [hlin]
   exact GA hij hγ0 hr.le
  ·push_neg at hγ0
   apply hfan.I3 ⟨τ,hτ,hjτ⟩ hσ (B:={i,l})
    (by intro x hx;simp at hx;rcases hx with rfl | rfl<;>assumption)
    (by simp;exact ⟨hij.symm,hjl⟩)
   have :u j=(-γ/r)•u i+(1/r)•u l:=by
    rw [hlin,smul_add,smul_smul,smul_smul,←add_assoc,←add_smul]
    field_simp
    simp
   rw [this]
   exact GA hil (div_nonneg (by linarith) hr.le) (by positivity)
 have hbN:∀{j b},({i,j,b}:Finset ι)∈T→0<JZ (u i) (u j) (u b)→j∈N∧b∈N:=by
  intro j b hT hv
  obtain ⟨hij,hib,-⟩:=GS hv
  exact ⟨hmemN.2 ⟨hfan.subset _ hT (by simp),hij,_,hT,by simp,by simp⟩,
   hmemN.2 ⟨hfan.subset _ hT (by simp),hib,_,hT,by simp,by simp⟩⟩
 have hnone:∀{j b},({i,j,b}:Finset ι)∈T→0<JZ (u i) (u j) (u b)→
   ∀l∈N,¬(0<Real.sin (φ l-φ j)∧0<Real.sin (φ b-φ l)):=by
  intro j b hT hv l hl ⟨h1,h2⟩
  obtain ⟨hjN,hbN'⟩:=hbN hT hv
  exact hfan.Gf hT hv (hmemN.1 hl).2 ((hsign j hjN l hl).1 h1)
   ((hsign l hl b hbN').1 h2)
 have hnext':∀j∈N,∃b∈N,0<Real.sin (φ b-φ j)∧
   ∀l∈N,¬(0<Real.sin (φ l-φ j)∧0<Real.sin (φ b-φ l)):=by
  intro j hj
  obtain ⟨b,hbT,hbv⟩:=hfan.exists_next hu (hmemN.1 hj).2
  have hb:=(hbN hbT hbv).2
  exact ⟨b,hb,(hsign j hj b hb).2 hbv,hnone hbT hbv⟩
 obtain ⟨k,e,θ,hval,heN,heinj,hsurj,hcong,hkey,hsector⟩:=
  B2 hNne φ hφr hinj hnext'
 have hkpos:0<k:=by have :=hval.three_le;omega
 have hmodN:∀m<k,e ((m+1) % k)∈N:=fun m _=>heN _ (Nat.mod_lt _ hkpos)
 have hsucc:∀m<k,({i,e m,e ((m+1) % k)}:Finset ι)∈T∧
   0<JZ (u i) (u (e m)) (u (e ((m+1) % k))):=by
  intro m hm
  have hj:=heN m hm
  obtain ⟨b,hbT,hbv⟩:=hfan.exists_next hu (hmemN.1 hj).2
  have hb:=(hbN hbT hbv).2
  have :=hkey m hm b hb ((hsign _ hj b hb).2 hbv) (hnone hbT hbv)
  rw [←this]
  exact ⟨hbT,hbv⟩
 refine ⟨k,e,θ,hval,?_,heinj,fun m hm=>hnd _ (heN m hm),?_,?_,
  fun m hm=>(hsucc m hm).1,fun m hm=>(hsucc m hm).2,?_,?_⟩
 ·intro m hm
  obtain ⟨h1,h2⟩:=hmemN.1 (heN m hm)
  exact Finset.mem_erase.2 ⟨h2.1.symm,h1⟩
 ·intro m hm
  obtain ⟨n,hn⟩:=hcong m hm
  rw [hn,Real.sin_add_int_mul_two_pi,←hznorm _ (heN m hm),←hznorm _ (hmodN m hm)]
  exact hsinv _ _
 ·intro m hm
  obtain ⟨n,hn⟩:=hcong m hm
  rw [hn,Real.cos_add_int_mul_two_pi,←hznorm _ (heN m hm),←hznorm _ (hmodN m hm)]
  exact hcosv _ _
 ·intro j b hT hv
  obtain ⟨hjN,hbN'⟩:=hbN hT hv
  obtain ⟨m,hm,rfl⟩:=hsurj j hjN
  exact ⟨m,hm,rfl,(hkey m hm b hbN' ((hsign _ hjN _ hbN').2 hv) (hnone hT hv)).symm⟩
 ·intro x
  by_cases hx0:HA e1 e2 x=0
  ·refine ⟨0,hkpos,inner ℝ (u i) x,0,0,le_refl _,le_refl _,?_⟩
   have h1:inner ℝ e1 x=0:=by
    have :=congrArg Complex.re hx0;simpa [HA] using this
   have h2:inner ℝ e2 x=0:=by
    have :=congrArg Complex.im hx0;simpa [HA] using this
   apply ED hC
   ·simp only [inner_add_right,inner_smul_right,haa];ring
   ·simp only [inner_add_right,inner_smul_right,he1a,h1];ring
   ·simp only [inner_add_right,inner_smul_right,he2a,h2];ring
  ·set ψ:=Complex.arg (HA e1 e2 x) with hψ_def
   obtain ⟨m,hm,t,ht0,htθ,n,hψ⟩:=
    hsector ψ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
   have hja:=heN m hm
   have hjb:=hmodN m hm
   obtain ⟨n',hn'⟩:=hcong m hm
   have hθ0:=hval.pos m hm
   have hθπ:=hval.lt_pi m hm
   have hθs:0<Real.sin (θ m):=Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
   have hst:0≤Real.sin t:=Real.sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith)
   have hsθt:0≤Real.sin (θ m-t):=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
   have hza:=hzpos _ hja
   have hzb:=hzpos _ hjb
   set W:=‖HA e1 e2 x‖ with hW
   have hW0:0≤W:=norm_nonneg _
   set α:=W*Real.sin (θ m-t)/(Real.sin (θ m)*‖z (e m)‖) with hα
   set β:=W*Real.sin t/(Real.sin (θ m)*‖z (e ((m+1) % k))‖) with hβ
   refine ⟨m,hm,inner ℝ (u i) x-α*inner ℝ (u i) (u (e m))-
    β*inner ℝ (u i) (u (e ((m+1) % k))),α,β,by positivity,by positivity,?_⟩
   obtain ⟨hx1,hx2⟩:=HG (e1:=e1) (e2:=e2) x
   obtain ⟨ha1,ha2⟩:=HG (e1:=e1) (e2:=e2) (u (e m))
   obtain ⟨hb1,hb2⟩:=HG (e1:=e1) (e2:=e2) (u (e ((m+1) % k)))
   have hψ':ψ=(φ (e m)+t)+n*(2*π):=by rw [hψ]
   have hφb:φ (e ((m+1) % k))=(φ (e m)+θ m)+((-n':ℤ):ℝ)*(2*π):=by
    rw [hn'];push_cast;ring
   have hcψ:Real.cos ψ=Real.cos (φ (e m)+t):=by
    rw [hψ',Real.cos_add_int_mul_two_pi]
   have hsψ:Real.sin ψ=Real.sin (φ (e m)+t):=by
    rw [hψ',Real.sin_add_int_mul_two_pi]
   have hcb:Real.cos (φ (e ((m+1) % k)))=Real.cos (φ (e m)+θ m):=by
    rw [hφb,Real.cos_add_int_mul_two_pi]
   have hsb:Real.sin (φ (e ((m+1) % k)))=Real.sin (φ (e m)+θ m):=by
    rw [hφb,Real.sin_add_int_mul_two_pi]
   apply ED hC
   ·simp only [inner_add_right,inner_smul_right,haa];ring
   ·simp only [inner_add_right,inner_smul_right,he1a]
    rw [←hx1,←ha1,←hb1]
    simp only [hφ_def,hz_def] at hcb
    rw [hcψ,hcb,hα,hβ]
    field_simp
    rw [Real.cos_add,Real.cos_add,Real.sin_sub]
    ring
   ·simp only [inner_add_right,inner_smul_right,he2a]
    rw [←hx2,←ha2,←hb2]
    simp only [hφ_def,hz_def] at hsb
    rw [hsψ,hsb,hα,hβ]
    field_simp
    rw [Real.sin_add,Real.sin_add,Real.sin_sub]
    ring
lemma JA {P:Finset (ι×ι×ι)} (key:ι→ℕ)
  (hrot:∀t∈P,(t.2.1,t.2.2,t.1)∈P)
  (hdist:∀t∈P,key t.1≠key t.2.1∧key t.1≠key t.2.2∧key t.2.1≠key t.2.2)
  (F:ι→ι→ι→ℝ):
  ∑t∈P,F t.1 t.2.1 t.2.2=
   ∑t∈P.filter (fun t=>key t.1<key t.2.1∧key t.1<key t.2.2),
    (F t.1 t.2.1 t.2.2+F t.2.1 t.2.2 t.1+F t.2.2 t.1 t.2.1):=by
 set Q:=P.filter (fun t=>key t.1<key t.2.1∧key t.1<key t.2.2) with hQ
 set B:=P.filter (fun t=>key t.2.2<key t.1∧key t.2.2<key t.2.1) with hB
 set C:=P.filter (fun t=>key t.2.1<key t.1∧key t.2.1<key t.2.2) with hC
 have hrot2:∀t∈P,(t.2.2,t.1,t.2.1)∈P:=fun t ht=>hrot _ (hrot t ht)
 have hB':(P.filter (fun t=>¬(key t.1<key t.2.1∧key t.1<key t.2.2))).filter
   (fun t=>key t.2.2<key t.1∧key t.2.2<key t.2.1)=B:=by
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun t ht=>?_
  constructor
  ·exact fun h=>h.2
  ·intro h;exact ⟨fun h'=>by omega,h⟩
 have hC':(P.filter (fun t=>¬(key t.1<key t.2.1∧key t.1<key t.2.2))).filter
   (fun t=>¬(key t.2.2<key t.1∧key t.2.2<key t.2.1))=C:=by
  rw [Finset.filter_filter]
  refine Finset.filter_congr fun t ht=>?_
  obtain ⟨h1,h2,h3⟩:=hdist t ht
  constructor
  ·intro ⟨ha,hb⟩;omega
  ·intro h;omega
 have hsplit:∑t∈P,F t.1 t.2.1 t.2.2=
   ∑t∈Q,F t.1 t.2.1 t.2.2+∑t∈B,F t.1 t.2.1 t.2.2+∑t∈C,F t.1 t.2.1 t.2.2:=by
  rw [←Finset.sum_filter_add_sum_filter_not P
   (fun t=>key t.1<key t.2.1∧key t.1<key t.2.2),
   ←Finset.sum_filter_add_sum_filter_not
   (P.filter (fun t=>¬(key t.1<key t.2.1∧key t.1<key t.2.2)))
   (fun t=>key t.2.2<key t.1∧key t.2.2<key t.2.1),hB',hC',add_assoc]
 have hBQ:∑t∈B,F t.1 t.2.1 t.2.2=∑t∈Q,F t.2.1 t.2.2 t.1:=by
  symm
  refine Finset.sum_nbij' (fun t=>(t.2.1,t.2.2,t.1)) (fun t=>(t.2.2,t.1,t.2.1))
   ?_ ?_ ?_ ?_ ?_
  ·intro t ht
   simp only [hQ,hB,Finset.mem_filter] at ht⊢
   exact ⟨hrot t ht.1,ht.2⟩
  ·intro t ht
   simp only [hQ,hB,Finset.mem_filter] at ht⊢
   exact ⟨hrot2 t ht.1,ht.2⟩
  ·intro t _;rfl
  ·intro t _;rfl
  ·intro t _;rfl
 have hCQ:∑t∈C,F t.1 t.2.1 t.2.2=∑t∈Q,F t.2.2 t.1 t.2.1:=by
  symm
  refine Finset.sum_nbij' (fun t=>(t.2.2,t.1,t.2.1)) (fun t=>(t.2.1,t.2.2,t.1))
   ?_ ?_ ?_ ?_ ?_
  ·intro t ht
   simp only [hQ,hC,Finset.mem_filter] at ht⊢
   exact ⟨hrot2 t ht.1,ht.2.2,ht.2.1⟩
  ·intro t ht
   simp only [hQ,hC,Finset.mem_filter] at ht⊢
   exact ⟨hrot t ht.1,ht.2.2,ht.2.1⟩
  ·intro t _;rfl
  ·intro t _;rfl
  ·intro t _;rfl
 rw [hsplit,hBQ,hCQ,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
theorem AM.DH (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1)
  (hused:∀i∈S,∃τ∈T,i∈τ):
  ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T':Finset (ι×ι×ι)),
   (∀ i∈S,Ah (k i) (θ i))∧AN S u k nbr θ T'∧
   (∀ i∈S,∀m<k i,nbr i m∈S.erase i)∧
   (∀ i∈S,∀m<k i,∀m'<k i,nbr i m=nbr i m'→m=m')∧
   (∀ i∈S,∀m<k i,({i,nbr i m,nbr i ((m+1) % k i)}:Finset ι)∈T)∧
   (∀ i∈S,∀m<k i,0<JZ (u i) (u (nbr i m)) (u (nbr i ((m+1) % k i))))∧
   (∀ i∈S,∀x:Aa,∃m<k i,∃γ α β:ℝ,0≤α∧0≤β∧
     x=γ•u i+α•u (nbr i m)+β•u (nbr i ((m+1) % k i))):=by
 rcases isEmpty_or_nonempty ι with hι | hι
 ·refine ⟨fun _=>0,fun i=>(IsEmpty.false i).elim,fun _ _=>0,∅,?_,?_,?_,?_,?_,?_,
   ?_⟩<;>try (intro i;exact (IsEmpty.false i).elim)
  refine ⟨?_,?_,?_,?_,?_,?_⟩<;>try (intro i;exact (IsEmpty.false i).elim)
  ·intro F
   have hS:S=∅:=Finset.eq_empty_of_forall_notMem fun i=>(IsEmpty.false i).elim
   simp [hS]
 have hloc:=fun i (hi:i∈S)=>hfan.DG hu hused hi
 choose! k nbr θ hval hmem hinj hnd hsin hcos hcone hpos hconv hsec using hloc
 set key:ι→ℕ:=fun j=>if h:j∈S then (S.equivFin ⟨j,h⟩:ℕ) else 0 with hkey
 have hkeyinj:∀a∈S,∀b∈S,key a=key b→a=b:=by
  intro a ha b hb hab
  simp only [hkey,ha,hb,dif_pos] at hab
  have :=S.equivFin.injective (Fin.ext hab)
  simpa using this
 set P:=(S ×ˢ S ×ˢ S).filter (fun t=>({t.1,t.2.1,t.2.2}:Finset ι)∈T∧
  0<JZ (u t.1) (u t.2.1) (u t.2.2)) with hP
 have hmemP:∀{t:ι×ι×ι},t∈P↔({t.1,t.2.1,t.2.2}:Finset ι)∈T∧
   0<JZ (u t.1) (u t.2.1) (u t.2.2):=by
  intro t
  simp only [hP,Finset.mem_filter,Finset.mem_product]
  constructor
  ·exact fun h=>h.2
  ·intro h
   exact ⟨⟨hfan.subset _ h.1 (by simp),hfan.subset _ h.1 (by simp),
    hfan.subset _ h.1 (by simp)⟩,h⟩
 set T':=P.filter (fun t=>key t.1<key t.2.1∧key t.1<key t.2.2) with hT'
 have hflagP:∀F:ι→ι→ι→ℝ,
   ∑i∈S,∑m∈range (k i),F i (nbr i m) (nbr i ((m+1) % k i))=
    ∑t∈P,F t.1 t.2.1 t.2.2:=by
  intro F
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun a _=>(a.1,nbr a.1 a.2,nbr a.1 ((a.2+1) % k a.1)))
   ?_ ?_ ?_ ?_
  ·intro a ha
   rw [Finset.mem_sigma,Finset.mem_range] at ha
   exact hmemP.2 ⟨hcone a.1 ha.1 a.2 ha.2,hpos a.1 ha.1 a.2 ha.2⟩
  ·intro a ha b hb hab
   rw [Finset.mem_sigma,Finset.mem_range] at ha hb
   simp only [Prod.mk.injEq] at hab
   obtain ⟨h1,h2,-⟩:=hab
   obtain ⟨a1,a2⟩:=a
   obtain ⟨b1,b2⟩:=b
   simp only at h1 h2 ha hb
   subst h1
   have :=hinj a1 ha.1 a2 ha.2 b2 hb.2 h2
   subst this
   rfl
  ·intro t ht
   obtain ⟨hT,hv⟩:=hmemP.1 ht
   have ha:t.1∈S:=hfan.subset _ hT (by simp)
   obtain ⟨m,hm,h1,h2⟩:=hconv t.1 ha t.2.1 t.2.2 hT hv
   refine ⟨⟨t.1,m⟩,Finset.mem_sigma.2 ⟨ha,Finset.mem_range.2 hm⟩,?_⟩
   simp only [h1,h2]
  ·intro a _;rfl
 refine ⟨k,nbr,θ,T',hval,⟨hnd,?_,hsin,hcos,?_,?_⟩,hmem,hinj,hcone,hpos,hsec⟩
 ·intro i hi m hm
  exact (Real.sin_pos_of_pos_of_lt_pi ((hval i hi).pos m hm) ((hval i hi).lt_pi m hm)).ne'
 ·intro t ht
  obtain ⟨hT,hv⟩:=hmemP.1 (Finset.mem_filter.1 ht).1
  obtain ⟨h12,h13,h23⟩:=GS hv
  exact ⟨hfan.Ez hu hT (by simp) (by simp) h12,
   hfan.Ez hu hT (by simp) (by simp) h13,
   hfan.Ez hu hT (by simp) (by simp) h23⟩
 ·intro F
  rw [hflagP F]
  refine JA key ?_ ?_ F
  ·intro t ht
   obtain ⟨hT,hv⟩:=hmemP.1 ht
   refine hmemP.2 ⟨?_,?_⟩
   ·have :({t.2.1,t.2.2,t.1}:Finset ι)={t.1,t.2.1,t.2.2}:=by
     ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    simpa only [this] using hT
   ·simpa only [Jf] using hv
  ·intro t ht
   obtain ⟨hT,hv⟩:=hmemP.1 ht
   obtain ⟨h12,h13,h23⟩:=GS hv
   have h1:t.1∈S:=hfan.subset _ hT (by simp)
   have h2:t.2.1∈S:=hfan.subset _ hT (by simp)
   have h3:t.2.2∈S:=hfan.subset _ hT (by simp)
   exact ⟨fun h=>h12 (hkeyinj _ h1 _ h2 h),fun h=>h13 (hkeyinj _ h1 _ h3 h),
    fun h=>h23 (hkeyinj _ h2 _ h3 h)⟩
end
end FanLink
section AU
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
namespace AU
variable {ι:Type*} (S:Finset ι) (v:ι→Aa) (u:ι→ℝ)
def A8 (a:Aa):Prop:=∀m∈S,inner ℝ a (v m)≤u m
def act (a:Aa):Finset ι:=S.filter (fun m=>inner ℝ a (v m)=u m)
def AB:Prop:=∀a:Aa,LinearIndependent ℝ (fun m:act S v u a=>v m)
def AT:Prop:=∀d:Aa,d≠0→∃m∈S,0< inner ℝ d (v m)
def cones:Finset (Finset ι):=
 S.powerset.filter (fun τ=>τ.card=3∧∃a,A8 S v u a∧act S v u a=τ)
variable {S v u}
lemma Ap (a:Aa):act S v u a⊆S:=Finset.filter_subset _ _
lemma G5 {a:Aa} {m:ι}:m∈act S v u a↔m∈S∧inner ℝ a (v m)=u m:=by
 simp [act]
lemma G7 {a:Aa} (ha:A8 S v u a) (h3:(act S v u a).card=3):
  act S v u a∈cones S v u:=by
 simp only [cones,Finset.mem_filter,Finset.mem_powerset]
 exact ⟨Ap a,h3,a,ha,rfl⟩
lemma Ay (hgen:AB S v u) (a:Aa):(act S v u a).card≤3:=by
 have :=(hgen a).fintype_card_le_finrank
 simpa [finrank_euclideanSpace_fin] using this
lemma DL (A:Finset ι) (hA:A.card<3):
  ∃d:Aa,d≠0∧∀m∈A,inner ℝ d (v m)=0:=by
 set K:Submodule ℝ Aa:=Submodule.span ℝ ((A.image v:Finset Aa):Set Aa)
 have hK:K≠⊤:=by
  intro hK
  have h1:=finrank_span_finset_le_card (R:=ℝ) (A.image v)
  have h2:Set.finrank ℝ ((A.image v:Finset Aa):Set Aa)=3:=by
   unfold Set.finrank
   change Module.finrank ℝ K=3
   rw [hK,finrank_top,finrank_euclideanSpace_fin]
  have h3:=Finset.card_image_le (s:=A) (f:=v)
  omega
 have hKo:Kᗮ≠⊥:=fun h=>hK (Submodule.orthogonal_eq_bot_iff.1 h)
 obtain ⟨d,hd,hd0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hKo
 refine ⟨d,hd0,fun m hm=>?_⟩
 have hvm:v m∈K:=Submodule.subset_span (by simp;exact ⟨m,hm,rfl⟩)
 rw [real_inner_comm]
 exact Submodule.inner_right_of_mem_orthogonal hvm hd
lemma D7 {A:Finset ι} (hli:LinearIndependent ℝ (fun m:A=>v m)) {k:ι}
  (hk:k∈A):∃d:Aa,inner ℝ d (v k)=1∧∀m∈A,m≠k→inner ℝ d (v m)=0:=by
 set w:A→Aa:=fun m=>v m
 set K:Submodule ℝ Aa:=Submodule.span ℝ (w '' {x | x≠⟨k,hk⟩})
 have hnot:w ⟨k,hk⟩∉K:=hli.notMem_span_image (by simp)
 obtain ⟨y,hy,z,hz,hyz⟩:=K.exists_add_mem_mem_orthogonal (v k)
 have hz0:z≠0:=by
  rintro rfl
  apply hnot
  simp only [add_zero] at hyz
  change v k∈K
  rw [hyz];exact hy
 have hzk:inner ℝ z (v k)=‖z‖^2:=by
  rw [hyz,inner_add_right,real_inner_self_eq_norm_sq,real_inner_comm,
   Submodule.inner_right_of_mem_orthogonal hy hz,zero_add]
 have hn:‖z‖^2≠0:=by positivity
 refine ⟨(‖z‖^2)⁻¹•z,?_,fun m hm hmk=>?_⟩
 ·rw [real_inner_smul_left,hzk,inv_mul_cancel₀ hn]
 ·have hvm:v m∈K:=Submodule.subset_span ⟨⟨m,hm⟩,by simpa using hmk,rfl⟩
  rw [real_inner_smul_left,real_inner_comm,Submodule.inner_right_of_mem_orthogonal hvm hz,
   mul_zero]
lemma Cs {a d:Aa} (ha:A8 S v u a)
  (hd:∀m∈act S v u a,inner ℝ d (v m)≤0):
  ∀ᶠ s in 𝓝[>] (0:ℝ),A8 S v u (a+s•d):=by
 unfold A8
 rw [Filter.eventually_all_finset]
 intro m hm
 have hval:∀s:ℝ,inner ℝ (a+s•d) (v m)=inner ℝ a (v m)+s*inner ℝ d (v m):=by
  intro s;rw [inner_add_left,real_inner_smul_left]
 by_cases hma:m∈act S v u a
 ·have hm':=(G5.1 hma).2
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hval,hm']
  have :=hd m hma
  have hs':(0:ℝ)<s:=hs
  nlinarith
 ·have hlt:inner ℝ a (v m)<u m:=
   lt_of_le_of_ne (ha m hm) fun h=>hma (G5.2 ⟨hm,h⟩)
  have ht:Tendsto (fun s:ℝ=>inner ℝ a (v m)+s*inner ℝ d (v m)) (𝓝[>] 0)
    (𝓝 (inner ℝ a (v m))):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have :Continuous (fun s:ℝ=>inner ℝ a (v m)+s*inner ℝ d (v m)):=by fun_prop
   simpa using this.tendsto 0
  filter_upwards [ht.eventually_lt_const hlt] with s hs
  rw [hval];exact hs.le
lemma JN {a d:Aa} (ha:A8 S v u a) (hd:∀m∈act S v u a,inner ℝ d (v m)=0)
  (hpos:∃m∈S,0< inner ℝ d (v m)):
  ∃t:ℝ,A8 S v u (a+t•d)∧act S v u a⊆act S v u (a+t•d)∧
   (act S v u a).card<(act S v u (a+t•d)).card:=by
 set Q:=S.filter (fun m=>0< inner ℝ d (v m))
 have hQ:Q.Nonempty:=by
  obtain ⟨m,hm,hmd⟩:=hpos;exact ⟨m,Finset.mem_filter.2 ⟨hm,hmd⟩⟩
 obtain ⟨m0,hm0,hmin⟩:= Q.exists_min_image
  (fun m=>(u m-inner ℝ a (v m))/inner ℝ d (v m)) hQ
 obtain ⟨hm0S,hm0d⟩:=Finset.mem_filter.1 hm0
 set t:=(u m0-inner ℝ a (v m0))/inner ℝ d (v m0)
 have hval:∀m,inner ℝ (a+t•d) (v m)=inner ℝ a (v m)+t*inner ℝ d (v m):=by
  intro m;rw [inner_add_left,real_inner_smul_left]
 have ht0:0≤t:=div_nonneg (by linarith [ha m0 hm0S]) hm0d.le
 have hfeas:A8 S v u (a+t•d):=by
  intro m hm
  rw [hval]
  by_cases hmd:0< inner ℝ d (v m)
  ·have :=hmin m (Finset.mem_filter.2 ⟨hm,hmd⟩)
   rw [le_div_iff₀ hmd] at this
   linarith
  ·push_neg at hmd
   nlinarith [ha m hm]
 have hsub:act S v u a⊆act S v u (a+t•d):=by
  intro m hm
  obtain ⟨hmS,hmu⟩:=G5.1 hm
  refine G5.2 ⟨hmS,?_⟩
  rw [hval,hd m hm,hmu,mul_zero,add_zero]
 have hm0new:m0∈act S v u (a+t•d):=by
  refine G5.2 ⟨hm0S,?_⟩
  rw [hval]
  simp only [t]
  field_simp
  ring
 have hm0old:m0∉act S v u a:=fun h=>by
  have :=hd m0 h;linarith
 refine ⟨t,hfeas,hsub,Finset.card_lt_card ?_⟩
 exact (Finset.ssubset_iff_of_subset hsub).2 ⟨m0,hm0new,hm0old⟩
theorem D4 (hgen:AB S v u) (hspan:AT S v) {a:Aa}
  (ha:A8 S v u a) {B:Finset ι} (hB:B⊆act S v u a):
  ∃τ∈cones S v u,B⊆τ:=by
 suffices h:∀n,∀a,A8 S v u a→B⊆act S v u a→S.card-(act S v u a).card=n→
  ∃τ∈cones S v u,B⊆τ from h _ a ha hB rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
   intro a ha hB hn
   rcases (Ay hgen a).lt_or_eq with hlt | heq
   ·obtain ⟨d,hd0,hd⟩:=DL (v:=v) (act S v u a) hlt
    obtain ⟨t,hfeas,hsub,hcard⟩:=JN ha hd (hspan d hd0)
    have hle:=Finset.card_le_card (Ap (S:=S) (v:=v) (u:=u) (a+t•d))
    exact ih _ (by omega) _ hfeas (hB.trans hsub) rfl
   ·exact ⟨_,G7 ha heq,hB⟩
lemma FA (hspan:AT S v):IsCompact {a | A8 S v u a}:=by
 apply Metric.isCompact_of_isClosed_isBounded
 ·have :{a | A8 S v u a}= ⋂ m∈S,{a:Aa | inner ℝ a (v m)≤u m}:=by
   ext a;simp [A8]
  rw [this]
  exact isClosed_biInter fun m _=>isClosed_le (by fun_prop) continuous_const
 ·set g:Aa→ℝ:=fun d=>∑m∈S,max 0 (inner ℝ d (v m))
  have hgc:Continuous g:=by fun_prop
  obtain ⟨d0,hd0,hmin⟩:=(isCompact_sphere (0:Aa) 1).exists_isMinOn
   (NormedSpace.sphere_nonempty.2 zero_le_one) hgc.continuousOn
  have hpos:∀d:Aa,d≠0→0<g d:=by
   intro d hd
   obtain ⟨m,hm,hmd⟩:=hspan d hd
   exact lt_of_lt_of_le (lt_max_of_lt_right hmd)
    (Finset.single_le_sum (f:=fun m=>max 0 (inner ℝ d (v m)))
      (fun _ _=>le_max_left _ _) hm)
  have hd0':d0≠0:=by
   intro h;rw [h] at hd0;simp at hd0
  set c:=g d0
  have hc:0<c:=hpos d0 hd0'
  set U:=∑m∈S,max 0 (u m)
  have hU:0≤U:=Finset.sum_nonneg fun _ _=>le_max_left _ _
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨U/c,fun a ha=>?_⟩
  rw [mem_closedBall_zero_iff,le_div_iff₀ hc]
  by_cases ha0:a=0
  ·rw [ha0,norm_zero,zero_mul];exact hU
  have hna:0<‖a‖:=norm_pos_iff.2 ha0
  have hsph:‖a‖⁻¹•a∈Metric.sphere (0:Aa) 1:=by
   rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hna.ne']
  have h1:c≤g (‖a‖⁻¹•a):=hmin hsph
  have h2:g a=‖a‖*g (‖a‖⁻¹•a):=by
   simp only [g,Finset.mul_sum]
   refine Finset.sum_congr rfl fun m _=>?_
   rw [mul_max_of_nonneg _ _ hna.le,real_inner_smul_left,←mul_assoc,
    mul_inv_cancel₀ hna.ne',one_mul,mul_zero]
  have h3:g a≤U:=
   Finset.sum_le_sum fun m hm=>max_le_max le_rfl (ha m hm)
  nlinarith
lemma E1 {σ τ:Finset ι} (h:σ⊆τ):Dz v σ⊆Dz v τ:=by
 rintro z ⟨c,hc,rfl⟩
 refine ⟨fun m=>if m∈σ then c m else 0,fun m _=>?_,?_⟩
 ·by_cases hm:m∈σ
  ·simp only [hm,if_true];exact hc m hm
  ·simp [hm]
 ·symm
  rw [←Finset.sum_subset h]
  ·exact Finset.sum_congr rfl fun m hm=>by simp [hm]
  ·intro m _ hm;simp [hm]
theorem complete (hgen:AB S v u) (hspan:AT S v) (hu:∀m∈S,0≤u m)
  (z:Aa):∃τ∈cones S v u,z∈Dz v τ:=by
 have hne:({a | A8 S v u a}:Set Aa).Nonempty:=
  ⟨0,fun m hm=>by simpa using hu m hm⟩
 obtain ⟨a0,ha0,hmax⟩:=(FA (u:=u) hspan).exists_isMaxOn hne
  (f:=fun a=>inner ℝ a z) (by fun_prop)
 set M:=inner ℝ a0 z
 have hmax':∀a,A8 S v u a→inner ℝ a z≤M:=fun a ha=>hmax ha
 suffices h:∀n,∀a,A8 S v u a→inner ℝ a z=M→S.card-(act S v u a).card=n→
  ∃τ∈cones S v u,z∈Dz v τ from h _ a0 ha0 rfl rfl
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
   intro a ha haM hn
   have hval:∀(s:ℝ) (d w:Aa),inner ℝ (a+s•d) w=inner ℝ a w+s*inner ℝ d w:=
    fun s d w=>by rw [inner_add_left,real_inner_smul_left]
   rcases (Ay hgen a).lt_or_eq with hlt | heq
   ·obtain ⟨d,hd0,hd⟩:=DL (v:=v) (act S v u a) hlt
    have hdz:inner ℝ d z=0:=by
     by_contra hne0
     obtain ⟨e,he,hez⟩:∃e:Aa,(∀ m∈act S v u a,inner ℝ e (v m)=0)∧
       0< inner ℝ e z:=by
      rcases lt_or_gt_of_ne hne0 with h | h
      ·refine ⟨-d,fun m hm=>by rw [inner_neg_left,hd m hm,neg_zero],?_⟩
       rw [inner_neg_left];linarith
      ·exact ⟨d,hd,h⟩
     obtain ⟨s,hs,hspos⟩:=((Cs ha fun m hm=>(he m hm).le).and
      self_mem_nhdsWithin).exists
     have :=hmax' _ hs
     rw [hval] at this
     have hspos':(0:ℝ)<s:=hspos
     nlinarith
    obtain ⟨t,hfeas,hsub,hcard⟩:=JN ha hd (hspan d hd0)
    have hle:=Finset.card_le_card (Ap (S:=S) (v:=v) (u:=u) (a+t•d))
    exact ih _ (by omega) _ hfeas (by rw [hval,hdz,mul_zero,add_zero,haM]) rfl
   ·refine ⟨_,G7 ha heq,?_⟩
    set A:=act S v u a
    have hli:=hgen a
    haveI:Nonempty A:=by
     have :0<A.card:=by omega
     obtain ⟨m,hm⟩:=Finset.card_pos.1 this
     exact ⟨⟨m,hm⟩⟩
    have hspanA:=hli.span_eq_top_of_card_eq_finrank
     (by rw [Fintype.card_coe,finrank_euclideanSpace_fin];exact heq)
    have hz:z∈Submodule.span ℝ (Set.range fun m:A=>v m):=by
     rw [hspanA];exact Submodule.mem_top
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
    have hcnn:∀k:A,0≤ c k:=by
     intro k
     by_contra hk
     push_neg at hk
     obtain ⟨d,hdk,hd⟩:=D7 hli k.2
     have hdz:inner ℝ d z=c k:=by
      rw [←hc,inner_sum]
      rw [Finset.sum_eq_single k]
      ·rw [real_inner_smul_right,hdk,mul_one]
      ·intro m _ hmk
       rw [real_inner_smul_right,hd m m.2 (fun h=>hmk (Subtype.ext h)),mul_zero]
      ·simp
     have hstep:∀m∈A,inner ℝ (-d) (v m)≤0:=by
      intro m hm
      rw [inner_neg_left]
      by_cases hmk:m=k
      ·rw [hmk,hdk];norm_num
      ·rw [hd m hm hmk,neg_zero]
     obtain ⟨s,hs,hspos⟩:=((Cs ha hstep).and self_mem_nhdsWithin).exists
     have :=hmax' _ hs
     rw [hval,inner_neg_left,hdz] at this
     have hspos':(0:ℝ)<s:=hspos
     nlinarith
    refine ⟨fun m=>if h:m∈A then c ⟨m,h⟩ else 0,fun m hm=>by
     simp only [hm,dif_pos];exact hcnn _,?_⟩
    rw [←hc,←Finset.sum_coe_sort A]
    exact Finset.sum_congr rfl fun m _=>by simp
theorem inter {τ τ':Finset ι} (hτ:τ∈cones S v u) (hτ':τ'∈cones S v u):
  Dz v τ∩Dz v τ'=Dz v (τ∩τ'):=by
 apply Set.Subset.antisymm
 ·rintro z ⟨⟨c,hc,hzc⟩,⟨d,hd,hzd⟩⟩
  obtain ⟨-,-,a,ha,rfl⟩:=Finset.mem_filter.1 hτ
  obtain ⟨-,-,a',ha',rfl⟩:=Finset.mem_filter.1 hτ'
  set A:=act S v u a
  set A':=act S v u a'
  have e1:inner ℝ a z=∑m∈A,c m*u m:=by
   rw [hzc,inner_sum]
   exact Finset.sum_congr rfl fun m hm=>by rw [real_inner_smul_right,(G5.1 hm).2]
  have e2:inner ℝ a z=∑m∈A',d m*inner ℝ a (v m):=by
   rw [hzd,inner_sum]
   exact Finset.sum_congr rfl fun m _=>by rw [real_inner_smul_right]
  have e3:inner ℝ a' z=∑m∈A',d m*u m:=by
   rw [hzd,inner_sum]
   exact Finset.sum_congr rfl fun m hm=>by rw [real_inner_smul_right,(G5.1 hm).2]
  have e4:inner ℝ a' z≤∑m∈A,c m*u m:=by
   rw [hzc,inner_sum]
   exact Finset.sum_le_sum fun m hm=>by
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (ha' m (Ap a hm)) (hc m hm)
  have hsum:∑m∈A',d m*(u m-inner ℝ a (v m))=0:=by
   apply le_antisymm
   ·have :∑m∈A',d m*(u m-inner ℝ a (v m))=
      ∑m∈A',d m*u m-∑m∈A',d m*inner ℝ a (v m):=by
     rw [←Finset.sum_sub_distrib]
     exact Finset.sum_congr rfl fun m _=>by ring
    linarith
   ·exact Finset.sum_nonneg fun m hm=>
     mul_nonneg (hd m hm) (by linarith [ha m (Ap a' hm)])
  rw [Finset.sum_eq_zero_iff_of_nonneg fun m hm=>
   mul_nonneg (hd m hm) (by linarith [ha m (Ap a' hm)])] at hsum
  have hzero:∀m∈A',m∉A→d m=0:=by
   intro m hm hmA
   have hlt:inner ℝ a (v m)<u m:=
    lt_of_le_of_ne (ha m (Ap a' hm)) fun h=>hmA (G5.2 ⟨Ap a' hm,h⟩)
   rcases mul_eq_zero.1 (hsum m hm) with h | h
   ·exact h
   ·linarith
  refine ⟨d,fun m hm=>hd m (Finset.mem_inter.1 hm).2,?_⟩
  rw [hzd]
  symm
  apply Finset.sum_subset Finset.inter_subset_right
  intro m hm hmn
  have :m∉A:=fun h=>hmn (Finset.mem_inter.2 ⟨h,hm⟩)
  rw [hzero m hm this,zero_smul]
 ·exact Set.subset_inter (E1 Finset.inter_subset_left)
   (E1 Finset.inter_subset_right)
theorem FF (hgen:AB S v u) (hspan:AT S v) (hu:∀m∈S,0≤u m):
  AM S v (cones S v u) where
 subset τ hτ:=Finset.mem_powerset.1 (Finset.mem_filter.1 hτ).1
 card τ hτ:=(Finset.mem_filter.1 hτ).2.1
 indep τ hτ:=by
  obtain ⟨-,-,a,-,rfl⟩:=Finset.mem_filter.1 hτ
  exact hgen a
 complete z:=complete hgen hspan hu z
 inter τ hτ τ' hτ':=inter hτ hτ'
variable (S v u) in
def Ae (B:Finset ι) (a:Aa):Prop:=
 ∀m∈S,(m∈B→inner ℝ a (v m)=u m)∧(m∉B→inner ℝ a (v m)<u m)
variable (v) in
def AD (B:Finset ι):Prop:=
 ∀j∈B,∃d:Aa,inner ℝ d (v j)=1∧∀m∈B,m≠j→inner ℝ d (v m)=0
lemma ER {i:ι} (h:∃d:Aa,inner ℝ d (v i)=1):AD v {i}:=by
 intro j hj
 rw [Finset.mem_singleton] at hj
 subst hj
 obtain ⟨d,hd⟩:=h
 exact ⟨d,hd,fun m hm hmj=>absurd (Finset.mem_singleton.1 hm) hmj⟩
lemma EO {i j:ι} (h1:∃d:Aa,inner ℝ d (v i)=1∧inner ℝ d (v j)=0)
  (h2:∃d:Aa,inner ℝ d (v j)=1∧inner ℝ d (v i)=0):AD v {i,j}:=by
 intro l hl
 rcases Finset.mem_insert.1 hl with rfl | hl
 ·obtain ⟨d,hd1,hd2⟩:=h1
  refine ⟨d,hd1,fun m hm hml=>?_⟩
  rcases Finset.mem_insert.1 hm with rfl | hm
  ·exact absurd rfl hml
  ·rw [Finset.mem_singleton.1 hm];exact hd2
 ·rw [Finset.mem_singleton.1 hl]
  obtain ⟨d,hd1,hd2⟩:=h2
  refine ⟨d,hd1,fun m hm hml=>?_⟩
  rcases Finset.mem_insert.1 hm with rfl | hm
  ·exact hd2
  ·exact absurd (Finset.mem_singleton.1 hm) hml
lemma D1 (hgen:AB S v u) (hspan:AT S v) {B:Finset ι}
  (hBS:B⊆S) (h:∃a,A8 S v u a∧∀m∈B,m∈S→inner ℝ a (v m)=u m):
  ∃τ∈cones S v u,B⊆τ:=by
 obtain ⟨a,ha,hB⟩:=h
 exact D4 hgen hspan ha fun m hm=>
  G5.2 ⟨hBS hm,hB m hm (hBS hm)⟩
theorem Cw {k:ι→ℕ} (hk:∀m,1≤k m) {B:Finset ι} {a0:Aa}
  (hwit:Ae S v u B a0) (hdual:AD v B):
  ∀ᶠ t in 𝓝[>] (0:ℝ),∃a,A8 S v (fun m=>u m+t^k m) a∧
   ∀m∈B,m∈S→inner ℝ a (v m)=u m+t^k m:=by
 choose D hD1 hD2 using hdual
 set a:ℝ→Aa:=fun t=>a0+∑j∈B.attach,(t^k j.1)•D j.1 j.2 with ha_def
 have hval:∀t m,inner ℝ (a t) (v m)=
   inner ℝ a0 (v m)+∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m):=by
  intro t m
  simp only [ha_def,inner_add_left,sum_inner,real_inner_smul_left]
 have hB:∀t,∀m∈B,inner ℝ (a t) (v m)=inner ℝ a0 (v m)+t^k m:=by
  intro t m hm
  rw [hval,Finset.sum_eq_single ⟨m,hm⟩]
  ·rw [hD1,mul_one]
  ·intro j _ hj
   rw [hD2 j.1 j.2 m hm (fun h=>hj (Subtype.ext h.symm)),mul_zero]
  ·simp
 have hev:∀ᶠ t in 𝓝[>] (0:ℝ),∀m∈S,m∉B→
   inner ℝ (a t) (v m)-(u m+t^k m)<0:=by
  rw [Filter.eventually_all_finset]
  intro m hm
  by_cases hmB:m∈B
  ·exact Filter.Eventually.of_forall fun _ h=>absurd hmB h
  have hlt:=(hwit m hm).2 hmB
  have hcont:Continuous fun t:ℝ=>inner ℝ a0 (v m)+
   ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m):=by fun_prop
  have h0:(fun t:ℝ=>inner ℝ a0 (v m)+
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m)) 0=
    inner ℝ a0 (v m)-u m:=by
   simp only
   rw [zero_pow (by have :=hk m;omega)]
   rw [Finset.sum_eq_zero fun j _=>by rw [zero_pow (by have :=hk j.1;omega),zero_mul]]
   ring
  have ht:Tendsto (fun t:ℝ=>inner ℝ a0 (v m)+
    ∑j∈B.attach,t^k j.1*inner ℝ (D j.1 j.2) (v m)-(u m+t^k m)) (𝓝[>] 0)
    (𝓝 (inner ℝ a0 (v m)-u m)):=by
   rw [←h0];exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  filter_upwards [ht.eventually_lt_const (by linarith:inner ℝ a0 (v m)-u m<0)] with t ht
   hmB'
  rw [hval];exact ht
 filter_upwards [hev] with t ht
 refine ⟨a t,fun m hm=>?_,fun m hm hmS=>?_⟩
 ·by_cases hmB:m∈B
  ·rw [hB t m hmB,(hwit m hm).1 hmB]
  ·linarith [ht m hm hmB]
 ·rw [hB t m hm,(hwit m hmS).1 hm]
lemma Cu (F:Finset ℝ):∀ᶠ t in 𝓝[>] (0:ℝ),t∉F:=by
 have :∀ᶠ t in 𝓝[>] (0:ℝ),∀b∈F,t≠b:=by
  rw [Filter.eventually_all_finset]
  intro b _
  by_cases hb:b=0
  ·filter_upwards [self_mem_nhdsWithin] with t ht
   rw [hb];exact ne_of_gt ht
  ·exact nhdsWithin_le_nhds (eventually_ne_nhds (Ne.symm hb))
 filter_upwards [this] with t ht htF
 exact ht t htF rfl
lemma E4 {k:ι→ℕ} (hk:∀m,1≤k m) (hinj:Set.InjOn k (S:Set ι))
  {R:Finset ι} (hR:R⊆S) (hdep:¬LinearIndependent ℝ (fun m:R=>v m)):
  ∃F:Finset ℝ,∀t,t∉F→¬∃a:Aa,∀m∈R,inner ℝ a (v m)=u m+t^k m:=by
 obtain ⟨g,hg,i0,hi0⟩:=Fintype.not_linearIndependent_iff.1 hdep
 set p:Polynomial ℝ:=∑i:R,Polynomial.C (g i)*
  (Polynomial.C (u i)+Polynomial.X^k i) with hp
 have hcoeff:p.coeff (k i0)=g i0:=by
  rw [hp,Polynomial.finset_sum_coeff]
  rw [Finset.sum_eq_single i0]
  ·rw [Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C,
    Polynomial.coeff_X_pow]
   have :=hk i0.1
   rw [if_neg (by omega)];simp
  ·intro i _ hi
   rw [Polynomial.coeff_C_mul,Polynomial.coeff_add,Polynomial.coeff_C,
    Polynomial.coeff_X_pow]
   have h1:=hk i0.1
   have h2:k i0.1≠k i.1:=fun h=>
    hi (Subtype.ext (hinj (hR i.2) (hR i0.2) h.symm))
   rw [if_neg (by omega),if_neg h2];ring
  ·simp
 have hp0:p≠0:=fun h=>hi0 (by rw [←hcoeff,h,Polynomial.coeff_zero])
 refine ⟨p.roots.toFinset,fun t ht ⟨a,ha⟩=>ht ?_⟩
 rw [Multiset.mem_toFinset,Polynomial.mem_roots hp0,Polynomial.IsRoot.def]
 have :p.eval t=inner ℝ a (∑ i:R,g i•v i):=by
  rw [hp,Polynomial.eval_finset_sum,inner_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [real_inner_smul_right,ha i i.2]
  simp
 rw [this,hg,inner_zero_right]
theorem Ct {k:ι→ℕ} (hk:∀m,1≤k m) (hinj:Set.InjOn k (S:Set ι)):
  ∀ᶠ t in 𝓝[>] (0:ℝ),AB S v (fun m=>u m+t^k m):=by
 have hall:∀ᶠ t in 𝓝[>] (0:ℝ),∀R∈S.powerset,
   ¬LinearIndependent ℝ (fun m:R=>v m)→
    ¬∃a:Aa,∀m∈R,inner ℝ a (v m)=u m+t^k m:=by
  rw [Filter.eventually_all_finset]
  intro R hR
  by_cases hdep:LinearIndependent ℝ (fun m:R=>v m)
  ·exact Filter.Eventually.of_forall fun _ h=>absurd hdep h
  obtain ⟨F,hF⟩:=E4 (u:=u) hk hinj (Finset.mem_powerset.1 hR) hdep
  filter_upwards [Cu F] with t ht _
  exact hF t ht
 filter_upwards [hall] with t ht a
 by_contra hdep
 exact ht _ (Finset.mem_powerset.2 (Ap a)) hdep ⟨a,fun m hm=>(G5.1 hm).2⟩
end AU
end
end AU
section PolytopeFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
variable {ι:Type*}
lemma Ho {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hbdd:Bornology.IsBounded (HW S u h)) {x0:Aa} (hx0:x0∈HW S u h):
  AU.AT S u:=by
 intro d hd
 by_contra hcon
 push_neg at hcon
 obtain ⟨R,hR⟩:=hbdd.subset_closedBall 0
 have hdpos:0<‖d‖:=norm_pos_iff.2 hd
 set t:=(R+‖x0‖+1)/‖d‖ with ht
 have hR0:0≤R:=by
  have :=hR hx0
  rw [Metric.mem_closedBall,dist_zero_right] at this
  linarith [norm_nonneg x0]
 have htpos:0≤t:=by positivity
 have hmem:x0+t•d∈HW S u h:=by
  intro m hm
  rw [inner_add_right,inner_smul_right]
  have h1:inner ℝ (u m) d≤0:=by rw [real_inner_comm];exact hcon m hm
  have :=hx0 m hm
  have :=mul_nonpos_of_nonneg_of_nonpos htpos h1
  linarith
 have h1:=hR hmem
 rw [Metric.mem_closedBall,dist_zero_right] at h1
 have h2:‖t•d‖=R+‖x0‖+1:=by
  rw [norm_smul,Real.norm_of_nonneg htpos,ht,div_mul_cancel₀ _ hdpos.ne']
 have h3:‖t•d‖≤‖x0+t•d‖+‖x0‖:=by
  have :=norm_sub_le (x0+t•d) x0
  simp only [add_sub_cancel_left] at this
  linarith
 linarith
lemma Cv {S:Finset ι} {u:ι→Aa} {g:ι→ℝ}
  (hspan:AU.AT S u) {kk:ι→ℕ} (hk:∀m,1≤kk m) {B:Finset ι}
  (hbad:¬∃a,AU.A8 S u g a∧∀m∈B,inner ℝ a (u m)=g m):
  ∀ᶠ t in 𝓝[>] (0:ℝ),¬∃a,AU.A8 S u (fun m=>g m+t^kk m) a∧
   ∀m∈B,inner ℝ a (u m)=g m+t^kk m:=by
 set G:Aa→ℝ:=fun a=>∑m∈S,max (inner ℝ a (u m)-g m) 0+
  ∑m∈B, |inner ℝ a (u m)-g m| with hG
 have hGc:Continuous G:=by
  simp only [hG]
  fun_prop
 have hG0:∀a,0≤G a:=fun a=>
  add_nonneg (Finset.sum_nonneg fun m _=>le_max_right _ _)
   (Finset.sum_nonneg fun m _=>abs_nonneg _)
 have hGpos:∀a,0<G a:=by
  intro a
  rcases (hG0 a).lt_or_eq with h | h
  ·exact h
  ·exfalso
   apply hbad
   have h':=h.symm
   rw [hG,add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun m _=>le_max_right _ _)
    (Finset.sum_nonneg fun m _=>abs_nonneg _)] at h'
   obtain ⟨h1,h2⟩:=h'
   rw [Finset.sum_eq_zero_iff_of_nonneg fun m _=>le_max_right _ _] at h1
   rw [Finset.sum_eq_zero_iff_of_nonneg fun m _=>abs_nonneg _] at h2
   refine ⟨a,fun m hm=>?_,fun m hm=>?_⟩
   ·have :=h1 m hm
    have :=le_max_left (inner ℝ a (u m)-g m) 0
    linarith
   ·have :=h2 m hm
    rw [abs_eq_zero,sub_eq_zero] at this
    exact this
 set Kc:={a | AU.A8 S u (fun m=>g m+1) a} with hKc
 have hKcc:IsCompact Kc:=AU.FA hspan
 obtain ⟨δ,hδ,hδG⟩:∃δ>0,∀a∈Kc,δ≤G a:=by
  rcases Kc.eq_empty_or_nonempty with he | hne
  ·exact ⟨1,one_pos,fun a ha=>by rw [he] at ha;exact absurd ha (Set.notMem_empty a)⟩
  ·obtain ⟨a0,ha0,hmin⟩:=hKcc.exists_isMinOn hne hGc.continuousOn
   exact ⟨G a0,hGpos a0,fun a ha=>hmin ha⟩
 set c:=min 1 (δ/(2*((S.card:ℝ)+B.card+1))) with hc
 have hcpos:0<c:=lt_min one_pos (by positivity)
 filter_upwards [Ioo_mem_nhdsGT hcpos] with t ht
 obtain ⟨ht0,htc⟩:=ht
 have ht1:t≤1:=le_trans htc.le (min_le_left _ _)
 have htδ:t<δ/(2*((S.card:ℝ)+B.card+1)):=lt_of_lt_of_le htc (min_le_right _ _)
 have hpow:∀m,t^kk m≤t:=fun m=>by
  calc t^kk m≤t^1:=pow_le_pow_of_le_one ht0.le ht1 (hk m)
   _=t:=pow_one t
 have hpow0:∀m,0≤t^kk m:=fun m=>by positivity
 rintro ⟨a,ha,hB⟩
 have haK:a∈Kc:=fun m hm=>by
  have :=ha m hm
  have :=hpow m
  simp only at this⊢
  linarith
 have h1:G a≤∑m∈S,t+∑m∈B,t:=by
  simp only [hG]
  gcongr with m hm m hm
  ·refine max_le ?_ ht0.le
   have :=ha m hm
   have :=hpow m
   linarith
  ·rw [hB m hm,add_sub_cancel_left,abs_of_nonneg (hpow0 m)]
   exact hpow m
 rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at h1
 have h2:=hδG a haK
 have h3:((S.card:ℝ)+B.card)*t<δ:=by
  have hpos:(0:ℝ)<2*((S.card:ℝ)+B.card+1):=by positivity
  rw [lt_div_iff₀ hpos] at htδ
  nlinarith
 linarith
theorem Hn {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hbdd:Bornology.IsBounded (HW S u h))
  (hfac:A3 S u h):
  ∃(c0:Aa) (T:Finset (Finset ι)),(∀ m∈S,inner ℝ (u m) c0<h m)∧
   AM S u T∧(∀ i∈S,∃τ∈T,i∈τ)∧
   ∀τ∈T,∃x∈HW S u h,∀m∈τ,inner ℝ (u m) x=h m:=by
 have hSne:S.Nonempty:=by
  by_contra hS
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  have :HW S u h=Set.univ:=by ext x;simp [HW,hS]
  rw [this] at hbdd
  exact NormedSpace.unbounded_univ ℝ Aa hbdd
 obtain ⟨i0,hi0⟩:=hSne
 have hwit:∀i∈S,∃x∈HW S u h,inner ℝ (u i) x=h i∧
   ∀m∈S,m≠i→inner ℝ (u m) x<h m:=by
  intro i hi
  obtain ⟨x,hxi,hxo⟩:=hfac i hi
  refine ⟨x,fun m hm=>?_,hxi,hxo⟩
  by_cases hmi:m=i
  ·subst hmi;exact hxi.le
  ·exact (hxo m hm hmi).le
 obtain ⟨x0,hx0,-,-⟩:=hwit i0 hi0
 have hspan:=Ho hbdd hx0
 have hui0:u i0≠0:=by
  intro h0;have :=hu i0 hi0;rw [h0,norm_zero] at this;exact zero_ne_one this
 obtain ⟨j0,hj0,hj0pos⟩:=hspan (-u i0) (neg_ne_zero.2 hui0)
 have hij:i0≠j0:=by
  rintro rfl
  rw [inner_neg_left,real_inner_self_eq_norm_sq,hu i0 hi0] at hj0pos
  norm_num at hj0pos
 obtain ⟨c0,hc0⟩:=DE hfac hi0 hj0 hij
 set h':ι→ℝ:=fun m=>h m-inner ℝ (u m) c0 with hh'
 have hh'pos:∀m∈S,0<h' m:=fun m hm=>by simp only [hh'];linarith [hc0 m hm]
 have hshift:∀a m,inner ℝ (u m) (a+c0)=inner ℝ a (u m)+inner ℝ (u m) c0:=by
  intro a m;rw [inner_add_right,real_inner_comm]
 obtain ⟨kk,hk,hkinj⟩:∃kk:ι→ℕ,(∀ m,1≤kk m)∧Set.InjOn kk (S:Set ι):=by
  refine ⟨fun m=>if h:m∈S then (S.equivFin ⟨m,h⟩:ℕ)+1 else 1,
   fun m=>by dsimp only;split_ifs<;>omega,?_⟩
  intro m hm m' hm' h
  simp only [Finset.mem_coe] at hm hm'
  simp only [hm,hm',dif_pos,add_left_inj] at h
  have :=S.equivFin.injective (Fin.ext h)
  simpa using this
 set Good:ℝ→Finset ι→Prop:=fun t B=>
  ∃a,AU.A8 S u (fun m=>h' m+t^kk m) a∧
   ∀m∈B,m∈S→inner ℝ a (u m)=h' m+t^kk m with hGood
 have hev_ray:∀ᶠ t in 𝓝[>] (0:ℝ),∀i∈S,Good t {i}:=by
  rw [Filter.eventually_all_finset]
  intro i hi
  obtain ⟨x,-,hxi,hxo⟩:=hwit i hi
  refine AU.Cw hk (a0:=x-c0) ?_
   (AU.ER ⟨u i,?_⟩)
  ·intro m hm
   have e:inner ℝ (x-c0) (u m)=inner ℝ (u m) x-inner ℝ (u m) c0:=by
    rw [inner_sub_left,real_inner_comm x,real_inner_comm c0]
   refine ⟨fun hmB=>?_,fun hmB=>?_⟩
   ·rw [Finset.mem_singleton] at hmB;subst hmB
    rw [e,hxi]
   ·rw [Finset.mem_singleton] at hmB
    rw [e];simp only [hh'];linarith [hxo m hm hmB]
  ·rw [real_inner_self_eq_norm_sq,hu i hi];norm_num
 have hev_bad:∀ᶠ t in 𝓝[>] (0:ℝ),∀B∈S.powerset,
   (¬ ∃a,AU.A8 S u h' a∧∀m∈B,inner ℝ a (u m)=h' m)→
   ¬∃a,AU.A8 S u (fun m=>h' m+t^kk m) a∧
    ∀m∈B,inner ℝ a (u m)=h' m+t^kk m:=by
  rw [Filter.eventually_all_finset]
  intro B _
  by_cases hbad:∃a,AU.A8 S u h' a∧∀m∈B,inner ℝ a (u m)=h' m
  ·exact Filter.Eventually.of_forall fun _ h=>absurd hbad h
  ·filter_upwards [Cv hspan hk hbad] with t ht _
   exact ht
 obtain ⟨t,ht,hgen,hr,hb⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and
  ((AU.Ct (S:=S) (v:=u) (u:=h') hk hkinj).and
    (hev_ray.and hev_bad))).exists
 have ht0:(0:ℝ)<t:=ht
 set g:ι→ℝ:=fun m=>h' m+t^kk m with hg
 have hg0:∀m∈S,0≤g m:=fun m hm=>by
  have :=hh'pos m hm;have :0≤t^kk m:=by positivity
  simp only [hg];linarith
 refine ⟨c0,AU.cones S u g,hc0,AU.FF hgen hspan hg0,?_,?_⟩
 ·intro i hi
  obtain ⟨τ,hτ,hiτ⟩:=AU.D1 hgen hspan
   (Finset.singleton_subset_iff.2 hi) (hr i hi)
  exact ⟨τ,hτ,hiτ (Finset.mem_singleton_self i)⟩
 ·intro τ hτ
  have hτ':=hτ
  simp only [AU.cones,Finset.mem_filter] at hτ'
  obtain ⟨hτS,-,a,ha,hact⟩:=hτ'
  by_cases hgood:∃a,AU.A8 S u h' a∧∀m∈τ,inner ℝ a (u m)=h' m
  ·obtain ⟨b,hb1,hb2⟩:=hgood
   refine ⟨b+c0,fun m hm=>?_,fun m hm=>?_⟩
   ·rw [hshift];have :=hb1 m hm;simp only [hh'] at this;linarith
   ·rw [hshift,hb2 m hm];simp only [hh'];ring
  ·exfalso
   apply hb τ hτS hgood
   refine ⟨a,ha,fun m hm=>?_⟩
   rw [←hact] at hm
   exact (AU.G5.1 hm).2
end
end PolytopeFan
section FacetLinksProof
open scoped BigOperators Real
noncomputable section
open Classical Real Finset
variable {ι:Type*}
lemma H6 (a e d:Aa) (ha:inner ℝ a d=0) (he:inner ℝ e d=0):
  ‖BZ a e‖^2•d=inner ℝ (BZ a e) d•BZ a e:=by
 rw [Gm,←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq]
 rw [Ek] at ha he
 ext k
 simp only [PiLp.smul_apply,smul_eq_mul,Ek]
 fin_cases k
 ·simp only [Fin.zero_eta,Bf,Bb,Bd]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 0-
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 0)*ha+
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 0-(a 0*e 0+a 1*e 1+a 2*e 2)*a 0)*he
 ·simp only [Fin.mk_one,Bf,Bb,Bd]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 1-
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 1)*ha+
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 1-(a 0*e 0+a 1*e 1+a 2*e 2)*a 1)*he
 ·simp only [Fin.reduceFinMk,Bf,Bb,Bd]
  linear_combination ((e 0*e 0+e 1*e 1+e 2*e 2)*a 2-
   (a 0*e 0+a 1*e 1+a 2*e 2)*e 2)*ha+
   ((a 0*a 0+a 1*a 1+a 2*a 2)*e 2-(a 0*e 0+a 1*e 1+a 2*e 2)*a 2)*he
lemma EM {ui uj ub y : Aa} (hui : ‖ui‖ = 1) (huj : ‖uj‖ = 1) :
  (1 - inner ℝ ui uj ^ 2) * (inner ℝ ub y - inner ℝ ui ub * inner ℝ ui y) -
    (inner ℝ uj ub - inner ℝ ui uj * inner ℝ ui ub) * (inner ℝ uj y - inner ℝ ui uj * inner ℝ ui y) =
    JZ ui uj ub * JZ y ui uj := by
 have hA : inner ℝ ui ui = 1 := by rw [real_inner_self_eq_norm_sq, hui]; norm_num
 have hB : inner ℝ uj uj = 1 := by rw [real_inner_self_eq_norm_sq, huj]; norm_num
 rw [Ek] at hA hB
 simp only [Ek, JZ]
 linear_combination (-((uj 0 * uj 0 + uj 1 * uj 1 + uj 2 * uj 2) *
   (ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
   (uj 0 * y 0 + uj 1 * y 1 + uj 2 * y 2) * (ub 0 * uj 0 + ub 1 * uj 1 + ub 2 * uj 2))) * hA +
  (-((ub 0 * y 0 + ub 1 * y 1 + ub 2 * y 2) -
    (ui 0 * y 0 + ui 1 * y 1 + ui 2 * y 2) * (ub 0 * ui 0 + ub 1 * ui 1 + ub 2 * ui 2))) * hB
lemma CX {ui uj ub y:Aa} (hui:‖ui‖=1) (huj:‖uj‖=1) {θ:ℝ}
  (hs:Real.sin θ≠0) (hnd:inner ℝ ui uj^2<1) (hnd':inner ℝ ui ub^2<1)
  (hsin:Real.sin θ*(√(1-inner ℝ ui uj^2)* √(1-inner ℝ ui ub^2))=JZ ui uj ub)
  (hcos:Real.cos θ*(√(1-inner ℝ ui uj^2)* √(1-inner ℝ ui ub^2))=
    inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub):
  ((inner ℝ ub y-inner ℝ ui ub*inner ℝ ui y)/ √(1-inner ℝ ui ub^2)-
    (inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y)/ √(1-inner ℝ ui uj^2)*Real.cos θ)/
      Real.sin θ=JZ y ui uj/ √(1-inner ℝ ui uj^2):=by
 set sj:= √(1-inner ℝ ui uj^2) with hsj_def
 set sb:= √(1-inner ℝ ui ub^2) with hsb_def
 have hsj:0<sj:=Real.sqrt_pos.2 (by linarith)
 have hsb:0<sb:=Real.sqrt_pos.2 (by linarith)
 have hsj2:sj^2=1-inner ℝ ui uj^2:=Real.sq_sqrt (by linarith)
 have hV:JZ ui uj ub≠0:=by
  rw [←hsin];exact mul_ne_zero hs (mul_ne_zero hsj.ne' hsb.ne')
 have hsθ:Real.sin θ=JZ ui uj ub/(sj*sb):=by
  rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')];exact hsin
 have hcθ:Real.cos θ=(inner ℝ uj ub-inner ℝ ui uj*inner ℝ ui ub)/(sj*sb):=by
  rw [eq_div_iff (mul_ne_zero hsj.ne' hsb.ne')];exact hcos
 have key:=EM (ub:=ub) (y:=y) hui huj
 rw [←hsj2] at key
 rw [hsθ,hcθ]
 field_simp
 linear_combination key
lemma CW {ui uj ua y:Aa} (hui:‖ui‖=1) (huj:‖uj‖=1) {θ:ℝ}
  (hs:Real.sin θ≠0) (hnd:inner ℝ ui uj^2<1) (hnd':inner ℝ ui ua^2<1)
  (hsin:Real.sin θ*(√(1-inner ℝ ui ua^2)* √(1-inner ℝ ui uj^2))=JZ ui ua uj)
  (hcos:Real.cos θ*(√(1-inner ℝ ui ua^2)* √(1-inner ℝ ui uj^2))=
    inner ℝ ua uj-inner ℝ ui ua*inner ℝ ui uj):
  ((inner ℝ ua y-inner ℝ ui ua*inner ℝ ui y)/ √(1-inner ℝ ui ua^2)-
    (inner ℝ uj y-inner ℝ ui uj*inner ℝ ui y)/ √(1-inner ℝ ui uj^2)*Real.cos θ)/
      Real.sin θ=-JZ y ui uj/ √(1-inner ℝ ui uj^2):=by
 set sj:= √(1-inner ℝ ui uj^2) with hsj_def
 set sa:= √(1-inner ℝ ui ua^2) with hsa_def
 have hsj:0<sj:=Real.sqrt_pos.2 (by linarith)
 have hsa:0<sa:=Real.sqrt_pos.2 (by linarith)
 have hsj2:sj^2=1-inner ℝ ui uj^2:=Real.sq_sqrt (by linarith)
 have hV:JZ ui ua uj≠0:=by
  rw [←hsin];exact mul_ne_zero hs (mul_ne_zero hsa.ne' hsj.ne')
 have hsθ:Real.sin θ=JZ ui ua uj/(sa*sj):=by
  rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')];exact hsin
 have hcθ:Real.cos θ=(inner ℝ ua uj-inner ℝ ui ua*inner ℝ ui uj)/(sa*sj):=by
  rw [eq_div_iff (mul_ne_zero hsa.ne' hsj.ne')];exact hcos
 have key:=EM (ub:=ua) (y:=y) hui huj
 rw [←hsj2,real_inner_comm ua uj] at key
 have hswap:JZ ui uj ua=-JZ ui ua uj:=by unfold JZ;ring
 rw [hswap] at key
 rw [hsθ,hcθ]
 field_simp
 linear_combination key
lemma Di {S:Finset ι} {u:ι→Aa} {h:ι→ℝ} (hu:∀i∈S,‖u i‖=1)
  {i j a b:ι} (hi:i∈S) (hj:j∈S) (ha:a∈S) (hb:b∈S)
  (hnd:inner ℝ (u i) (u j)^2<1) {xm xp:Aa}
  (hxm:xm∈HW S u h) (hxmi:inner ℝ (u i) xm=h i) (hxmj:inner ℝ (u j) xm=h j)
  (hxma:inner ℝ (u a) xm=h a)
  (hxp:xp∈HW S u h) (hxpi:inner ℝ (u i) xp=h i) (hxpj:inner ℝ (u j) xp=h j)
  (hxpb:inner ℝ (u b) xp=h b)
  (hva:0<JZ (u i) (u a) (u j)) (hvb:0<JZ (u i) (u j) (u b)):
  Metric.diam (HL S u h i∩HL S u h j)=
    JZ (xp-xm) (u i) (u j)/ √(1-inner ℝ (u i) (u j)^2)∧
   0≤JZ (xp-xm) (u i) (u j)∧
   xp-xm=(JZ (xp-xm) (u i) (u j)/(1-inner ℝ (u i) (u j)^2))•
    BZ (u i) (u j):=by
 set A:=BZ (u i) (u j) with hA_def
 set s2:=1-inner ℝ (u i) (u j)^2 with hs2_def
 have hs2pos:0<s2:=by linarith
 have hA2:‖A‖^2=s2:=by rw [hA_def,Gm,hu i hi,hu j hj];ring
 have hperp:∀d,inner ℝ (u i) d=0→inner ℝ (u j) d=0→d=(inner ℝ A d/s2)•A:=by
  intro d h1 h2
  have :=H6 (u i) (u j) d h1 h2
  rw [←hA_def,hA2] at this
  rw [div_eq_inv_mul,mul_smul,←this,smul_smul,inv_mul_cancel₀ hs2pos.ne',one_smul]
 have hvolA:∀x,JZ x (u i) (u j)=inner ℝ A x:=by
  intro x;rw [hA_def,Ef];exact (Jf x (u i) (u j)).symm
 have hAb:inner ℝ (u b) A=JZ (u i) (u j) (u b):=by
  rw [real_inner_comm,hA_def,Ef]
 have hAa:inner ℝ (u a) A=-JZ (u i) (u a) (u j):=by
  rw [real_inner_comm,hA_def,Ef];unfold JZ;ring
 set W:=JZ (xp-xm) (u i) (u j) with hW_def
 have hd0:xp-xm=(W/s2)•A:=by
  rw [hW_def,hvolA]
  exact hperp _ (by rw [inner_sub_right,hxpi,hxmi,sub_self])
   (by rw [inner_sub_right,hxpj,hxmj,sub_self])
 have hWnn:0≤W:=by
  have h1:0≤ inner ℝ (u b) (xp-xm):=by
   rw [inner_sub_right,hxpb];linarith [hxm b hb]
  rw [hd0,inner_smul_right,hAb] at h1
  have :=nonneg_of_mul_nonneg_left h1 hvb
  exact (div_nonneg_iff.1 this).elim (fun h=>h.1) (fun h=>by linarith [h.2])
 have hseg:HL S u h i∩HL S u h j=segment ℝ xm xp:=by
  rw [segment_eq_image']
  ext y
  constructor
  ·rintro ⟨⟨hyK,hyi⟩,⟨-,hyj⟩⟩
   set μ:=inner ℝ A (y-xm)/s2 with hμ
   have hy:y-xm=μ•A:=hperp _ (by rw [inner_sub_right,hyi,hxmi,sub_self])
    (by rw [inner_sub_right,hyj,hxmj,sub_self])
   have hμ0:0≤μ:=by
    have h1:inner ℝ (u a) (y-xm)≤0:=by
     rw [inner_sub_right,hxma];linarith [hyK a ha]
    rw [hy,inner_smul_right,hAa] at h1
    nlinarith
   have hμ1:μ≤W/s2:=by
    have h1:inner ℝ (u b) (y-xp)≤0:=by
     rw [inner_sub_right,hxpb];linarith [hyK b hb]
    have :y-xp=(μ-W/s2)•A:=by
     rw [sub_smul,←hy,←hd0];abel
    rw [this,inner_smul_right,hAb] at h1
    nlinarith
   by_cases hW0:W=0
   ·refine ⟨0,⟨le_refl _,zero_le_one⟩,?_⟩
    have :μ=0:=by rw [hW0,zero_div] at hμ1;linarith
    rw [this,zero_smul,sub_eq_zero] at hy
    simp [hy]
   ·have hWpos:0<W/s2:=div_pos (lt_of_le_of_ne hWnn (Ne.symm hW0)) hs2pos
    refine ⟨μ/(W/s2),⟨div_nonneg hμ0 hWpos.le,(div_le_one hWpos).2 hμ1⟩,?_⟩
    simp only
    rw [hd0,smul_smul,div_mul_cancel₀ _ hWpos.ne',←hy]
    abel
  ·rintro ⟨t,⟨ht0,ht1⟩,rfl⟩
   have hlin:∀k,inner ℝ (u k) (xm+t•(xp-xm))=
     (1-t)*inner ℝ (u k) xm+t*inner ℝ (u k) xp:=by
    intro k;rw [inner_add_right,inner_smul_right,inner_sub_right];ring
   have hK:xm+t•(xp-xm)∈HW S u h:=by
    intro k hk
    rw [hlin]
    have :=hxm k hk;have :=hxp k hk
    nlinarith
   refine ⟨⟨hK,?_⟩,⟨hK,?_⟩⟩
   ·rw [hlin,hxmi,hxpi];ring
   ·rw [hlin,hxmj,hxpj];ring
 refine ⟨?_,hWnn,hd0⟩
 rw [hseg,←convexHull_pair,convexHull_diam,Metric.diam_pair,dist_comm,dist_eq_norm,hd0,
  norm_smul,Real.norm_of_nonneg (div_nonneg hWnn hs2pos.le)]
 have hAn:‖A‖= √s2:=by rw [←hA2,Real.sqrt_sq (norm_nonneg _)]
 rw [hAn]
 have hsq: √s2^2=s2:=Real.sq_sqrt hs2pos.le
 have hsqpos:0< √s2:=Real.sqrt_pos.2 hs2pos
 rw [eq_div_iff hsqpos.ne',mul_assoc,←sq,hsq,div_mul_cancel₀ _ hs2pos.ne']
lemma Gt {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hfac:A3 S u h) (hu:∀i∈S,‖u i‖=1) {k a b:ι} (hk:k∈S)
  (ha:a∈S) (hb:b∈S) (hka:k≠a) (hkb:k≠b) {α β:ℝ} (hα:0≤α) (hβ:0≤β)
  (hcomb:u k=α•u a+β•u b) {y:Aa} (hyk:inner ℝ (u k) y=h k)
  (hya:inner ℝ (u a) y=h a) (hyb:inner ℝ (u b) y=h b):False:=by
 obtain ⟨x,hxk,hxo⟩:=hfac k hk
 have hxa:=hxo a ha (Ne.symm hka)
 have hxb:=hxo b hb (Ne.symm hkb)
 have e1:inner ℝ (u k) x=α*inner ℝ (u a) x+β*inner ℝ (u b) x:=by
  rw [hcomb,inner_add_left,real_inner_smul_left,real_inner_smul_left]
 have e2:h k=α*h a+β*h b:=by
  rw [←hyk,←hya,←hyb,hcomb,inner_add_left,real_inner_smul_left,real_inner_smul_left]
 have hne:α≠0∨β≠0:=by
  by_contra hc
  push_neg at hc
  have :=hu k hk
  rw [hcomb,hc.1,hc.2,zero_smul,zero_smul,add_zero,norm_zero] at this
  exact zero_ne_one this
 rcases hne with h1 | h1
 ·have :0<α:=lt_of_le_of_ne hα (Ne.symm h1)
  nlinarith
 ·have :0<β:=lt_of_le_of_ne hβ (Ne.symm h1)
  nlinarith
lemma Dj {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hfac:A3 S u h) {i j a b:ι} (hi:i∈S)
  (hj:j∈S) (ha:a∈S) (hb:b∈S) (hji:j≠i) (hja:j≠a) (hjb:j≠b)
  (hai:a≠i) (hbi:b≠i) (hV:JZ (u i) (u a) (u b)≠0) {x:Aa}
  (hx:x∈HW S u h) (hxi:inner ℝ (u i) x=h i) (hxa:inner ℝ (u a) x=h a)
  (hxb:inner ℝ (u b) x=h b) {γ α β:ℝ} (hα:0≤α) (hβ:0≤β)
  (hcomb:u j=γ•u i+α•u a+β•u b):
  (HL S u h i∩HL S u h j).Subsingleton:=by
 have hlin:∀y,inner ℝ (u j) y=
   γ*inner ℝ (u i) y+α*inner ℝ (u a) y+β*inner ℝ (u b) y:=by
  intro y
  rw [hcomb,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
   real_inner_smul_left]
 have key:∀y∈HL S u h i∩HL S u h j,
   α*(h a-inner ℝ (u a) y)=0∧β*(h b-inner ℝ (u b) y)=0:=by
  rintro y ⟨⟨hyK,hyi⟩,⟨-,hyj⟩⟩
  have h1:=hlin y
  have h2:=hlin x
  have h3:=hx j hj
  have h4:0≤α*(h a-inner ℝ (u a) y):=mul_nonneg hα (by linarith [hyK a ha])
  have h5:0≤β*(h b-inner ℝ (u b) y):=mul_nonneg hβ (by linarith [hyK b hb])
  rw [hyj,hyi] at h1
  rw [hxi,hxa,hxb] at h2
  constructor<;>nlinarith
 rintro y1 hy1 y2 hy2
 obtain ⟨⟨hy1K,hy1i⟩,⟨-,hy1j⟩⟩:=hy1
 obtain ⟨⟨hy2K,hy2i⟩,⟨-,hy2j⟩⟩:=hy2
 have k1:=key y1 ⟨⟨hy1K,hy1i⟩,⟨hy1K,hy1j⟩⟩
 have k2:=key y2 ⟨⟨hy2K,hy2i⟩,⟨hy2K,hy2j⟩⟩
 by_cases hα0:α=0<;>by_cases hβ0:β=0
 ·
  exfalso
  rw [hα0,hβ0,zero_smul,zero_smul,add_zero,add_zero] at hcomb
  by_cases hγ:0≤γ
  ·exact Gt hfac hu hj hi hi hji hji hγ (le_refl 0)
    (by rw [hcomb,zero_smul,add_zero]) hy1j hy1i hy1i
  ·push_neg at hγ
   obtain ⟨w,hwi,hwo⟩:=hfac i hi
   have hw:=hwo j hj hji
   rw [hcomb,real_inner_smul_left,hwi] at hw
   rw [hcomb,real_inner_smul_left,hy1i] at hy1j
   linarith
 ·
  exfalso
  have hβp:0<β:=lt_of_le_of_ne hβ (Ne.symm hβ0)
  have hy1b:inner ℝ (u b) y1=h b:=by
   have :=k1.2
   rcases mul_eq_zero.1 this with h | h
   ·exact absurd h hβ0
   ·linarith
  rw [hα0,zero_smul,add_zero] at hcomb
  by_cases hγ:0≤γ
  ·exact Gt hfac hu hj hi hb hji hjb hγ hβ hcomb hy1j hy1i hy1b
  ·push_neg at hγ
   refine Gt hfac hu hb hj hi (Ne.symm hjb) hbi (α:=1/β) (β:=-γ/β)
    (by positivity) (div_nonneg (by linarith) hβ) ?_ hy1b hy1j hy1i
   rw [hcomb,smul_add,smul_smul,smul_smul,one_div,inv_mul_cancel₀ hβ0,one_smul,
    add_comm,←add_assoc,←add_smul]
   have :-γ/β+β⁻¹*γ=0:=by field_simp;ring
   rw [this,zero_smul,zero_add]
 ·
  exfalso
  have hαp:0<α:=lt_of_le_of_ne hα (Ne.symm hα0)
  have hy1a:inner ℝ (u a) y1=h a:=by
   have :=k1.1
   rcases mul_eq_zero.1 this with h | h
   ·exact absurd h hα0
   ·linarith
  rw [hβ0,zero_smul,add_zero] at hcomb
  by_cases hγ:0≤γ
  ·exact Gt hfac hu hj hi ha hji hja hγ hα hcomb hy1j hy1i hy1a
  ·push_neg at hγ
   refine Gt hfac hu ha hj hi (Ne.symm hja) hai (α:=1/α) (β:=-γ/α)
    (by positivity) (div_nonneg (by linarith) hα) ?_ hy1a hy1j hy1i
   rw [hcomb,smul_add,smul_smul,smul_smul,one_div,inv_mul_cancel₀ hα0,one_smul,
    add_comm,←add_assoc,←add_smul]
   have :-γ/α+α⁻¹*γ=0:=by field_simp;ring
   rw [this,zero_smul,zero_add]
 ·
  have ha1:inner ℝ (u a) y1=h a:=by
   rcases mul_eq_zero.1 k1.1 with h | h
   ·exact absurd h hα0
   ·linarith
  have ha2:inner ℝ (u a) y2=h a:=by
   rcases mul_eq_zero.1 k2.1 with h | h
   ·exact absurd h hα0
   ·linarith
  have hb1:inner ℝ (u b) y1=h b:=by
   rcases mul_eq_zero.1 k1.2 with h | h
   ·exact absurd h hβ0
   ·linarith
  have hb2:inner ℝ (u b) y2=h b:=by
   rcases mul_eq_zero.1 k2.2 with h | h
   ·exact absurd h hβ0
   ·linarith
  set d:=y2-y1 with hd
  have hdi:inner ℝ (u i) d=0:=by rw [hd,inner_sub_right,hy1i,hy2i,sub_self]
  have hda:inner ℝ (u a) d=0:=by rw [hd,inner_sub_right,ha1,ha2,sub_self]
  have hdb:inner ℝ (u b) d=0:=by rw [hd,inner_sub_right,hb1,hb2,sub_self]
  have hp:=H6 (u i) (u a) d hdi hda
  have hAb:inner ℝ (u b) (BZ (u i) (u a))=JZ (u i) (u a) (u b):=by
   rw [real_inner_comm,Ef]
  have h1:=congrArg (fun v=>inner ℝ (u b) v) hp
  simp only [inner_smul_right,hdb,mul_zero,hAb] at h1
  have h2:inner ℝ (BZ (u i) (u a)) d=0:=by
   rcases mul_eq_zero.1 h1.symm with h | h
   ·exact h
   ·exact absurd h hV
  rw [h2,zero_smul] at hp
  have hA:BZ (u i) (u a)≠0:=by
   intro h0;rw [h0,inner_zero_right] at hAb;exact hV hAb.symm
  have hA2:‖BZ (u i) (u a)‖^2≠0:=by positivity
  have :=(smul_eq_zero.1 hp).resolve_left hA2
  rw [hd,sub_eq_zero] at this
  exact this.symm
lemma Eg (a b v:Aa):
  inner ℝ (BZ a b) (BZ a v)=
   inner ℝ a a*inner ℝ b v-inner ℝ a v*inner ℝ a b:=by
 simp only [Ek,Bf,Bb,Bd];ring
lemma GR {k m:ℕ} (hm:m<k):((m+1) % k+k-1) % k=m:=by
 rcases Nat.lt_or_ge (m+1) k with h | h
 ·rw [Nat.mod_eq_of_lt h,show m+1+k-1=m+k by omega,Nat.add_mod_right,
   Nat.mod_eq_of_lt hm]
 ·have :m+1=k:=by omega
  rw [this,Nat.mod_self,show 0+k-1=m by omega,Nat.mod_eq_of_lt hm]
lemma Iz {k m:ℕ} (hm:m<k):((m+k-1) % k+1) % k=m:=by
 have hk:0<k:=by omega
 rcases Nat.eq_zero_or_pos m with h0 | hpos
 ·subst h0
  rw [show 0+k-1=k-1 by omega,Nat.mod_eq_of_lt (show k-1<k by omega),
   Nat.sub_add_cancel hk,Nat.mod_self]
 ·rw [show m+k-1=(m-1)+k by omega,Nat.add_mod_right,
   Nat.mod_eq_of_lt (by omega:m-1<k),Nat.sub_add_cancel hpos,Nat.mod_eq_of_lt hm]
lemma J7 (k:ℕ) (G:ℕ→ℝ):
  ∑m∈range k,G ((m+k-1) % k)=∑m∈range k,G m:=by
 rw [←J9 k (fun m=>G ((m+k-1) % k))]
 refine Finset.sum_congr rfl fun m hm=>?_
 rw [GR (Finset.mem_range.1 hm)]
lemma HP (k:ℕ) (θ p:ℕ→ℝ):HN k θ p=HI k θ p p:=by
 unfold HN HI
 refine Finset.sum_congr rfl fun m _=>?_
 unfold CE CB
 ring
lemma Dh {S:Finset ι} {u:ι→Aa} {h:ι→ℝ} (hu:∀i∈S,‖u i‖=1)
  (hfac:A3 S u h) {i:ι} (hi:i∈S) (c0:Aa) {k:ℕ}
  {nbr:ι→ℕ→ι} {θ:ℕ→ℝ} (hk:0<k) (x:ℕ→Aa)
  (hxi:∀m<k,inner ℝ (u i) (x m)=h i)
  (hxj:∀m<k,inner ℝ (u (nbr i m)) (x m)=h (nbr i m))
  (hxb:∀m<k,inner ℝ (u (nbr i ((m+1) % k))) (x m)=h (nbr i ((m+1) % k)))
  (hmem:∀m<k,nbr i m∈S.erase i)
  (hnd:∀m<k,inner ℝ (u i) (u (nbr i m))^2<1)
  (hlen:∀m<k,CS k θ (Fs u nbr i (fun l=>h l-inner ℝ (u l) c0)) m=
    JZ (x m-x ((m+k-1) % k)) (u i) (u (nbr i m))/
     √(1-inner ℝ (u i) (u (nbr i m))^2))
  (hW:∀m<k,0≤JZ (x m-x ((m+k-1) % k)) (u i) (u (nbr i m)))
  (hdir:∀m<k,x m-x ((m+k-1) % k)=
    (JZ (x m-x ((m+k-1) % k)) (u i) (u (nbr i m))/
      (1-inner ℝ (u i) (u (nbr i m))^2))•BZ (u i) (u (nbr i m)))
  (hsec:∀d:Aa,∃m<k,∃γ α β:ℝ,0≤α∧0≤β∧
    d=γ•u i+α•u (nbr i m)+β•u (nbr i ((m+1) % k))):
  0<HN k θ (Fs u nbr i (fun l=>h l-inner ℝ (u l) c0)):=by
 set h':ι→ℝ:=fun l=>h l-inner ℝ (u l) c0 with hh'
 set p:=Fs u nbr i h' with hp
 have haa:inner ℝ (u i) (u i)=1:=by rw [real_inner_self_eq_norm_sq,hu i hi];norm_num
 obtain ⟨w,hwi,hwo⟩:=hfac i hi
 set v:=w-c0 with hv
 set z:=BZ (u i) v with hz
 set c:ℕ→ℝ:=fun m=>inner ℝ (u i) (u (nbr i m)) with hc
 set W:ℕ→ℝ:=fun m=>JZ (x m-x ((m+k-1) % k)) (u i) (u (nbr i m)) with hWdef
 set lam:ℕ→ℝ:=fun m=>W m/(1-c m^2) with hlam
 have hs2:∀m<k,0<1-c m^2:=fun m hm=>by simp only [hc];linarith [hnd m hm]
 have hjS:∀m<k,nbr i m∈S:=fun m hm=>(Finset.mem_erase.1 (hmem m hm)).2
 have hji:∀m<k,nbr i m≠i:=fun m hm=>(Finset.mem_erase.1 (hmem m hm)).1
 have hgap:∀m<k,0<h (nbr i m)-inner ℝ (u (nbr i m)) w:=fun m hm=>by
  have :=hwo (nbr i m) (hjS m hm) (hji m hm);linarith
 have hterm:∀m<k,CS k θ p m*p m=
   lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w)+
    inner ℝ (x m-x ((m+k-1) % k)) z:=by
  intro m hm
  have hsq: √(1-c m^2)^2=1-c m^2:=Real.sq_sqrt (hs2 m hm).le
  have hspos:0< √(1-c m^2):=Real.sqrt_pos.2 (hs2 m hm)
  have hz':inner ℝ (x m-x ((m+k-1) % k)) z=
    lam m*(inner ℝ (u (nbr i m)) v-c m*inner ℝ (u i) v):=by
   rw [hdir m hm,real_inner_smul_left,hz,Eg,haa]
   simp only [hlam,hWdef,hc]
   ring
  rw [hlen m hm,hz']
  have e2:lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w)+
    lam m*(inner ℝ (u (nbr i m)) v-c m*inner ℝ (u i) v)=
    lam m*(h' (nbr i m)-c m*h' i):=by
   simp only [hh',hv,inner_sub_right,hwi];ring
  rw [e2]
  show W m/ √(1-c m^2)*((h' (nbr i m)-c m*h' i)/ √(1-c m^2))=
   lam m*(h' (nbr i m)-c m*h' i)
  rw [div_mul_div_comm,←sq,hsq]
  simp only [hlam]
  ring
 have hsumz:∑m∈range k,inner ℝ (x m-x ((m+k-1) % k)) z=0:=by
  simp only [inner_sub_left,Finset.sum_sub_distrib]
  rw [J7 k (fun m=>inner ℝ (x m) z),sub_self]
 have hpf:HN k θ p=
   ∑m∈range k,lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w):=by
  rw [HP,HJ,
   Finset.sum_congr rfl fun m hm=>hterm m (Finset.mem_range.1 hm),Finset.sum_add_distrib,
   hsumz,add_zero]
 have hlam0:∀m<k,0≤lam m:=fun m hm=>div_nonneg (hW m hm) (hs2 m hm).le
 rw [hpf]
 by_contra hcon
 push_neg at hcon
 have hzero:∀m<k,lam m=0:=by
  intro m hm
  have hle:=Finset.sum_eq_zero_iff_of_nonneg
   (s:=range k) (f:=fun m=>lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w))
   (fun m hm=>mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
  have hsum0:∑m∈range k,lam m*(h (nbr i m)-inner ℝ (u (nbr i m)) w)=0:=
   le_antisymm hcon (Finset.sum_nonneg fun m hm=>
    mul_nonneg (hlam0 m (Finset.mem_range.1 hm)) (hgap m (Finset.mem_range.1 hm)).le)
  have :=hle.1 hsum0 m (Finset.mem_range.2 hm)
  rcases mul_eq_zero.1 this with h1 | h1
  ·exact h1
  ·exact absurd h1 (hgap m hm).ne'
 have hstep:∀m<k,x m=x ((m+k-1) % k):=by
  intro m hm
  have :=hdir m hm
  have h0:W m/(1-c m^2)=0:=hzero m hm
  simp only [hWdef,hc] at h0
  rw [h0,zero_smul,sub_eq_zero] at this
  exact this
 have hall:∀m<k,x m=x 0:=by
  intro m
  induction m with
  | zero=>intro _;rfl
  | succ n ih=>
    intro hn
    rw [hstep (n+1) hn,show n+1+k-1=n+k by omega,Nat.add_mod_right,
     Nat.mod_eq_of_lt (by omega:n<k)]
    exact ih (by omega)
 obtain ⟨m,hm,γ,α,β,hα,hβ,hd⟩:=hsec (w-x 0)
 have hm1:(m+1) % k<k:=Nat.mod_lt _ hk
 have hda:inner ℝ (u (nbr i m)) (w-x 0)<0:=by
  rw [inner_sub_right,←hall m hm,hxj m hm];linarith [hgap m hm]
 have hdb:inner ℝ (u (nbr i ((m+1) % k))) (w-x 0)<0:=by
  rw [inner_sub_right,←hall m hm,hxb m hm];linarith [hgap _ hm1]
 have hdi:inner ℝ (u i) (w-x 0)=0:=by
  rw [inner_sub_right,hwi,hxi 0 hk,sub_self]
 have hnorm:‖w-x 0‖^2=α*inner ℝ (u (nbr i m)) (w-x 0)+
   β*inner ℝ (u (nbr i ((m+1) % k))) (w-x 0):=by
  rw [←real_inner_self_eq_norm_sq]
  conv_lhs=>arg 2;rw [hd]
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
   real_inner_smul_left,hdi]
  ring
 have h1:‖w-x 0‖^2≤0:=by
  rw [hnorm]
  have :=mul_nonpos_of_nonneg_of_nonpos hα hda.le
  have :=mul_nonpos_of_nonneg_of_nonpos hβ hdb.le
  linarith
 have h2:w-x 0=0:=by
  have :=sq_nonneg ‖w-x 0‖
  exact norm_eq_zero.1 (by nlinarith)
 rw [h2,inner_zero_right] at hda
 exact lt_irrefl _ hda
lemma Jp (a b c d:Aa):JZ (a-b) c d=JZ a c d-JZ b c d:=by
 simp only [JZ,PiLp.sub_apply];ring
theorem Hm {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hbdd:Bornology.IsBounded (HW S u h))
  (hfac:A3 S u h):
  ∃h':ι→ℝ,(∀ i∈S,0<h' i)∧
   ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)),
    (∀ i∈S,Ah (k i) (θ i))∧AN S u k nbr θ T∧
    (∀ i∈S,∀m<k i,nbr i m∈S.erase i)∧
    (∀ i∈S,∀m<k i,∀m'<k i,nbr i m=nbr i m'→m=m')∧
    (∀ i∈S,∀m<k i,CS (k i) (θ i) (Fs u nbr i h') m=
      Metric.diam (HL S u h i∩HL S u h (nbr i m)))∧
    (∀ i∈S,∀j∈S.erase i,(∀ m<k i,nbr i m≠j)→
      Metric.diam (HL S u h i∩HL S u h j)=0)∧
    (∀ i∈S,0<HN (k i) (θ i) (Fs u nbr i h')):=by
 obtain ⟨c0,T,hc0,hfan,hused,hvert⟩:=Hn hu hbdd hfac
 choose! vx hvxK hvx using hvert
 obtain ⟨k,nbr,θ,T',hval,hL,hmem,hinj,hcone,hpos,hsec⟩:=hfan.DH hu hused
 set h':ι→ℝ:=fun l=>h l-inner ℝ (u l) c0 with hh'
 set X:ι→ℕ→Aa:=fun i m=>vx {i,nbr i m,nbr i ((m+1) % k i)} with hX
 have hkpos:∀i∈S,0<k i:=fun i hi=>by have :=(hval i hi).three_le;omega
 have hm1:∀i∈S,∀m<k i,(m+1) % k i<k i:=fun i hi m _=>
  Nat.mod_lt _ (hkpos i hi)
 have hXK:∀i∈S,∀m<k i,X i m∈HW S u h:=fun i hi m hm=>
  hvxK _ (hcone i hi m hm)
 have hXi:∀i∈S,∀m<k i,inner ℝ (u i) (X i m)=h i:=fun i hi m hm=>
  hvx _ (hcone i hi m hm) i (by simp)
 have hXj:∀i∈S,∀m<k i,inner ℝ (u (nbr i m)) (X i m)=h (nbr i m):=fun i hi m hm=>
  hvx _ (hcone i hi m hm) _ (by simp)
 have hXb:∀i∈S,∀m<k i,inner ℝ (u (nbr i ((m+1) % k i))) (X i m)=
  h (nbr i ((m+1) % k i)):=fun i hi m hm=>hvx _ (hcone i hi m hm) _ (by simp)
 have hnS:∀i∈S,∀m<k i,nbr i m∈S:=fun i hi m hm=>
  (Finset.mem_erase.1 (hmem i hi m hm)).2
 have hlink:∀i∈S,∀l (y:Aa),inner ℝ (u i) y=h i→inner ℝ (u (nbr i l)) y=
   h (nbr i l)→Fs u nbr i h' l=
     (inner ℝ (u (nbr i l)) (y-c0)-inner ℝ (u i) (u (nbr i l))*inner ℝ (u i) (y-c0))/
       √(1-inner ℝ (u i) (u (nbr i l))^2):=by
  intro i hi l y hyi hyl
  simp only [Fs,hh',inner_sub_right,hyi,hyl]
 have hE:∀i∈S,∀m<k i,
   CS (k i) (θ i) (Fs u nbr i h') m=
    JZ (X i m-X i ((m+k i-1) % k i)) (u i) (u (nbr i m))/
     √(1-inner ℝ (u i) (u (nbr i m))^2)∧
   Metric.diam (HL S u h i∩HL S u h (nbr i m))=
    JZ (X i m-X i ((m+k i-1) % k i)) (u i) (u (nbr i m))/
     √(1-inner ℝ (u i) (u (nbr i m))^2)∧
   0≤JZ (X i m-X i ((m+k i-1) % k i)) (u i) (u (nbr i m))∧
   X i m-X i ((m+k i-1) % k i)=
     (JZ (X i m-X i ((m+k i-1) % k i)) (u i) (u (nbr i m))/
       (1-inner ℝ (u i) (u (nbr i m))^2))•BZ (u i) (u (nbr i m)):=by
  intro i hi m hm
  set mp:=(m+k i-1) % k i with hmp_def
  have hmp:mp<k i:=Nat.mod_lt _ (hkpos i hi)
  have hmpm:(mp+1) % k i=m:=Iz hm
  have hva:0<JZ (u i) (u (nbr i mp)) (u (nbr i m)):=by
   have :=hpos i hi mp hmp;rwa [hmpm] at this
  have hvb:=hpos i hi m hm
  have hXmpj:inner ℝ (u (nbr i m)) (X i mp)=h (nbr i m):=by
   have :=hXb i hi mp hmp;rwa [hmpm] at this
  obtain ⟨hdiam,hW,hdir⟩:=Di hu hi (hnS i hi m hm) (hnS i hi mp hmp)
   (hnS i hi _ (hm1 i hi m hm)) (hL.nondeg i hi m hm) (hXK i hi mp hmp) (hXi i hi mp hmp)
   hXmpj (hXj i hi mp hmp) (hXK i hi m hm) (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm)
   hva hvb
  refine ⟨?_,hdiam,hW,hdir⟩
  have t2:(Fs u nbr i h' ((m+1) % k i)-
    Fs u nbr i h' m*Real.cos (θ i m))/Real.sin (θ i m)=
    JZ (X i m-c0) (u i) (u (nbr i m))/ √(1-inner ℝ (u i) (u (nbr i m))^2):=by
   rw [hlink i hi _ (X i m) (hXi i hi m hm) (hXb i hi m hm),
    hlink i hi m (X i m) (hXi i hi m hm) (hXj i hi m hm)]
   exact CX (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi m hm)
    (hL.nondeg i hi m hm) (hL.nondeg i hi _ (hm1 i hi m hm)) (hL.sin_eq i hi m hm)
    (hL.cos_eq i hi m hm)
  have t1:(Fs u nbr i h' mp-Fs u nbr i h' m*Real.cos (θ i mp))/
    Real.sin (θ i mp)=
    -JZ (X i mp-c0) (u i) (u (nbr i m))/ √(1-inner ℝ (u i) (u (nbr i m))^2):=by
   rw [hlink i hi mp (X i mp) (hXi i hi mp hmp) (hXj i hi mp hmp),
    hlink i hi m (X i mp) (hXi i hi mp hmp) hXmpj]
   have hs:=hL.sin_eq i hi mp hmp
   have hc:=hL.cos_eq i hi mp hmp
   rw [hmpm] at hs hc
   exact CW (hu i hi) (hu _ (hnS i hi m hm)) (hL.sin_ne i hi mp hmp)
    (hL.nondeg i hi m hm) (hL.nondeg i hi mp hmp) hs hc
  unfold CS
  rw [←hmp_def,t1,t2,Jp (X i m) (X i mp)]
  rw [Jp (X i m) c0,Jp (X i mp) c0]
  ring
 refine ⟨h',fun i hi=>by simp only [hh'];linarith [hc0 i hi],k,nbr,θ,T',hval,hL,hmem,
  hinj,fun i hi m hm=>(hE i hi m hm).1.trans (hE i hi m hm).2.1.symm,?_,?_⟩
 ·intro i hi j hj hnot
  obtain ⟨hji,hjS⟩:=Finset.mem_erase.1 hj
  obtain ⟨m,hm,γ,α,β,hα,hβ,hcomb⟩:=hsec i hi (u j)
  have hb:=hm1 i hi m hm
  apply Metric.diam_subsingleton
  exact Dj hu hfac hi hjS (hnS i hi m hm) (hnS i hi _ hb) hji
   (Ne.symm (hnot m hm)) (Ne.symm (hnot _ hb)) (Finset.mem_erase.1 (hmem i hi m hm)).1
   (Finset.mem_erase.1 (hmem i hi _ hb)).1 (hpos i hi m hm).ne' (hXK i hi m hm)
   (hXi i hi m hm) (hXj i hi m hm) (hXb i hi m hm) hα hβ hcomb
 ·intro i hi
  exact Dh hu hfac hi c0 (hkpos i hi) (X i) (hXi i hi) (hXj i hi) (hXb i hi)
   (hmem i hi) (hL.nondeg i hi) (fun m hm=>(hE i hi m hm).1)
   (fun m hm=>(hE i hi m hm).2.2.1) (fun m hm=>(hE i hi m hm).2.2.2) (hsec i hi)
end
end FacetLinksProof
section FanTheorem
open scoped BigOperators
noncomputable section
open Classical
variable {ι:Type*}
theorem GW {S:Finset ι} {W:ι→ι→ℝ}
  (happrox:∀ε>0,∃M:ι→ι→ℝ,AP S M∧
    ∀i∈S,∀j∈S, |M i j-W i j| <ε):
  AP S W:=by
 intro f g hneg
 obtain ⟨hA,hD⟩:=EN hneg
 choose M hM hMW using fun n:ℕ=>happrox (1/((n:ℝ)+1)) (by positivity)
 have hconv:∀i∈S,∀j∈S,
   Filter.Tendsto (fun n=>M n i j) Filter.atTop (nhds (W i j)):=by
  intro i hi j hj
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩:=exists_nat_one_div_lt hε
  refine ⟨N,fun n hn=>?_⟩
  rw [Real.dist_eq]
  calc |M n i j-W i j| <1/((n:ℝ)+1):=hMW n i hi j hj
   _≤1/((N:ℝ)+1):=by
     gcongr
   _<ε:=hN
 have hbil:∀p q:ι→ℝ,Filter.Tendsto (fun n=>Au S (M n) p q) Filter.atTop
   (nhds (Au S W p q)):=by
  intro p q
  unfold Au
  refine tendsto_finset_sum _ fun i hi=>tendsto_finset_sum _ fun j hj=>?_
  exact ((hconv i hi j hj).mul tendsto_const_nhds).mul tendsto_const_nhds
 have hAt:=hbil f f
 have hCt:=hbil g g
 have hBt:=(hbil f g).add (hbil g f)
 have hDt:=((tendsto_const_nhds (x:=(4:ℝ))).mul hAt |>.mul hCt).sub (hBt.pow 2)
 have e1:=hAt.eventually (gt_mem_nhds hA)
 have e2:=hDt.eventually (lt_mem_nhds hD)
 obtain ⟨n,hn1,hn2⟩:=(e1.and e2).exists
 apply hM n f g
 intro a b hab
 rw [Hr]
 have :=Aw hn1 hn2 a b hab
 linarith
theorem GY {S:Finset ι} {W:ι→ι→ℝ} (r:ι→ℝ)
  (hr:∀i∈S,r i≠0) (h:AP S (fun i j=>r i*W i j*r j)):
  AP S W:=by
 intro f g hneg
 apply h (fun i=>f i/r i) (fun i=>g i/r i)
 intro a b hab
 have :=hneg a b hab
 convert this using 1
 unfold Hq
 refine Finset.sum_congr rfl fun i hi=>Finset.sum_congr rfl fun j hj=>?_
 have hri:=hr i hi
 have hrj:=hr j hj
 field_simp
theorem He {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hbdd:Bornology.IsBounded (HW S u h))
  (hfac:A3 S u h):
  ∀U⊆S,U.Nonempty→U≠S→∃i∈U,∃j∈S,j∉U∧Hd S u h i j<0:=
 Hf hu hbdd hfac
theorem Hl {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hbdd:Bornology.IsBounded (HW S u h))
  (hfac:A3 S u h):
  ∃h':ι→ℝ,(∀ i∈S,0<h' i)∧
   ∃(k:ι→ℕ) (nbr:ι→ℕ→ι) (θ:ι→ℕ→ℝ) (T:Finset (ι×ι×ι)),
    (∀ i∈S,Ah (k i) (θ i))∧AN S u k nbr θ T∧
    (∀ i∈S,∀m<k i,nbr i m∈S.erase i)∧
    (∀ i∈S,∀m<k i,∀m'<k i,nbr i m=nbr i m'→m=m')∧
    (∀ i∈S,∀m<k i,CS (k i) (θ i) (Fs u nbr i h') m=
      Metric.diam (HL S u h i∩HL S u h (nbr i m)))∧
    (∀ i∈S,∀j∈S.erase i,(∀ m<k i,nbr i m≠j)→
      Metric.diam (HL S u h i∩HL S u h j)=0)∧
    (∀ i∈S,0<HN (k i) (θ i) (Fs u nbr i h')):=
 Hm hu hbdd hfac
theorem Hk {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hbdd:Bornology.IsBounded (HW S u h))
  (hfac:A3 S u h):
  ∃h':ι→ℝ,(∀ i∈S,0<h' i)∧
   ∃(k:ι→ℕ) (θ:ι→ℕ→ℝ) (G:ι→(ι→ℝ)→ℕ→ℝ),
    (∀ i∈S,Ah (k i) (θ i))∧
    (∀ f:ι→ℝ,∀i∈S,-∑ j∈S,Hd S u h i j*f j=
      HI (k i) (θ i) (G i h') (G i f))∧
    (∀ f:ι→ℝ,-Hq S (Hd S u h) f=
      ∑i∈S,h' i*HN (k i) (θ i) (G i f))∧
    (∀ i∈S,0<HN (k i) (θ i) (G i h')):=by
 obtain ⟨h',hh',k,nbr,θ,T,hθ,hL,hmem,hinj,hlen,hzero,harea⟩:=
  Hl hu hbdd hfac
 have hrow:∀f:ι→ℝ,∀i∈S,-∑ j∈S,Hd S u h i j*f j=
   HI (k i) (θ i) (Fs u nbr i h') (Fs u nbr i f):=
  fun f i hi=>Dg h' hi (hmem i hi) (hinj i hi) (hlen i hi) (hzero i hi) f
 exact ⟨h',hh',k,θ,fun i f=>Fs u nbr i f,hθ,hrow,
  Df hL _ h' hrow,harea⟩
theorem Hg {S:Finset ι} {u:ι→Aa} {h:ι→ℝ}
  (hu:∀i∈S,‖u i‖=1) (hbdd:Bornology.IsBounded (HW S u h))
  (hfac:A3 S u h):
  AP S (Hd S u h):=by
 obtain ⟨h',hh',k,θ,G,hθ,hrow,hsym,harea⟩:=Hk hu hbdd hfac
 exact GZ (Hj S u h)
  (fun i _ j _ hij=>Hh S u h hij)
  (He hu hbdd hfac) h' hh' k θ hθ G hrow hsym harea
theorem Du {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)}
  (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1) (hused:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0)
  (hsupp:∀i∈S,∀j∈S,i≠j→W i j≠0→A4 T i j)
  (hker:∀i∈S,∑j∈S,W i j•u j=0):
  ∃(g:Finset ι→Aa) (h:ι→ℝ),A7 S u T W g h:=by
 obtain ⟨g,hg⟩:=Ds hfan hused hWs hsupp hker
 obtain ⟨h,hs⟩:=hg.Dr hfan hu hused hneg
 exact ⟨g,h,hs⟩
theorem Dt {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)}
  (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1)
  (hinj:∀i∈S,∀j∈S,u i=u j→i=j) (hused:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0)
  (hsupp:∀i∈S,∀j∈S,i≠j→W i j≠0→A4 T i j)
  (hker:∀i∈S,∑j∈S,W i j•u j=0):
  ∀ε>0,∃h:ι→ℝ,Bornology.IsBounded (HW S u h)∧A3 S u h∧
   ∀i∈S,∀j∈S, |Hd S u h i j-W i j| <ε:=by
 obtain ⟨g,h,hs⟩:=Du hfan hu hused hWs hneg hsupp hker
 exact hfan.G4 hu hinj hused hsupp hker hs
theorem Dw {S:Finset ι} {u:ι→Aa} {T:Finset (Finset ι)}
  (hfan:AM S u T) (hu:∀i∈S,‖u i‖=1)
  (hinj:∀i∈S,∀j∈S,u i=u j→i=j) (hused:∀i∈S,∃τ∈T,i∈τ)
  {W:ι→ι→ℝ} (hWs:∀i j,W i j=W j i)
  (hneg:∀i∈S,∀j∈S,i≠j→W i j≤0)
  (hsupp:∀i∈S,∀j∈S,i≠j→W i j≠0→A4 T i j)
  (hker:∀i∈S,∑j∈S,W i j•u j=0):
  AP S W:=by
 apply GW
 intro ε hε
 obtain ⟨h,hbdd,hfac,hclose⟩:=Dt hfan hu hinj hused hWs hneg hsupp hker ε hε
 exact ⟨_,Hg hu hbdd hfac,hclose⟩
theorem Dv {S : Finset ι} {v : ι → Aa} {T : Finset (Finset ι)}
  (hfan : AM S v T) (hused : ∀ i ∈ S, ∃ τ ∈ T, i ∈ τ) (hv : ∀ i ∈ S, v i ≠ 0)
  (hray : ∀ i ∈ S, ∀ j ∈ S, ∀ c : ℝ, 0 < c → v i = c • v j → i = j)
  {W : ι → ι → ℝ} (hWs : ∀ i j, W i j = W j i)
  (hneg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≤ 0)
  (hsupp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → W i j ≠ 0 → A4 T i j)
  (hker : ∀ i ∈ S, ∑ j ∈ S, W i j • v j = 0) :
  AP S W := by
 set r : ι → ℝ := fun i => ‖v i‖
 have hr : ∀ i ∈ S, 0 < r i := fun i hi => norm_pos_iff.2 (hv i hi)
 apply GY r fun i hi => (hr i hi).ne'
 set u : ι → Aa := fun i => (r i)⁻¹ • v i
 have hfan' : AM S u T := hfan.smul _ fun i hi => inv_pos.2 (hr i hi)
 have hu : ∀ i ∈ S, ‖u i‖ = 1 := by
  intro i hi
  simp only [u, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr i hi)]
  exact inv_mul_cancel₀ (hr i hi).ne'
 refine Dw hfan' hu ?_ hused ?_ ?_ ?_ ?_
 ·intro i hi j hj hij
  apply hray i hi j hj (r i / r j) (div_pos (hr i hi) (hr j hj))
  have := congrArg (fun w => r i • w) hij
  simp only [u, smul_smul, mul_inv_cancel₀ (hr i hi).ne', one_smul] at this
  rw [this, div_eq_mul_inv]
 ·intro i j
  simp only [hWs i j]
  ring
 ·intro i hi j hj hij
  have := hneg i hi j hj hij
  have := (hr i hi).le
  have := (hr j hj).le
  have : 0 ≤ r i * r j := by positivity
  nlinarith
 ·intro i hi j hj hij hW
  apply hsupp i hi j hj hij
  intro h0
  apply hW
  simp [h0]
 ·intro i hi
  have := hker i hi
  calc ∑ j ∈ S, (r i * W i j * r j) • u j = r i • ∑ j ∈ S, W i j • v j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [u, smul_smul]
        congr 1
        field_simp [(hr j hj).ne']
   _ = 0 := by rw [this, smul_zero]
end
end FanTheorem
section LiftedFan
open scoped BigOperators
open Filter Topology
noncomputable section
open Classical
def Fc (X : Finset AR) (lam mu : AR → AR → ℝ) (s t : AR → ℝ) : ℝ :=
 (1 / 2) * ∑ x ∈ X, ∑ y ∈ X, lam x y * ((s x - s y) ^ 2 + (t x - t y) ^ 2) -
   ∑ x ∈ X, ∑ y ∈ X, mu x y * (s x + t y) ^ 2
def FN (x:AR):Aa:= !₂[x 0,x 1,1]
def FW:AR ⊕ AR→Aa
 | Sum.inl x=>FN x
 | Sum.inr x=>-FN x
def Ff (X:Finset AR) (lam mu:AR→AR→ℝ):
    AR ⊕ AR→AR ⊕ AR→ℝ
 | Sum.inl x,Sum.inl y=>(if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y
 | Sum.inr x,Sum.inr y=>(if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y
 | Sum.inl x,Sum.inr y=>-mu x y
 | Sum.inr x,Sum.inl y=>-mu x y
lemma JE (X:Finset AR) (g:AR→AR→ℝ)
  (hg:∀x y,g x y=-g y x):∑x∈X,∑y∈X,g x y=0:=by
 have h:∑x∈X,∑y∈X,g x y=-∑ x∈X,∑y∈X,g x y:=by
  conv_rhs=>rw [Finset.sum_comm]
  simp only [←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _=>Finset.sum_congr rfl fun y _=>hg x y
 linarith
lemma J4 (X:Finset AR) {x:AR} (hx:x∈X) (c a:ℝ) (b:AR→ℝ):
  ∑y∈X,(if x=y then c else 0)*a*b y=c*a*b x:=by
 rw [Finset.sum_eq_single x]
 ·simp
 ·intro y _ hyx;simp [Ne.symm hyx]
 ·intro h;exact absurd hx h
theorem Fd (X:Finset AR) (lam mu:AR→AR→ℝ)
  (hlams:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x) (s t:AR→ℝ):
  Fc X lam mu s t=Hq (X.disjSum X) (Ff X lam mu) (Sum.elim s t):=by
 unfold Hq
 rw [Finset.sum_disjSum]
 simp only [Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,Ff]
 have hrow:∀x∈X,∀f:AR→ℝ,
   ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*f x*f y=
    ∑y∈X,((lam x y-mu x y)*f x*f x-lam x y*f x*f y):=by
  intro x hx f
  simp only [sub_mul,Finset.sum_sub_distrib,J4 X hx,Finset.sum_mul]
 rw [←Finset.sum_add_distrib,←sub_eq_zero]
 unfold Fc
 rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
 have :∀x∈X,
   ((1/2)*∑y∈X,lam x y*((s x-s y)^2+(t x-t y)^2)-
     ∑y∈X,mu x y*(s x+t y)^2)-
   ((∑ y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*s x*s y+
       ∑y∈X,-mu x y*s x*t y)+
     (∑ y∈X,-mu x y*t x*s y+
       ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*t x*t y))=
   ∑y∈X,((1/2)*lam x y*(s y^2-s x^2+t y^2-t x^2)+
    (mu x y*t x^2-mu x y*t y^2)+(mu x y*t x*s y-mu x y*s x*t y)):=by
  intro x hx
  rw [hrow x hx s,hrow x hx t,Finset.mul_sum]
  simp only [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _=>?_
  ring
 rw [Finset.sum_congr rfl this]
 apply JE
 intro x y
 rw [hlams y x,hmus y x]
 ring
@[simp] lemma FR (x : AR) : FN x 0 = x 0 := rfl
@[simp] lemma FO (x : AR) : FN x 1 = x 1 := rfl
@[simp] lemma FQ (x : AR) : FN x 2 = 1 := rfl
lemma FV (x:AR):FN x≠0:=by
 intro h
 have :=congrArg (fun w:Aa=>w 2) h
 simp at this
lemma FZ (i:AR ⊕ AR):FW i≠0:=by
 cases i with
 | inl x=>exact FV x
 | inr x=>simpa [FW] using FV x
lemma FU (x y:AR):FN x=FN y↔x=y:=by
 constructor
 ·intro h
  have h0:=congrArg (fun w:Aa=>w 0) h
  have h1:=congrArg (fun w:Aa=>w 1) h
  simp only [FR,FO] at h0 h1
  ext k;fin_cases k<;>simp [h0,h1]
 ·rintro rfl;rfl
lemma Fb (i j:AR ⊕ AR) (c:ℝ) (hc:0<c) (h:FW i=c•FW j):
  i=j:=by
 have h2:=congrArg (fun w:Aa=>w 2) h
 cases i with
 | inl x=>
   cases j with
   | inl y=>
     simp [FW] at h2
     subst h2
     simp only [FW,one_smul,FU] at h
     rw [h]
   | inr y=>
     simp [FW] at h2
     linarith
 | inr x=>
   cases j with
   | inl y=>
     simp [FW] at h2
     linarith
   | inr y=>
     simp [FW] at h2
     subst h2
     simp only [FW,one_smul,neg_inj,FU] at h
     rw [h]
lemma Fk (X:Finset AR) (lam mu:AR→AR→ℝ)
  (hlams:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x) (i j:AR ⊕ AR):
  Ff X lam mu i j=Ff X lam mu j i:=by
 cases i<;>cases j<;>simp only [Ff]<;>
  first
  | (rw [hmus])
  | (split_ifs with h1 h2 h2<;>subst_vars<;>simp_all)
lemma Fi (X:Finset AR) (lam mu:AR→AR→ℝ)
  (hlam0:∀x y,0≤lam x y) (hmu0:∀x y,0≤ mu x y) (i j:AR ⊕ AR) (hij:i≠j):
  Ff X lam mu i j≤0:=by
 cases i with
 | inl x=>
   cases j with
   | inl y=>
     have hxy:x≠y:=fun h=>hij (by rw [h])
     simp [Ff,hxy,hlam0 x y]
   | inr y=>simp [Ff,hmu0 x y]
 | inr x=>
   cases j with
   | inl y=>simp [Ff,hmu0 x y]
   | inr y=>
     have hxy:x≠y:=fun h=>hij (by rw [h])
     simp [Ff,hxy,hlam0 x y]
lemma Fj (X:Finset AR) (lam mu:AR→AR→ℝ)
  (hlam1:∀x y,dist x y≠1→lam x y=0) (hmuD:∀x y,dist x y≠diam X→mu x y=0)
  (i j:AR ⊕ AR) (hij:i≠j) (hW:Ff X lam mu i j≠0):
  (∃ x y,dist x y=1∧
    ((i=Sum.inl x∧j=Sum.inl y)∨(i=Sum.inr x∧j=Sum.inr y)))∨
  (∃ x y,dist x y=diam X∧
    ((i=Sum.inl x∧j=Sum.inr y)∨(i=Sum.inr x∧j=Sum.inl y))):=by
 cases i with
 | inl x=>
   cases j with
   | inl y=>
     have hxy:x≠y:=fun h=>hij (by rw [h])
     refine Or.inl ⟨x,y,?_,Or.inl ⟨rfl,rfl⟩⟩
     by_contra h
     exact hW (by simp [Ff,hxy,hlam1 x y h])
   | inr y=>
     refine Or.inr ⟨x,y,?_,Or.inl ⟨rfl,rfl⟩⟩
     by_contra h
     exact hW (by simp [Ff,hmuD x y h])
 | inr x=>
   cases j with
   | inl y=>
     refine Or.inr ⟨x,y,?_,Or.inr ⟨rfl,rfl⟩⟩
     by_contra h
     exact hW (by simp [Ff,hmuD x y h])
   | inr y=>
     have hxy:x≠y:=fun h=>hij (by rw [h])
     refine Or.inl ⟨x,y,?_,Or.inr ⟨rfl,rfl⟩⟩
     by_contra h
     exact hW (by simp [Ff,hxy,hlam1 x y h])
theorem Fh (X:Finset AR) (lam mu:AR→AR→ℝ)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (i:AR ⊕ AR) (hi:i∈X.disjSum X):
  ∑j∈X.disjSum X,Ff X lam mu i j•FW j=0:=by
 have key:∀x∈X,∀F:AR→ℝ,
   ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*F y+
    ∑y∈X,-mu x y*-F y=
   ∑y∈X,lam x y*(F x-F y)-∑y∈X,mu x y*(F x-F y):=by
  intro x hx F
  have h1:∑y∈X,(if x=y then ∑z∈X,(lam x z-mu x z) else 0)*F y=
    (∑ z∈X,(lam x z-mu x z))*F x:=by
   have :=J4 X hx (∑ z∈X,(lam x z-mu x z)) 1 F
   simpa using this
  have e:∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*F y=
    ∑y∈X,(if x=y then ∑z∈X,(lam x z-mu x z) else 0)*F y-
     ∑y∈X,lam x y*F y:=by
   rw [←Finset.sum_sub_distrib]
   exact Finset.sum_congr rfl fun y _=>by ring
  rw [e,h1]
  simp only [neg_mul_neg,mul_sub,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul]
  ring
 have hcoord:∀x∈X,∀k:Fin 2,
   ∑y∈X,lam x y*(x k-y k)=∑y∈X,mu x y*(x k-y k):=by
  intro x hx k
  have :=congrArg (fun w:AR=>w k) (heq x hx)
  simpa using this
 have hF:∀x∈X,∀k:Fin 3,
   ∑y∈X,lam x y*(FN x k-FN y k)=
    ∑y∈X,mu x y*(FN x k-FN y k):=by
  intro x hx k
  fin_cases k
  ·simpa using hcoord x hx 0
  ·simpa using hcoord x hx 1
  ·simp
 rcases i with x | x
 ·have hx:x∈X:=by simpa using hi
  ext k
  rw [Finset.sum_disjSum]
  have :=key x hx (fun y=>FN y k)
  simp only [WithLp.ofLp_add,WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_neg,
   WithLp.ofLp_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.neg_apply,
   Pi.zero_apply,smul_eq_mul,Ff,FW]
  linarith [hF x hx k]
 ·have hx:x∈X:=by simpa using hi
  ext k
  rw [Finset.sum_disjSum]
  have :=key x hx (fun y=>FN y k)
  simp only [WithLp.ofLp_add,WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_neg,
   WithLp.ofLp_zero,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,Pi.neg_apply,
   Pi.zero_apply,smul_eq_mul,Ff,FW]
  have h2:∑y∈X,-mu x y*FN y k+
    ∑y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*
     -FN y k=
    -(∑ y∈X,((if x=y then ∑z∈X,(lam x z-mu x z) else 0)-lam x y)*
        FN y k+∑y∈X,-mu x y*-FN y k):=by
   simp only [mul_neg,neg_mul,Finset.sum_neg_distrib]
   ring
  linarith [hF x hx k]
lemma C7 (x y:AR):dist x y^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
 rw [EuclideanSpace.dist_eq,Real.sq_sqrt (Finset.sum_nonneg fun i _=>sq_nonneg _),
  Fin.sum_univ_two,Real.dist_eq,Real.dist_eq,sq_abs,sq_abs]
lemma Bx {X:Finset AR} {x y z:AR} (hy:y∈X) (hz:z∈X)
  (hxy:dist x y=diam X):
  (x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)≤diam X^2∧
    ((x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)=diam X^2→z=x):=by
 have ha:(x 0-y 0)^2+(x 1-y 1)^2=diam X^2:=by
  rw [←C7,hxy]
 have hb:(z 0-y 0)^2+(z 1-y 1)^2≤diam X^2:=by
  rw [←C7]
  have h1:=dist_le_diam hz hy
  have h0:=dist_nonneg (x:=z) (y:=y)
  nlinarith
 refine ⟨by nlinarith [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)],fun heq=>?_⟩
 have h0:(x 0-z 0)^2+(x 1-z 1)^2=0:=by
  nlinarith [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)]
 have e0:z 0=x 0:=by nlinarith [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)]
 have e1:z 1=x 1:=by nlinarith [sq_nonneg (x 0-z 0),sq_nonneg (x 1-z 1)]
 ext k;fin_cases k
 ·exact e0
 ·exact e1
lemma Eo (a:Aa) (z:AR):
  inner ℝ a (FN z)=a 0*z 0+a 1*z 1+a 2:=by
 rw [Ek];simp
lemma Ep (a:Aa) (z:AR):
 inner ℝ a (FW (Sum.inl z))=a 0*z 0+a 1*z 1+a 2:=Eo a z
lemma Er (a:Aa) (z:AR):
  inner ℝ a (FW (Sum.inr z))=-(a 0*z 0+a 1*z 1+a 2):=by
 simp only [FW,inner_neg_right,Eo]
lemma Fa {X:Finset AR} (hcol:¬Collinear ℝ (X:Set AR)):
  AU.AT (X.disjSum X) FW:=by
 intro d hd
 by_contra h
 push_neg at h
 have hz:∀x∈X,d 0*x 0+d 1*x 1+d 2=0:=by
  intro x hx
  have h1:=h (Sum.inl x) (by simpa using hx)
  have h2:=h (Sum.inr x) (by simpa using hx)
  rw [Ep] at h1
  rw [Er] at h2
  linarith
 apply hcol
 rcases X.eq_empty_or_nonempty with hX | ⟨p0,hp0⟩
 ·rw [hX,Finset.coe_empty];exact collinear_empty ℝ _
 by_cases h01:d 0=0∧d 1=0
 ·exfalso
  have h2:d 2=0:=by have :=hz p0 hp0;rw [h01.1,h01.2] at this;linarith
  apply hd
  ext i;fin_cases i
  ·exact h01.1
  ·exact h01.2
  ·exact h2
 have hn:0<d 0^2+d 1^2:=by
  rcases not_and_or.1 h01 with h0 | h0
  ·have :=sq_pos_of_ne_zero h0;nlinarith [sq_nonneg (d 1)]
  ·have :=sq_pos_of_ne_zero h0;nlinarith [sq_nonneg (d 0)]
 rw [collinear_iff_of_mem (Finset.mem_coe.2 hp0)]
 refine ⟨!₂[-d 1,d 0],fun p hp=>?_⟩
 have hp':=hz p (Finset.mem_coe.1 hp)
 have hp0':=hz p0 hp0
 refine ⟨(d 0*(p 1-p0 1)-d 1*(p 0-p0 0))/(d 0^2+d 1^2),?_⟩
 ext i;fin_cases i
 ·simp only [vadd_eq_add]
  simp
  field_simp
  linear_combination (d 0)*(hp'-hp0')
 ·simp only [vadd_eq_add]
  simp
  field_simp
  linear_combination (d 1)*(hp'-hp0')
def FM (ε:ℝ):AR ⊕ AR→ℝ:=
 Sum.elim (fun x=>1+ε*(x 0^2+x 1^2)) (fun x=>1+ε*(x 0^2+x 1^2))
lemma Ix {X:Finset AR} {ε:ℝ} {B:Finset (AR ⊕ AR)} {a:Aa}
  (h:AU.Ae (X.disjSum X) FW (FM ε) B a):
  AU.Ae (X.disjSum X) FW (FM ε) (B.image Sum.swap) (-a):=by
 intro m hm
 have hm':m.swap∈X.disjSum X:=by cases m<;>simpa using hm
 obtain ⟨h1,h2⟩:=h m.swap hm'
 have hinner:inner ℝ (-a) (FW m)=inner ℝ a (FW m.swap):=by
  cases m<;>simp [FW,inner_neg_left,inner_neg_right]
 have hht:FM ε m=FM ε m.swap:=by cases m<;>rfl
 have hmem:m∈B.image Sum.swap↔m.swap∈B:=by
  rw [Finset.mem_image]
  constructor
  ·rintro ⟨b,hb,rfl⟩;simpa using hb
  ·intro hb;exact ⟨_,hb,Sum.swap_swap _⟩
 rw [hinner,hht,hmem]
 exact ⟨h1,h2⟩
lemma B3 {X:Finset AR} {ε:ℝ} (hε:0<ε) (c:AR) (ρ:ℝ) (hρ:0≤ρ)
  (hc:ε*(c 0^2+c 1^2)<1) (B:Finset (AR ⊕ AR))
  (hB:∀z∈X,(Sum.inl z∈B→(z 0-c 0)^2+(z 1-c 1)^2=ρ)∧
    (Sum.inl z∉B→ρ<(z 0-c 0)^2+(z 1-c 1)^2))
  (hBr:∀z,Sum.inr z∉B):
  AU.Ae (X.disjSum X) FW (FM ε) B
   !₂[2*ε*c 0,2*ε*c 1,1-ε*(c 0^2+c 1^2)+ε*ρ] :=by
 rintro (z | z) hz
 ·have hz':z∈X:=by simpa using hz
  rw [Ep]
  simp only [FM,Sum.elim_inl]
  obtain ⟨h1,h2⟩:=hB z hz'
  refine ⟨fun h=>?_,fun h=>?_⟩
  ·have :=h1 h
   simp
   linear_combination (-ε)*this
  ·have :=h2 h
   simp
   nlinarith
 ·refine ⟨fun h=>absurd h (hBr z),fun _=>?_⟩
  rw [Er]
  simp only [FM,Sum.elim_inr]
  simp
  nlinarith [mul_nonneg hε.le (sq_nonneg (z 0+c 0)),mul_nonneg hε.le (sq_nonneg (z 1+c 1)),
   mul_nonneg hε.le hρ]
lemma BI {x y:AR} (h:(x 0-y 0)^2+(x 1-y 1)^2=0):
  x=y:=by
 have h0:x 0=y 0:=by nlinarith [sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
 have h1:x 1=y 1:=by nlinarith [sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
 ext i;fin_cases i
 ·exact h0
 ·exact h1
lemma FT {x y:AR} (hxy:x≠y):
  ∃d:Aa,inner ℝ d (FN x)=1∧inner ℝ d (FN y)=0:=by
 set n:=(x 0-y 0)^2+(x 1-y 1)^2
 have hn:n≠0:=fun h=>hxy (BI h)
 refine ⟨!₂[(x 0-y 0)/n,(x 1-y 1)/n,-((x 0-y 0)*y 0+(x 1-y 1)*y 1)/n],
  ?_,?_⟩
 ·rw [Eo];simp;field_simp;ring
 ·rw [Eo];simp;field_simp;ring
lemma FY (i:AR ⊕ AR):∃d:Aa,inner ℝ d (FW i)=1:=by
 rcases i with z | z
 ·exact ⟨!₂[0,0,1],by rw [Ep];simp⟩
 ·exact ⟨!₂[0,0,-1],by rw [Er];simp⟩
lemma FX (i j:AR ⊕ AR) (h:Sum.elim id id i≠Sum.elim id id j):
  ∃d:Aa,inner ℝ d (FW i)=1∧inner ℝ d (FW j)=0:=by
 rcases i with x | x<;>rcases j with y | y<;>simp only [Sum.elim_inl,Sum.elim_inr,id] at h
 ·exact FT h
 ·obtain ⟨d,h1,h2⟩:=FT h
  exact ⟨d,h1,by simp [FW,inner_neg_right,h2]⟩
 ·obtain ⟨d,h1,h2⟩:=FT h
  exact ⟨-d,by simp [FW,inner_neg_right,h1],by simp [FW,h2]⟩
 ·obtain ⟨d,h1,h2⟩:=FT h
  exact ⟨-d,by simp [FW,inner_neg_right,h1],by simp [FW,inner_neg_right,h2]⟩
lemma Fp {i j:AR ⊕ AR} (h:Sum.elim id id i≠Sum.elim id id j):
  AU.AD FW {i,j}:=by
 convert AU.EO (FX i j h) (FX j i (Ne.symm h))
lemma C2 {X:Finset AR} {x y:AR} (hx:x∈X) (hy:y∈X)
  (hxy:dist x y=diam X) (hD:0<diam X):
  ∀ᶠ ε in 𝓝[>] (0:ℝ),∃a,AU.Ae (X.disjSum X) FW (FM ε)
   {Sum.inl x,Sum.inr y} a:=by
 set D:=diam X
 have hD2:(x 0-y 0)^2+(x 1-y 1)^2=D^2:=by rw [←C7,hxy]
 have hDne:D^2≠0:=by positivity
 set sx:=x 0^2+x 1^2
 set sy:=y 0^2+y 1^2
 set q:AR→ℝ:=fun z=>
  (x 0-y 0)*(z 0-(x 0+y 0)/2)+(x 1-y 1)*(z 1-(x 1+y 1)/2)
 set A:AR→ℝ:=fun z=>2/D^2*q z
 set Bc:AR→ℝ:=fun z=>(sx+sy)/D^2*q z+(sx-sy)/2
 set a:ℝ→Aa:=fun ε=>
  !₂[(2/D^2+ε*(sx+sy)/D^2)*(x 0-y 0),
   (2/D^2+ε*(sx+sy)/D^2)*(x 1-y 1),
   ε*(sx-sy)/2-(2/D^2+ε*(sx+sy)/D^2)*
    ((x 0-y 0)*(x 0+y 0)/2+(x 1-y 1)*(x 1+y 1)/2)]
 have hval:∀ε z,inner ℝ (a ε) (FN z)=A z+ε*Bc z:=by
  intro ε z
  rw [Eo]
  simp [a,A,Bc,q]
  field_simp
  ring
 have hqx:q x=D^2/2:=by simp only [q];linear_combination hD2/2
 have hqy:q y=-(D^2/2):=by simp only [q];linear_combination -hD2/2
 have hlim:∀{p r s w:ℝ},p< r→∀ᶠ ε in 𝓝[>] (0:ℝ),p+ε*s< r+ε*w:=by
  intro p r s w hpr
  have h1:Tendsto (fun ε:ℝ=>p+ε*s) (𝓝[>] 0) (𝓝 p):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have :Continuous (fun ε:ℝ=>p+ε*s):=by fun_prop
   simpa using this.tendsto 0
  have h2:Tendsto (fun ε:ℝ=>r+ε*w) (𝓝[>] 0) (𝓝 r):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have :Continuous (fun ε:ℝ=>r+ε*w):=by fun_prop
   simpa using this.tendsto 0
  exact h1.eventually_lt h2 hpr
 have key:∀z∈X,∀ᶠ ε in 𝓝[>] (0:ℝ),
   (z≠x→A z+ε*Bc z<1+ε*(z 0^2+z 1^2))∧
   (z≠y→-1+ε*(-(z 0^2+z 1^2))<A z+ε*Bc z):=by
  intro z hz
  refine Filter.Eventually.and ?_ ?_
  ·by_cases hzx:z=x
   ·exact Filter.Eventually.of_forall fun _ h=>absurd hzx h
   ·obtain ⟨hle,heq⟩:=Bx hy hz hxy
    have hlt:(x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)<D^2:=
     lt_of_le_of_ne hle fun h=>hzx (heq h)
    have :A z<1:=by
     simp only [A,q]
     rw [div_mul_eq_mul_div,div_lt_one (by positivity)]
     nlinarith
    filter_upwards [hlim (s:=Bc z) (w:=z 0^2+z 1^2) this] with ε hε _
    exact hε
  ·by_cases hzy:z=y
   ·exact Filter.Eventually.of_forall fun _ h=>absurd hzy h
   ·obtain ⟨hle,heq⟩:=Bx hx hz (by rw [dist_comm];exact hxy)
    have hlt:(y 0-x 0)*(z 0-x 0)+(y 1-x 1)*(z 1-x 1)<D^2:=
     lt_of_le_of_ne hle fun h=>hzy (heq h)
    have :-1<A z:=by
     simp only [A,q]
     rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)]
     nlinarith
    filter_upwards [hlim (s:=-(z 0^2+z 1^2)) (w:=Bc z) this] with ε hε _
    exact hε
 rw [←Filter.eventually_all_finset] at key
 filter_upwards [key] with ε hε
 refine ⟨a ε,?_⟩
 rintro (z | z) hz
 ·have hz':z∈X:=by simpa using hz
  rw [Ep,←Eo,hval]
  simp only [FM,Sum.elim_inl,Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,
   reduceCtorEq,or_false]
  refine ⟨fun h=>?_,fun h=>(hε z hz').1 h⟩
  subst h
  simp only [A,Bc,hqx]
  field_simp
  ring
 ·have hz':z∈X:=by simpa using hz
  rw [Er,←Eo,hval]
  simp only [FM,Sum.elim_inr,Finset.mem_insert,Finset.mem_singleton,Sum.inr.injEq,
   reduceCtorEq,false_or]
  refine ⟨fun h=>?_,fun h=>?_⟩
  ·subst h
   simp only [A,Bc,hqy]
   field_simp
   ring
  ·have :=(hε z hz').2 h
   linarith
lemma By {X:Finset AR} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set AR)):0<diam X:=by
 obtain ⟨p,hp,q,hq,hpq⟩:∃p∈X,∃q∈X,p≠q:=by
  by_contra h
  push_neg at h
  apply hcol
  rcases X.eq_empty_or_nonempty with hX | ⟨p,hp⟩
  ·rw [hX,Finset.coe_empty];exact collinear_empty ℝ _
  ·refine (collinear_singleton (k:=ℝ) p).subset fun q hq=>?_
   exact (h q hq p hp).symm▸rfl
 have h1:=hsep p hp q hq hpq
 have h2:=dist_le_diam hp hq
 linarith
lemma Fl {X:Finset AR} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set AR)):
  ∃ε>0,
   (∀ x∈X,∃a,AU.Ae (X.disjSum X) FW (FM ε) {Sum.inl x} a)∧
   (∀ x∈X,∀y∈X,dist x y=1→
     ∃a,AU.Ae (X.disjSum X) FW (FM ε) {Sum.inl x,Sum.inl y} a)∧
   (∀ x∈X,∀y∈X,dist x y=diam X→
     ∃a,AU.Ae (X.disjSum X) FW (FM ε) {Sum.inl x,Sum.inr y} a):=by
 set Mx:=∑x∈X,(x 0^2+x 1^2)
 have hMx:∀x∈X,x 0^2+x 1^2≤Mx:=fun x hx=>
  Finset.single_le_sum (f:=fun x:AR=>x 0^2+x 1^2)
   (fun _ _=>by positivity) hx
 have hev1:∀ᶠ ε in 𝓝[>] (0:ℝ),0<ε∧ε*(1+Mx)<1:=by
  refine Filter.Eventually.and self_mem_nhdsWithin ?_
  have h:Tendsto (fun ε:ℝ=>ε*(1+Mx)) (𝓝[>] 0) (𝓝 0):=by
   apply tendsto_nhdsWithin_of_tendsto_nhds
   have :Continuous (fun ε:ℝ=>ε*(1+Mx)):=by fun_prop
   simpa using this.tendsto 0
  exact h.eventually_lt_const one_pos
 have hD:=By hsep hcol
 have hev2:∀ᶠ ε in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=diam X→
   ∃a,AU.Ae (X.disjSum X) FW (FM ε) {Sum.inl x,Sum.inr y} a:=by
  rw [Filter.eventually_all_finset]
  intro x hx
  rw [Filter.eventually_all_finset]
  intro y hy
  by_cases h:dist x y=diam X
  ·filter_upwards [C2 hx hy h hD] with ε hε _
   exact hε
  ·exact Filter.Eventually.of_forall fun _ h'=>absurd h' h
 obtain ⟨ε,⟨hε,hεM⟩,hdiam⟩:=(hev1.and hev2).exists
 have hMx0:0≤Mx:=Finset.sum_nonneg fun _ _=>by positivity
 have hsmall:∀c:AR,c 0^2+c 1^2≤Mx→ε*(c 0^2+c 1^2)<1:=by
  intro c hc
  nlinarith
 refine ⟨ε,hε,fun x hx=>?_,fun x hx y hy hxy=>?_,hdiam⟩
 ·refine ⟨_,B3 hε x 0 le_rfl (hsmall x (hMx x hx)) {Sum.inl x} (fun z hz=>?_)
   (by simp)⟩
  simp only [Finset.mem_singleton,Sum.inl.injEq]
  refine ⟨fun h=>by subst h;ring,fun h=>?_⟩
  by_contra hle
  push_neg at hle
  exact h (BI (le_antisymm hle (by positivity)))
 ·have hxy':x≠y:=by
   intro h;rw [h,dist_self] at hxy;exact zero_ne_one hxy
  have hd2:(x 0-y 0)^2+(x 1-y 1)^2=1:=by rw [←C7,hxy];norm_num
  set c:AR:= !₂[(x 0+y 0)/2,(x 1+y 1)/2]
  have hc0:c 0=(x 0+y 0)/2:=by simp [c]
  have hc1:c 1=(x 1+y 1)/2:=by simp [c]
  have hcM:c 0^2+c 1^2≤Mx:=by
   rw [hc0,hc1]
   nlinarith [hMx x hx,hMx y hy,sq_nonneg (x 0-y 0),sq_nonneg (x 1-y 1)]
  refine ⟨_,B3 hε c (1/4) (by norm_num) (hsmall c hcM) {Sum.inl x,Sum.inl y}
   (fun z hz=>?_) (by simp)⟩
  rw [hc0,hc1]
  simp only [Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq]
  refine ⟨fun h=>?_,fun h=>?_⟩
  ·rcases h with rfl | rfl
   ·linear_combination hd2/4
   ·linear_combination hd2/4
  ·push_neg at h
   have h1:=hsep z hz x hx h.1
   have h2:=hsep z hz y hy h.2
   have e1:=C7 z x
   have e2:=C7 z y
   have :1≤dist z x^2:=by nlinarith
   have :1≤dist z y^2:=by nlinarith
   nlinarith
theorem Fm {X:Finset AR} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set AR)):
  ∃T:Finset (Finset (AR ⊕ AR)),AM (X.disjSum X) FW T∧
   (∀ i∈X.disjSum X,∃τ∈T,i∈τ)∧
   (∀ x∈X,∀y∈X,dist x y=1→
     A4 T (Sum.inl x) (Sum.inl y)∧A4 T (Sum.inr x) (Sum.inr y))∧
   (∀ x∈X,∀y∈X,dist x y=diam X→
     A4 T (Sum.inl x) (Sum.inr y)∧A4 T (Sum.inr x) (Sum.inl y)):=by
 set S:=X.disjSum X with hS
 obtain ⟨ε,hε,hray,hunit,hdiam⟩:=Fl hsep hcol
 obtain ⟨k,hk,hkinj⟩:∃k:AR ⊕ AR→ℕ,(∀ m,1≤k m)∧Set.InjOn k (S:Set _):=by
  refine ⟨fun m=>if h:m∈S then (S.equivFin ⟨m,h⟩:ℕ)+1 else 1,
   fun m=>by dsimp only;split_ifs<;>omega,?_⟩
  intro m hm m' hm' h
  simp only [Finset.mem_coe] at hm hm'
  simp only [hm,hm',dif_pos,add_left_inj] at h
  have :=S.equivFin.injective (Fin.ext h)
  simpa using this
 set Good:ℝ→Finset (AR ⊕ AR)→Prop:=fun t B=>
  ∃a,AU.A8 S FW (fun m=>FM ε m+t^k m) a∧
   ∀m∈B,m∈S→inner ℝ a (FW m)=FM ε m+t^k m with hGood
 have hperturb:∀{B:Finset (AR ⊕ AR)} {a0:Aa},
  AU.Ae S FW (FM ε) B a0→AU.AD FW B→
  ∀ᶠ t in 𝓝[>] (0:ℝ),Good t B:=fun hw hd=>AU.Cw hk hw hd
 have hne:∀{x y:AR},x≠y→∀(i j:AR ⊕ AR),
   (i=Sum.inl x∨i=Sum.inr x)→(j=Sum.inl y∨j=Sum.inr y)→
   Sum.elim id id i≠Sum.elim id id j:=by
  intro x y hxy i j hi hj
  rcases hi with rfl | rfl<;>rcases hj with rfl | rfl<;>simpa using hxy
 have hev_ray:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,Good t {Sum.inl x}∧Good t {Sum.inr x}:=by
  rw [Filter.eventually_all_finset]
  intro x hx
  obtain ⟨a,ha⟩:=hray x hx
  refine (hperturb ha (AU.ER (FY _))).and ?_
  have hsw:=Ix ha
  simp only [Finset.image_singleton,Sum.swap_inl] at hsw
  exact hperturb hsw (AU.ER (FY _))
 have hev_unit:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=1→
   Good t {Sum.inl x,Sum.inl y}∧Good t {Sum.inr x,Sum.inr y}:=by
  rw [Filter.eventually_all_finset];intro x hx
  rw [Filter.eventually_all_finset];intro y hy
  by_cases hxy:dist x y=1
  ·have hxy':x≠y:=by intro h;rw [h,dist_self] at hxy;exact zero_ne_one hxy
   obtain ⟨a,ha⟩:=hunit x hx y hy hxy
   have h1:=hperturb ha (Fp (hne hxy' _ _ (Or.inl rfl) (Or.inl rfl)))
   have hsw:=Ix ha
   simp only [Finset.image_insert,Finset.image_singleton,Sum.swap_inl] at hsw
   have h2:=hperturb hsw (Fp (hne hxy' _ _ (Or.inr rfl) (Or.inr rfl)))
   filter_upwards [h1,h2] with t ht1 ht2 _
   exact ⟨ht1,ht2⟩
  ·exact Filter.Eventually.of_forall fun _ h=>absurd h hxy
 have hD:=By hsep hcol
 have hev_diam:∀ᶠ t in 𝓝[>] (0:ℝ),∀x∈X,∀y∈X,dist x y=diam X→
   Good t {Sum.inl x,Sum.inr y}:=by
  rw [Filter.eventually_all_finset];intro x hx
  rw [Filter.eventually_all_finset];intro y hy
  by_cases hxy:dist x y=diam X
  ·have hxy':x≠y:=by intro h;rw [h,dist_self] at hxy;linarith
   obtain ⟨a,ha⟩:=hdiam x hx y hy hxy
   filter_upwards [hperturb ha (Fp (hne hxy' _ _ (Or.inl rfl) (Or.inr rfl)))]
    with t ht _
   exact ht
  ·exact Filter.Eventually.of_forall fun _ h=>absurd h hxy
 obtain ⟨t,ht,hgen,hr,hu,hd⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and ((AU.Ct (S:=S) (v:=FW) (u:=FM ε)
  hk hkinj).and (hev_ray.and (hev_unit.and hev_diam)))).exists
 have ht0:(0:ℝ)<t:=ht
 set u:AR ⊕ AR→ℝ:=fun m=>FM ε m+t^k m
 have hspan:=Fa hcol
 have hu0:∀m∈S,0≤u m:=by
  intro m _
  have :0≤FM ε m:=by
   rcases m with z | z<;>simp only [FM,Sum.elim_inl,Sum.elim_inr]<;>positivity
  have :0≤t^k m:=by positivity
  simp only [u];linarith
 have hcone:∀{B:Finset (AR ⊕ AR)},B⊆S→Good t B→
   ∃τ∈AU.cones S FW u,B⊆τ:=
  fun hBS hB=>AU.D1 hgen hspan hBS hB
 have hedge:∀{i j:AR ⊕ AR},i∈S→j∈S→i≠j→Good t {i,j}→
   A4 (AU.cones S FW u) i j:=by
  intro i j hi hj hij hB
  obtain ⟨τ,hτ,hBτ⟩:=hcone (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj)) hB
  exact ⟨hij,τ,hτ,hBτ (by simp),hBτ (by simp)⟩
 refine ⟨AU.cones S FW u,AU.FF hgen hspan hu0,?_,?_,?_⟩
 ·intro i hi
  have hB:Good t {i}:=by
   rcases i with x | x
   ·exact (hr x (by simpa [hS] using hi)).1
   ·exact (hr x (by simpa [hS] using hi)).2
  obtain ⟨τ,hτ,hiτ⟩:=hcone (Finset.singleton_subset_iff.2 hi) hB
  exact ⟨τ,hτ,hiτ (Finset.mem_singleton_self i)⟩
 ·intro x hx y hy hxy
  have hxy':x≠y:=by intro h;rw [h,dist_self] at hxy;exact zero_ne_one hxy
  obtain ⟨h1,h2⟩:=hu x hx y hy hxy
  exact ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h1,
   hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simpa using hxy') h2⟩
 ·intro x hx y hy hxy
  refine ⟨hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (hd x hx y hy hxy),
   ?_⟩
  have h2:=hd y hy x hx (by rw [dist_comm];exact hxy)
  have :({Sum.inr x,Sum.inl y}:Finset (AR ⊕ AR))={Sum.inl y,Sum.inr x}:=
   Finset.pair_comm _ _
  exact hedge (by simpa [hS] using hx) (by simpa [hS] using hy) (by simp) (this▸h2)
theorem Fo {X:Finset AR} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set AR))
  (lam mu:AR→AR→ℝ) (hlam0:∀x y,0≤lam x y) (hmu0:∀x y,0≤ mu x y)
  (hlams:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hlam1:∀x y,dist x y≠1→lam x y=0) (hmuD:∀x y,dist x y≠diam X→mu x y=0)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (s₁ t₁ s₂ t₂:AR→ℝ):
  ¬∀a b:ℝ,(a≠0∨b≠0)→
   Fc X lam mu (fun x=>a*s₁ x+b*s₂ x) (fun x=>a*t₁ x+b*t₂ x)<0:=by
 obtain ⟨T,hfan,hused,hunit,hdiam⟩:=Fm hsep hcol
 have hnp:AP (X.disjSum X) (Ff X lam mu):=by
  refine Dv hfan hused (fun i _=>FZ i)
   (fun i _ j _ c hc h=>Fb i j c hc h) (Fk X lam mu hlams hmus)
   (fun i _ j _ hij=>Fi X lam mu hlam0 hmu0 i j hij) ?_
   (fun i hi=>Fh X lam mu heq i hi)
  intro i hi j hj hij hW
  rcases Fj X lam mu hlam1 hmuD i j hij hW with
   ⟨x,y,hxy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨x,y,hxy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  ·exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).1
  ·exact (hunit x (by simpa using hi) y (by simpa using hj) hxy).2
  ·exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).1
  ·exact (hdiam x (by simpa using hi) y (by simpa using hj) hxy).2
 intro hneg
 apply hnp (Sum.elim s₁ t₁) (Sum.elim s₂ t₂)
 intro a b hab
 have :=hneg a b hab
 rw [Fd X lam mu hlams hmus] at this
 convert this using 2
 ext i
 cases i<;>rfl
end
end LiftedFan
section Ac
open scoped BigOperators Real
noncomputable section
open Classical
theorem Fn {X:Finset AR} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set AR))
  (lam mu:AR→AR→ℝ) (hlam0:∀x y,0≤lam x y) (hmu0:∀x y,0≤ mu x y)
  (hlams:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hlam1:∀x y,dist x y≠1→lam x y=0) (hmuD:∀x y,dist x y≠diam X→mu x y=0)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (s₁ t₁ s₂ t₂:AR→ℝ):
  ¬∀a b:ℝ,(a≠0∨b≠0)→
   Fc X lam mu (fun x=>a*s₁ x+b*s₂ x) (fun x=>a*t₁ x+b*t₂ x)<0:=
 Fo hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
  s₁ t₁ s₂ t₂
lemma Fe (X:Finset AR) (lam mu:AR→AR→ℝ)
  (hmus:∀x y,mu x y=mu y x) (s:AR→ℝ) (a b:ℝ):
  Fc X lam mu (fun x=>a*1+b*s x) (fun x=>a*1+b*(-s x))=
   b^2*(∑ x∈X,∑y∈X,lam x y*(s x-s y)^2-
    ∑x∈X,∑y∈X,mu x y*(s x-s y)^2)-
   4*a^2*∑x∈X,∑y∈X,mu x y:=by
 have hanti:∑x∈X,∑y∈X,mu x y*(s x-s y)=0:=by
  have h:∑x∈X,∑y∈X,mu x y*(s x-s y)=
    -∑ x∈X,∑y∈X,mu x y*(s x-s y):=by
   conv_rhs=>rw [Finset.sum_comm]
   rw [←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun x _=>?_
   rw [←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun y _=>?_
   rw [hmus];ring
  linarith
 have e1:∀x y,(a*1+b*s x-(a*1+b*s y))^2+
   (a*1+b*-s x-(a*1+b*-s y))^2=2*(b^2*(s x-s y)^2):=by
  intro x y;ring
 have e2:∀x y,(a*1+b*s x+(a*1+b*-s y))^2=
   4*a^2+4*a*b*(s x-s y)+b^2*(s x-s y)^2:=by
  intro x y;ring
 have key:Fc X lam mu (fun x=>a*1+b*s x) (fun x=>a*1+b*(-s x))=
   ∑x∈X,∑y∈X,(b^2*(lam x y*(s x-s y)^2-mu x y*(s x-s y)^2)-
    4*a^2*mu x y-4*a*b*(mu x y*(s x-s y))):=by
  unfold Fc
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _=>?_
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _=>?_
  rw [e1,e2];ring
 rw [key]
 simp only [Finset.sum_sub_distrib,←Finset.mul_sum,hanti,mul_zero,sub_zero]
theorem Iw {X:Finset AR} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set AR))
  (lam mu:AR→AR→ℝ) (hlam0:∀x y,0≤lam x y) (hmu0:∀x y,0≤ mu x y)
  (hlams:∀x y,lam x y=lam y x) (hmus:∀x y,mu x y=mu y x)
  (hlam1:∀x y,dist x y≠1→lam x y=0) (hmuD:∀x y,dist x y≠diam X→mu x y=0)
  (heq:∀x∈X,∑y∈X,lam x y•(x-y)=∑y∈X,mu x y•(x-y))
  (z:AR→AR):
  ∑x∈X,∑y∈X,mu x y*‖z x-z y‖^2≤∑x∈X,∑y∈X,lam x y*‖z x-z y‖^2:=by
 have hnorm:∀x y:AR,‖z x-z y‖^2=(z x 0-z y 0)^2+(z x 1-z y 1)^2:=by
  intro x y
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg fun i _=>sq_nonneg _),
   Fin.sum_univ_two]
  simp [sq_abs]
 have hcoord:∀k:Fin 2,
   ∑x∈X,∑y∈X,mu x y*(z x k-z y k)^2≤
    ∑x∈X,∑y∈X,lam x y*(z x k-z y k)^2:=by
  intro k
  set s:AR→ℝ:=fun x=>z x k
  by_contra hlt
  push_neg at hlt
  set M:=∑x∈X,∑y∈X,mu x y
  have hM:0<M:=by
   rcases (Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun y _=>hmu0 x y:
    0≤M).eq_or_lt with h0 | h0
   ·exfalso
    have hz:∀x∈X,∀y∈X,mu x y=0:=by
     intro x hx y hy
     have h1:=(Finset.sum_eq_zero_iff_of_nonneg fun x _=>
      Finset.sum_nonneg fun y _=>hmu0 x y).1 h0.symm x hx
     exact (Finset.sum_eq_zero_iff_of_nonneg fun y _=>hmu0 x y).1 h1 y hy
    have :∑x∈X,∑y∈X,mu x y*(s x-s y)^2=0:=
     Finset.sum_eq_zero fun x hx=>Finset.sum_eq_zero fun y hy=>by rw [hz x hx y hy];ring
    have hl:0≤∑x∈X,∑y∈X,lam x y*(s x-s y)^2:=
     Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun y _=>
      mul_nonneg (hlam0 x y) (sq_nonneg _)
    simp only [s] at this hl
    linarith
   ·exact h0
  apply Fn hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq
   (fun _=>1) (fun _=>1) s (fun x=>-s x)
  intro a b hab
  rw [Fe X lam mu hmus s a b]
  rcases hab with ha | hb
  ·by_cases hb:b=0
   ·subst hb
    have :0<a^2:=by positivity
    nlinarith
   ·have :0<b^2:=by positivity
    have :0≤a^2:=sq_nonneg a
    nlinarith
  ·have :0<b^2:=by positivity
   have :0≤a^2:=sq_nonneg a
   nlinarith
 have h0:=hcoord 0
 have h1:=hcoord 1
 simp only [hnorm,mul_add,Finset.sum_add_distrib]
 linarith
end
end Ac
section FirstOrderLocking
open scoped BigOperators Real
noncomputable section
open Classical
open AO
def AG (X:Finset AR) (v:AR→AR):Prop:=
 ∃M δ:ℝ,0<δ∧∀t∈Set.Ioo 0 δ,∃z:AR→AR,
  (∀ x∈X,‖z x-t•v x‖≤M*t^2)∧
  (∀ x∈X,∀y∈X,dist x y=1→1≤dist (x+z x) (y+z y))∧
  (∀ x∈X,∀y∈X,dist x y=diam X→dist (x+z x) (y+z y)≤diam X)
namespace AO
section ActiveRows
variable {X:Finset AR}
def IB (c:ℝ) (x y:X):(X→AR) →ₗ[ℝ] ℝ where
 toFun u:=c*inner ℝ ((x:AR)-y) (u x-u y)
 map_add' u u':=by simp only [Pi.add_apply];rw [add_sub_add_comm,inner_add_right];ring
 map_smul' r u:=by
  simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
  rw [←smul_sub,inner_smul_right];ring
lemma IC (c:ℝ) (x y:X) (u:X→AR):
 IB c x y u=c*inner ℝ ((x:AR)-y) (u x-u y):=rfl
def I9 (c:ℝ) (x y:X):(X→AR) →L[ℝ] (X→AR) →L[ℝ] ℝ:=
 c•(innerSL ℝ (E:=AR)).bilinearComp
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>AR) x-
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>AR) y)
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>AR) x-
    ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:X=>AR) y)
lemma IA (c:ℝ) (x y:X) (u u':X→AR):
  I9 c x y u u'=c*inner ℝ (u x-u y) (u' x-u' y):=by
 simp [I9,inner_sub_left]
def Ak (X:Finset AR):(X×X) ⊕ (X×X)→(X→AR) →ₗ[ℝ] ℝ
 | Sum.inl p=>IB (if dist (p.1:AR) p.2=1 then 2 else 0) p.1 p.2
 | Sum.inr p=>IB (if dist (p.1:AR) p.2=diam X then -2 else 0) p.1 p.2
def An (X:Finset AR):(X×X) ⊕ (X×X)→(X→AR) →L[ℝ] (X→AR) →L[ℝ] ℝ
 | Sum.inl p=>I9 (if dist (p.1:AR) p.2=1 then 1 else 0) p.1 p.2
 | Sum.inr p=>I9 (if dist (p.1:AR) p.2=diam X then -1 else 0) p.1 p.2
lemma C8 (x y a b:AR):
  dist (x+a) (y+b)^2=dist x y^2+2*inner ℝ (x-y) (a-b)+‖a-b‖^2:=by
 rw [dist_eq_norm,dist_eq_norm,show x+a-(y+b)=(x-y)+(a-b) by abel,
  norm_add_sq_real]
lemma Al (p:X×X) (u:X→AR):
  Ak X (Sum.inl p) u+An X (Sum.inl p) u u=
   (if dist (p.1:AR) p.2=1 then 1 else 0)*
     (dist ((p.1:AR)+u p.1) (p.2+u p.2)^2-dist (p.1:AR) p.2^2):=by
 simp only [Ak,An,IC,IA,C8,real_inner_self_eq_norm_sq]
 split_ifs<;>ring
lemma Am (p:X×X) (u:X→AR):
  Ak X (Sum.inr p) u+An X (Sum.inr p) u u=
   (if dist (p.1:AR) p.2=diam X then 1 else 0)*
     (dist (p.1:AR) p.2^2-dist ((p.1:AR)+u p.1) (p.2+u p.2)^2):=by
 simp only [Ak,An,IC,IA,C8,real_inner_self_eq_norm_sq]
 split_ifs<;>ring
def DZ (f:X×X→ℝ):AR→AR→ℝ:=
 fun p q=>if h:p∈X∧q∈X then f (⟨p,h.1⟩,⟨q,h.2⟩) else 0
lemma Da (f:X×X→ℝ) (i:X×X):DZ f i.1 i.2=f i:=by
 simp [DZ]
lemma J5 {M:Type*} [AddCommMonoid M] (H:AR→AR→M):
  ∑i:X×X,H i.1 i.2=∑p∈X,∑q∈X,H p q:=by
 rw [Fintype.sum_prod_type,←Finset.sum_coe_sort X]
 exact Finset.sum_congr rfl fun p _=>Finset.sum_coe_sort X (H p)
lemma J6 (c:AR→AR→ℝ) {x0:AR} (hx0:x0∈X) (w:AR):
  ∑p∈X,∑q∈X,c p q*inner ℝ (p-q) ((if p=x0 then w else 0)-if q=x0 then w else 0)
   =inner ℝ (∑ q∈X,(c x0 q+c q x0)•(x0-q)) w:=by
 simp only [inner_sub_right,mul_sub,Finset.sum_sub_distrib]
 have h1:∑p∈X,∑q∈X,c p q*inner ℝ (p-q) (if p=x0 then w else 0)=
   ∑q∈X,c x0 q*inner ℝ (x0-q) w:=by
  rw [Finset.sum_eq_single x0 (fun p _ hp=>by simp [hp]) (fun h=>absurd hx0 h)]
  simp
 have h2:∑p∈X,∑q∈X,c p q*inner ℝ (p-q) (if q=x0 then w else 0)=
   ∑q∈X,c q x0*inner ℝ (q-x0) w:=by
  refine Finset.sum_congr rfl fun p _=>?_
  rw [Finset.sum_eq_single x0 (fun q _ hq=>by simp [hq]) (fun h=>absurd hx0 h)]
  simp
 rw [h1,h2,sum_inner,←Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl fun q _=>?_
 rw [inner_smul_left,show q-x0=-(x0-q) by abel,inner_neg_left]
 simp;ring
end ActiveRows
lemma Ao {X : Finset AR} (hsep : IsSeparated X) (hcol : ¬ Collinear ℝ (X : Set AR))
  (η : (X × X) ⊕ (X × X) → ℝ) (hη : ∀ i, 0 ≤ η i) (h0 : ∑ i, η i • Ak X i = 0)
  (z : X → AR) : 0 ≤ ∑ i, η i * An X i z z := by
 set c1 : AR → AR → ℝ := fun p q =>
  if dist p q = 1 then DZ (fun i : X × X => η (Sum.inl i)) p q else 0
 set c2 : AR → AR → ℝ := fun p q =>
  if dist p q = diam X then DZ (fun i : X × X => η (Sum.inr i)) p q else 0
 have hc1 : ∀ i : X × X, c1 i.1 i.2 =
   if dist (i.1 : AR) i.2 = 1 then η (Sum.inl i) else 0 := fun i => by
  simp only [c1, Da]
 have hc2 : ∀ i : X × X, c2 i.1 i.2 =
   if dist (i.1 : AR) i.2 = diam X then η (Sum.inr i) else 0 := fun i => by
  simp only [c2, Da]
 have hc1n : ∀ p q, 0 ≤ c1 p q := fun p q => by
  simp only [c1, DZ]; split_ifs <;> simp [hη]
 have hc2n : ∀ p q, 0 ≤ c2 p q := fun p q => by
  simp only [c2, DZ]; split_ifs <;> simp [hη]
 set lam : AR → AR → ℝ := fun p q => c1 p q + c1 q p
 set mu : AR → AR → ℝ := fun p q => c2 p q + c2 q p
 have heq : ∀ x ∈ X, ∑ y ∈ X, lam x y • (x - y) = ∑ y ∈ X, mu x y • (x - y) := by
  intro x0 hx0
  refine ext_inner_right ℝ fun w => ?_
  set u : X → AR := fun x => if (x : AR) = x0 then w else 0
  have hu : ∑ i, η i * Ak X i u = 0 := by
   have := congrArg (fun f : (X → AR) →ₗ[ℝ] ℝ => f u) h0
   simpa [LinearMap.sum_apply] using this
  rw [Fintype.sum_sum_type] at hu
  simp only [Ak, IC] at hu
  have k1 : ∑ i : X × X, η (Sum.inl i) * ((if dist (i.1 : AR) i.2 = 1 then 2 else 0) *
    inner ℝ ((i.1 : AR) - i.2) (u i.1 - u i.2)) =
    2 * inner ℝ (∑ y ∈ X, lam x0 y • (x0 - y)) w := by
   have hp := J5 (X := X) (fun p q => (2 * c1 p q) *
         inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0))
   beta_reduce at hp
   calc _ = ∑ i : X × X, (2 * c1 i.1 i.2) *
         inner ℝ ((i.1 : AR) - i.2)
          ((if (i.1 : AR) = x0 then w else 0) - if (i.2 : AR) = x0 then w else 0) := by
         refine Finset.sum_congr rfl fun i _ => ?_
         simp only [hc1, u]; split_ifs <;> ring
    _ = _ := by
        rw [hp, J6 _ hx0, ← real_inner_smul_left, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_smul]; congr 1; simp only [lam]; ring
  have k2 : ∑ i : X × X, η (Sum.inr i) *
    ((if dist (i.1 : AR) i.2 = diam X then -2 else 0) *
    inner ℝ ((i.1 : AR) - i.2) (u i.1 - u i.2)) =
    -2 * inner ℝ (∑ y ∈ X, mu x0 y • (x0 - y)) w := by
   have hp := J5 (X := X) (fun p q => (-2 * c2 p q) *
         inner ℝ (p - q) ((if p = x0 then w else 0) - if q = x0 then w else 0))
   beta_reduce at hp
   calc _ = ∑ i : X × X, (-2 * c2 i.1 i.2) *
         inner ℝ ((i.1 : AR) - i.2)
          ((if (i.1 : AR) = x0 then w else 0) - if (i.2 : AR) = x0 then w else 0) := by
         refine Finset.sum_congr rfl fun i _ => ?_
         simp only [hc2, u]; split_ifs <;> ring
    _ = _ := by
        rw [hp, J6 _ hx0, ← real_inner_smul_left, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_smul]; congr 1; simp only [mu]; ring
  rw [k1, k2] at hu
  linarith
 set z' := Dd X z
 have hz' : ∀ i : X, z' i = z i := fun i => De X z i.2
 have hS := Iw hsep hcol lam mu (fun p q => add_nonneg (hc1n p q) (hc1n q p))
  (fun p q => add_nonneg (hc2n p q) (hc2n q p)) (fun p q => add_comm _ _)
  (fun p q => add_comm _ _)
  (fun p q h => by simp only [lam, c1, dist_comm q p, if_neg h, add_zero])
  (fun p q h => by simp only [mu, c2, dist_comm q p, if_neg h, add_zero]) heq z'
 set N : AR → AR → ℝ := fun p q => ‖z' p - z' q‖ ^ 2
 have hNs : ∀ p q, N p q = N q p := fun p q => by simp only [N]; rw [norm_sub_rev]
 have hsym : ∀ c : AR → AR → ℝ, ∑ p ∈ X, ∑ q ∈ X, (c p q + c q p) * N p q =
   2 * ∑ p ∈ X, ∑ q ∈ X, c p q * N p q := by
  intro c
  simp only [add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q => c q p * N p q)]
  simp only [hNs]; ring
 have hB : ∑ i, η i * An X i z z =
   ∑ p ∈ X, ∑ q ∈ X, c1 p q * N p q - ∑ p ∈ X, ∑ q ∈ X, c2 p q * N p q := by
  simp only [Fintype.sum_sum_type, An, IA, real_inner_self_eq_norm_sq]
  rw [sub_eq_add_neg, ← J5 (fun p q => c1 p q * N p q),
   ← J5 (fun p q => c2 p q * N p q), ← Finset.sum_neg_distrib]
  congr 1
  ·refine Finset.sum_congr rfl fun i _ => ?_
   simp only [hc1, N, hz']; split_ifs <;> ring
  ·refine Finset.sum_congr rfl fun i _ => ?_
   simp only [hc2, N, hz']; split_ifs <;> ring
 have h1 := hsym c1
 have h2 := hsym c2
 simp only [lam, mu] at hS
 rw [hB]
 change ∑ p ∈ X, ∑ q ∈ X, (c2 p q + c2 q p) * N p q ≤
  ∑ p ∈ X, ∑ q ∈ X, (c1 p q + c1 q p) * N p q at hS
 linarith
end AO
theorem IH {X:Finset AR} (hsep:IsSeparated X)
  (hcol:¬Collinear ℝ (X:Set AR)) (v:AR→AR)
  (hU:∀x∈X,∀y∈X,dist x y=1→0≤ inner ℝ (x-y) (v x-v y))
  (hT:∀x∈X,∀y∈X,dist x y=diam X→inner ℝ (x-y) (v x-v y)≤0):
  AG X v:=by
 set v':X→AR:=fun x=>v x
 have hv:∀i,0≤Ak X i v':=by
  rintro (⟨x,y⟩ | ⟨x,y⟩)
  ·simp only [Ak,IC,v']
   split_ifs with h
   ·have :=hU x x.2 y y.2 h;linarith
   ·simp
  ·simp only [Ak,IC,v']
   split_ifs with h
   ·have :=hT x x.2 y y.2 h;linarith
   ·simp
 obtain ⟨M,δ,hδ,hsol⟩:=DP (Ak X) (An X)
  (fun η hη h0 z=>Ao hsep hcol η hη h0 z) v' hv
 refine ⟨M,δ,hδ,fun t ht=>?_⟩
 obtain ⟨z,hz,hfeas⟩:=hsol t ht
 refine ⟨Dd X z,fun x hx=>?_,fun x hx y hy hxy=>?_,fun x hx y hy hxy=>?_⟩
 ·rw [De X z hx]
  calc ‖z ⟨x,hx⟩-t•v x‖=‖(z-t•v') ⟨x,hx⟩‖:=rfl
   _≤‖z-t•v'‖:=norm_le_pi_norm _ _
   _≤M*t^2:=hz
 ·have h:=hfeas (Sum.inl (⟨x,hx⟩,⟨y,hy⟩))
  rw [Al] at h
  simp only [hxy,if_true,one_mul,one_pow] at h
  rw [De X z hx,De X z hy]
  nlinarith [dist_nonneg (x:=x+z ⟨x,hx⟩) (y:=y+z ⟨y,hy⟩)]
 ·have h:=hfeas (Sum.inr (⟨x,hx⟩,⟨y,hy⟩))
  rw [Am] at h
  simp only [hxy,if_true,one_mul] at h
  rw [De X z hx,De X z hy]
  have hD:0≤diam X:=by rw [←hxy];exact dist_nonneg
  nlinarith [dist_nonneg (x:=x+z ⟨x,hx⟩) (y:=y+z ⟨y,hy⟩)]
end
end FirstOrderLocking
end E99.AW
end
section
namespace E99.AY
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.A2 E99.Skeleton
def AH (A:Finset ℝ²):Prop:=
 ∃lam mu:ℝ²→ℝ²→ℝ,
  (∀ x y,0≤lam x y)∧(∀ x y,0≤ mu x y)∧
  (∀ x y,lam x y=lam y x)∧(∀ x y,mu x y=mu y x)∧
  (∀ x y,dist x y≠1→lam x y=0)∧
  (∀ x y,dist x y≠diam (A:Set ℝ²)→mu x y=0)∧
  (∀ x∈A,∀y∈A,dist x y=1→0<lam x y)∧
  ∀x∈A,∑y∈A,lam x y•(x-y)=∑y∈A,mu x y•(x-y)
theorem EU {A:Finset ℝ²}
  (h:AF A):AH A:=by
 obtain ⟨lam,mu,hlam0,hmu0,hlams,hmus,hlam1,hmuD,hlampos,-,heq⟩:=h
 exact ⟨lam,mu,hlam0,hmu0,hlams,hmus,hlam1,hmuD,hlampos,heq⟩
theorem Iv {A:Finset ℝ²}
  (hsep:∀x∈A,∀y∈A,x≠y→1≤dist x y) (hcol:¬Collinear ℝ (A:Set ℝ²)):
  Ac A:=fun lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z=>
 E99.AW.Iw (X:=A) hsep hcol lam mu hlam0 hmu0 hlams hmus hlam1 hmuD heq z
theorem IG {A:Finset ℝ²}
  (hsep:∀x∈A,∀y∈A,x≠y→1≤dist x y) (hcol:¬Collinear ℝ (A:Set ℝ²)):
  AX A:=fun v hU hT=>
 E99.AW.IH (X:=A) hsep hcol v hU hT
theorem separated {n:ℕ} {A:Finset ℝ²} (hA:AI n A):
 ∀x∈A,∀y∈A,x≠y→1≤dist x y:=fun x hx y hy hxy=>hA.1.2.1.1 x hx y hy hxy
theorem Gp {n:ℕ} {A:Finset ℝ²} (hA:AI n A) (hn:3≤n):
  ¬Collinear ℝ (A:Set ℝ²):=fun h=>
 Ia hA hn (h.subset (Finset.coe_subset.2 (Ih A)))
theorem Iu {n:ℕ} {A:Finset ℝ²} (hA:AI n A) (hn:3≤n):
 Ac A:=Iv (separated hA) (Gp hA hn)
theorem IF {n:ℕ} {A:Finset ℝ²} (hA:AI n A) (hn:3≤n):
  AX A:=
 IG (separated hA) (Gp hA hn)
theorem Ig {n:ℕ} {A:Finset ℝ²}
  (hA:AI n A) (hn:3≤n) (hstress:AH A):
  2*(skeleton A).card≤
   (Erdos99.JU (skeleton A)).card+(Erdos99.Bu (skeleton A)).card+2:=by
 obtain ⟨lam,mu,hlam0,hmu0,hlams,hmus,hlam1,hmuD,hlampos,heq⟩:=hstress
 exact Ie hA (Iu hA hn) (IF hA hn)
  lam mu hlam0 hmu0 hlams hmus hlam1 hmuD hlampos heq
theorem Ic {n:ℕ} {A:Finset ℝ²}
  (hA:AI n A) (hn:3≤n) (hstress:AF A):
  2*(skeleton A).card≤
   (Erdos99.JU (skeleton A)).card+(Erdos99.Bu (skeleton A)).card+2:=
 Ig hA hn
  (EU hstress)
end E99.AY
end
section
namespace E99.AS
open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology
open E99.A2 E99.Ad E99.Skeleton
lemma Aj {p q zp zq vp vq:ℝ²} {t M N:ℝ} (ht0:0<t) (ht1:t<1)
  (hlen:dist (p+zp) (q+zq)=dist p q)
  (hp:‖zp-t•vp‖≤M*t^2) (hq:‖zq-t•vq‖≤M*t^2)
  (hvp:‖vp‖≤N) (hvq:‖vq‖≤N):
  |⟪p-q,vp-vq⟫_ℝ| ≤(2* |M| *dist p q+2*(|M| +N)^2)*t:=by
 have hd:dist p q=‖p-q‖:=dist_eq_norm p q
 have hζ:zp-zq=t•(vp-vq)+((zp-t•vp)-(zq-t•vq)):=by
  rw [smul_sub]
  abel
 have hsq:‖(p-q)+(zp-zq)‖^2=‖p-q‖^2:=by
  have h2:(p-q)+(zp-zq)=(p+zp)-(q+zq):=by abel
  rw [h2,←dist_eq_norm,←dist_eq_norm,hlen]
 rw [norm_add_sq_real] at hsq
 have hin: ⟪p-q,zp-zq⟫_ℝ=
   t* ⟪p-q,vp-vq⟫_ℝ+ ⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ:=by
  have h:=congrArg (fun u:ℝ²=> ⟪p-q,u⟫_ℝ) hζ
  simp only [inner_add_right,real_inner_smul_right] at h
  exact h
 have key:2*(t* ⟪p-q,vp-vq⟫_ℝ)=
   -(2* ⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ)-‖zp-zq‖^2:=by
  rw [hin] at hsq
  linarith
 have ht2:t^2≤t:=by nlinarith
 have hM:M*t^2≤ |M| *t^2:=
  mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)
 have hr:‖(zp-t•vp)-(zq-t•vq)‖≤2*(|M| *t^2):=by
  have h:=norm_sub_le (zp-t•vp) (zq-t•vq)
  linarith
 have hdr: |⟪p-q,(zp-t•vp)-(zq-t•vq)⟫_ℝ| ≤‖p-q‖*(2*(|M| *t^2)):=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
 have hz:∀{z v:ℝ²},‖z-t•v‖≤M*t^2→‖v‖≤N→‖z‖≤t*(|M| +N):=by
  intro z v hzv hv
  have h1:‖z‖≤‖z-t•v‖+‖t•v‖:=by
   have h:=norm_add_le (z-t•v) (t•v)
   rw [sub_add_cancel] at h
   exact h
  have h2:‖t•v‖=t*‖v‖:=by
   rw [norm_smul,Real.norm_of_nonneg ht0.le]
  have h3: |M| *t^2≤ |M| *t:=mul_le_mul_of_nonneg_left ht2 (abs_nonneg M)
  have h4:t*‖v‖≤t*N:=mul_le_mul_of_nonneg_left hv ht0.le
  rw [h2] at h1
  linarith
 have hζn:‖zp-zq‖≤2*(t*(|M| +N)):=by
  have h:=norm_sub_le zp zq
  linarith [hz hp hvp,hz hq hvq]
 have hζ2:‖zp-zq‖^2≤(2*(t*(|M| +N)))^2:=
  pow_le_pow_left₀ (norm_nonneg _) hζn 2
 have hζ0:0≤‖zp-zq‖^2:=sq_nonneg _
 have hC:t*((2* |M| *dist p q+2*(|M| +N)^2)*t)=
   ‖p-q‖*(2*(|M| *t^2))+(2*(t*(|M| +N)))^2/2:=by
  rw [hd]
  ring
 obtain ⟨hdr1,hdr2⟩:=abs_le.mp hdr
 rw [abs_le]
 constructor
 ·refine le_of_mul_le_mul_left ?_ ht0
  rw [mul_neg,hC]
  linarith
 ·refine le_of_mul_le_mul_left ?_ ht0
  rw [hC]
  linarith
theorem FB {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  (hext:AX A) {v:ℝ²→ℝ²}
  (hU:∀x∈A,∀y∈A,dist x y=1→0≤ ⟪x-y,v x-v y⟫_ℝ)
  (hT:∀x∈A,∀y∈A,dist x y=diam (A:Set ℝ²)→ ⟪x-y,v x-v y⟫_ℝ≤0):
  AJ A v:=by
 obtain ⟨M,δ₁,hδ₁,hz⟩:=hext v hU hT
 obtain ⟨δ,hδ⟩:=DF hA.1.2.1.1
 obtain ⟨N,hN⟩:∃N:ℝ,N=∑x∈A,‖v x‖:=⟨_,rfl⟩
 have hN0:0≤N:=by
  rw [hN]
  exact Finset.sum_nonneg fun x _=>norm_nonneg _
 have hvN:∀x∈A,‖v x‖≤N:=by
  intro x hx
  rw [hN]
  exact Finset.single_le_sum (f:=fun x=>‖v x‖) (fun y _=>norm_nonneg _) hx
 have hD:0<diam (A:Set ℝ²):=lt_of_lt_of_le one_pos (Gu hA.1.2.1)
 have hc:0< |M| +N+1:=by linarith [abs_nonneg M]
 have hδ₂:0< min δ₁ (min 1 (δ/(4*(|M| +N+1)))):=
  lt_min hδ₁ (lt_min one_pos (div_pos hδ.1 (mul_pos four_pos hc)))
 have hbound:∀p∈A,∀q∈A,dist p q=1∨dist p q=diam (A:Set ℝ²)→
   ∀t:ℝ,0<t→t< min δ₁ (min 1 (δ/(4*(|M| +N+1))))→
    |⟪p-q,v p-v q⟫_ℝ| ≤(2* |M| *dist p q+2*(|M| +N)^2)*t:=by
  intro p hp q hq hpq t ht0 ht
  have ht1:t<δ₁:=lt_of_lt_of_le ht (min_le_left _ _)
  have ht2:t<1:=lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
  have ht3:t<δ/(4*(|M| +N+1)):=
   lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨z,hzv,hzU,hzT⟩:=hz t ⟨ht0,ht1⟩
  have hsmall:∀x∈A,‖z x‖<δ/4:=by
   intro x hx
   have h1:‖z x‖≤‖z x-t•v x‖+‖t•v x‖:=by
    have h:=norm_add_le (z x-t•v x) (t•v x)
    rw [sub_add_cancel] at h
    exact h
   have h2:‖t•v x‖=t*‖v x‖:=by
    rw [norm_smul,Real.norm_of_nonneg ht0.le]
   have h4:M*t^2≤ |M| *t:=by
    have h5:t^2≤t:=by nlinarith
    exact (mul_le_mul_of_nonneg_right (le_abs_self M) (sq_nonneg t)).trans
     (mul_le_mul_of_nonneg_left h5 (abs_nonneg M))
   have h6:t*‖v x‖≤t*N:=mul_le_mul_of_nonneg_left (hvN x hx) ht0.le
   have h7:t*(4*(|M| +N+1))<δ:=(lt_div_iff₀ (mul_pos four_pos hc)).mp ht3
   have h8:=hzv x hx
   rw [h2] at h1
   linarith
  have hf:∀x∈A,dist (x+z x) x<δ/4:=by
   intro x hx
   rw [dist_eq_norm,add_sub_cancel_left]
   exact hsmall x hx
  have hlock:=(Fv hA hδ (fun x=>x+z x) hf).mp
   ⟨fun x hx y hy hne=>by
      by_cases h1:dist x y=1
      ·exact hzU x hx y hy h1
      ·exact (hδ.Gw (f:=fun x=>x+z x) hf hx hy hne h1).le,
     fun x hx y hy=>by
      by_cases hne:x=y
      ·rw [hne,dist_self]
       exact hD.le
      ·by_cases h1:dist x y=diam (A:Set ℝ²)
       ·exact hzT x hx y hy h1
       ·exact (hδ.C6 (f:=fun x=>x+z x) hf hx hy hne h1).le⟩
  have hlen:dist (p+z p) (q+z q)=dist p q:=by
   rcases hpq with h1 | h1
   ·rw [h1]
    exact hlock.1 p hp q hq h1
   ·rw [h1]
    exact hlock.2 p hp q hq h1
  exact Aj ht0 ht2 hlen (hzv p hp) (hzv q hq) (hvN p hp) (hvN q hq)
 have hzero:∀p∈A,∀q∈A,dist p q=1∨dist p q=diam (A:Set ℝ²)→
   ⟪p-q,v p-v q⟫_ℝ=0:=by
  intro p hp q hq hpq
  exact abs_eq_zero.mp (le_antisymm (FL hδ₂ (hbound p hp q hq hpq))
   (abs_nonneg _))
 exact ⟨fun p hp q hq h=>hzero p hp q hq (Or.inl h),
  fun p hp q hq h=>hzero p hp q hq (Or.inr h)⟩
noncomputable def Bq (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):ℝ:=
 if dist x y=D then |μ (x,y)| else 0
lemma Bs {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y=D):
 Bq D μ x y= |μ (x,y)| :=if_pos h
lemma Bt {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y≠D):
 Bq D μ x y=0:=if_neg h
lemma Br (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):0≤ Bq D μ x y:=by
 by_cases h:dist x y=D
 ·rw [Bs h]
  exact abs_nonneg _
 ·exact (Bt h).ge
noncomputable def JH (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):ℝ:=
 Bq D μ x y+Bq D μ y x
lemma JJ (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):0≤ JH D μ x y:=
 add_nonneg (Br D μ x y) (Br D μ y x)
lemma JI (D:ℝ) (μ:ℝ²×ℝ²→ℝ) (x y:ℝ²):
 JH D μ x y=JH D μ y x:=add_comm _ _
lemma JK {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y≠D):
  JH D μ x y=0:=by
 have h':dist y x≠D:=by
  rw [dist_comm]
  exact h
 unfold JH
 rw [Bt h,Bt h',add_zero]
lemma JL {D:ℝ} {μ:ℝ²×ℝ²→ℝ} {x y:ℝ²} (h:dist x y=D)
  (hpos:0<μ (x,y)):0<JH D μ x y:=by
 unfold JH
 rw [Bs h]
 exact add_pos_of_pos_of_nonneg (abs_pos.mpr hpos.ne') (Br D μ y x)
lemma J6 (A:Finset ℝ²) (c:ℝ²→ℝ²→ℝ) (v:ℝ²→ℝ²):
  ∑x∈A,∑y∈A,c x y* ⟪x-y,v x-v y⟫_ℝ=
   ∑x∈A, ⟪∑ y∈A,(c x y+c y x)•(x-y),v x⟫_ℝ:=by
 have h1:∀x∈A, ⟪∑ y∈A,(c x y+c y x)•(x-y),v x⟫_ℝ=
   ∑y∈A,c x y* ⟪x-y,v x⟫_ℝ+∑y∈A,c y x* ⟪x-y,v x⟫_ℝ:=by
  intro x _
  rw [sum_inner,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _=>?_
  rw [real_inner_smul_left,add_mul]
 have h2:∑x∈A,∑y∈A,c x y* ⟪x-y,v y⟫_ℝ=
   -∑ x∈A,∑y∈A,c y x* ⟪x-y,v x⟫_ℝ:=by
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _=>?_
  rw [←Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _=>?_
  rw [←neg_sub x y,inner_neg_left,mul_neg]
 have h3:∑x∈A,∑y∈A,c x y* ⟪x-y,v x-v y⟫_ℝ=
   ∑x∈A,∑y∈A,c x y* ⟪x-y,v x⟫_ℝ-
    ∑x∈A,∑y∈A,c x y* ⟪x-y,v y⟫_ℝ:=by
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _=>?_
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _=>?_
  rw [inner_sub_right,mul_sub]
 rw [h3,h2,sub_neg_eq_add,Finset.sum_congr rfl h1,Finset.sum_add_distrib]
lemma J2 (A:Finset ℝ²) (D:ℝ) (μ:ℝ²×ℝ²→ℝ)
  (hμ:∀z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=D),0<μ z) (v:ℝ²→ℝ²):
  ∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=D),μ z* ⟪z.1-z.2,v z.1-v z.2⟫_ℝ=
   ∑x∈A, ⟪∑ y∈A,JH D μ x y•(x-y),v x⟫_ℝ:=by
 have h1:∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=D),
       μ z* ⟪z.1-z.2,v z.1-v z.2⟫_ℝ=
   ∑x∈A,∑y∈A,Bq D μ x y* ⟪x-y,v x-v y⟫_ℝ:=by
  rw [Finset.sum_filter,Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx=>Finset.sum_congr rfl fun y hy=>?_
  by_cases h:dist x y=D
  ·have hpos:=hμ (x,y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,h⟩)
   rw [Bs h,abs_of_pos hpos]
   exact if_pos h
  ·rw [Bt h,zero_mul]
   exact if_neg h
 rw [h1]
 exact J6 A (Bq D μ) v
noncomputable def row:(ℝ²×ℝ²) ⊕ (ℝ²×ℝ²)→(ℝ²→ℝ²) →ₗ[ℝ] ℝ:=
 Sum.elim (fun z=>CN z.1 z.2) (fun z=>-CN z.1 z.2)
lemma ID (z:ℝ²×ℝ²) (v:ℝ²→ℝ²):
 row (Sum.inl z) v= ⟪z.1-z.2,v z.1-v z.2⟫_ℝ:=rfl
lemma IE (z:ℝ²×ℝ²) (v:ℝ²→ℝ²):
 row (Sum.inr z) v=-⟪z.1-z.2,v z.1-v z.2⟫_ℝ:=rfl
theorem ES {n:ℕ} {A:Finset ℝ²} (hA:AI n A)
  (hext:AX A):AF A:=by
 have hmemU:∀z:ℝ²×ℝ²,z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=1)↔
   z.1∈A∧z.2∈A∧dist z.1 z.2=1:=by
  intro z
  rw [Finset.mem_filter,Finset.mem_product,and_assoc]
 have hmemT:∀z:ℝ²×ℝ²,
   z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²))↔
    z.1∈A∧z.2∈A∧dist z.1 z.2=diam (A:Set ℝ²):=by
  intro z
  rw [Finset.mem_filter,Finset.mem_product,and_assoc]
 obtain ⟨μ₀,hμ₀,hsum⟩:=Il
  (((A ×ˢ A).filter (fun z=>dist z.1 z.2=1)).disjSum
    ((A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²)))) row (by
    intro v hv
    have hflex:AJ A v:=FB hA hext
     (fun x hx y hy hxy=>
       hv (Sum.inl (x,y)) (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx,hy,hxy⟩)))
     (fun x hx y hy hxy=>by
       have h0:=hv (Sum.inr (x,y))
        (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx,hy,hxy⟩))
       rw [IE] at h0
       exact neg_nonneg.mp h0)
    intro e he
    rcases Finset.mem_disjSum.mp he with ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩
    ·obtain ⟨h1,h2,h3⟩:=(hmemU z).mp hz
     rw [ID]
     exact hflex.1 z.1 h1 z.2 h2 h3
    ·obtain ⟨h1,h2,h3⟩:=(hmemT z).mp hz
     rw [IE,hflex.2 z.1 h1 z.2 h2 h3,neg_zero])
 have hforce:∀v:ℝ²→ℝ²,
   ∑x∈A, ⟪∑ y∈A,JH 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y),v x⟫_ℝ=
    ∑x∈A, ⟪∑ y∈A,
     JH (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y),v x⟫_ℝ:=by
  intro v
  have h1:=hsum v
  rw [Finset.sum_disjSum] at h1
  have hU:∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=1),
        μ₀ (Sum.inl z)*row (Sum.inl z) v=
    ∑x∈A, ⟪∑ y∈A,JH 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y),v x⟫_ℝ:=
   J2 A 1 (fun z=>μ₀ (Sum.inl z))
    (fun z hz=>hμ₀ _ (Finset.inl_mem_disjSum.mpr hz)) v
  have hT:∑z∈(A ×ˢ A).filter (fun z=>dist z.1 z.2=diam (A:Set ℝ²)),
        μ₀ (Sum.inr z)*row (Sum.inr z) v=
    -∑ x∈A, ⟪∑ y∈A,
     JH (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y),v x⟫_ℝ:=by
   rw [←J2 A (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z))
    (fun z hz=>hμ₀ _ (Finset.inr_mem_disjSum.mpr hz)) v,←Finset.sum_neg_distrib]
   refine Finset.sum_congr rfl fun z _=>?_
   rw [IE,mul_neg]
  rw [hU,hT] at h1
  exact add_neg_eq_zero.mp h1
 have heq:∀x∈A,∑y∈A,JH 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y)=
   ∑y∈A,JH (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y):=by
  obtain ⟨F,hF⟩:∃F:ℝ²→ℝ²,∀x,F x=
    ∑y∈A,JH 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y)-
     ∑y∈A,JH (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y):=
   ⟨_,fun _=>rfl⟩
  have h0:∑x∈A, ⟪F x,F x⟫_ℝ=0:=by
   have h1:∀x∈A, ⟪F x,F x⟫_ℝ=
     ⟪∑ y∈A,JH 1 (fun z=>μ₀ (Sum.inl z)) x y•(x-y),F x⟫_ℝ-
      ⟪∑ y∈A,JH (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)) x y•(x-y),
       F x⟫_ℝ:=by
    intro x _
    rw [←inner_sub_left,←hF x]
   rw [Finset.sum_congr rfl h1,Finset.sum_sub_distrib,hforce F,sub_self]
  intro x hx
  have h2:=(Finset.sum_eq_zero_iff_of_nonneg (fun x _=>real_inner_self_nonneg)).mp h0 x hx
  have h3:F x=0:=inner_self_eq_zero.mp h2
  rw [hF x] at h3
  exact sub_eq_zero.mp h3
 exact ⟨JH 1 (fun z=>μ₀ (Sum.inl z)),
  JH (diam (A:Set ℝ²)) (fun z=>μ₀ (Sum.inr z)),
  fun x y=>JJ _ _ x y,fun x y=>JJ _ _ x y,
  fun x y=>JI _ _ x y,fun x y=>JI _ _ x y,
  fun x y h=>JK h,fun x y h=>JK h,
  fun x hx y hy h=>JL h
   (hμ₀ _ (Finset.inl_mem_disjSum.mpr ((hmemU _).mpr ⟨hx,hy,h⟩))),
  fun x hx y hy h=>JL h
   (hμ₀ _ (Finset.inr_mem_disjSum.mpr ((hmemT _).mpr ⟨hx,hy,h⟩))),
  heq⟩
end E99.AS
end
section
namespace E99.AZ
open Set Metric EuclideanGeometry
open scoped InnerProductSpace
open E99.A2 E99.Skeleton
theorem ET {n:ℕ} {A:Finset ℝ²}
  (hA:AI n A) (hn:3≤n):AF A:=
 E99.AS.ES hA (E99.AY.IF hA hn)
theorem Ib {n:ℕ} {A:Finset ℝ²} (hA:AI n A) (hn:3≤n):
  2*(skeleton A).card≤
   (Erdos99.JU (skeleton A)).card+(Erdos99.Bu (skeleton A)).card+2:=
 E99.AY.Ic hA hn
  (ET hA hn)
end E99.AZ
end
namespace E99.Reduction.StepH3
open EuclideanGeometry
lemma mem_hullVertices_iff {X:Finset ℝ²} {x:ℝ²}:
  x∈Erdos99.EY X↔
   x∈X∧x∈Set.extremePoints ℝ (convexHull ℝ (X:Set ℝ²)):=by
 simp only [Erdos99.EY,Finset.mem_filter]
lemma fromRel_eq_contactGraph (X:Finset ℝ²):
  SimpleGraph.fromRel (fun x y:X=>dist (x:ℝ²) y=1)=Erdos99.BA X:=by
 ext x y
 rw [SimpleGraph.fromRel_adj]
 change x≠y∧(dist (x:ℝ²) y=1∨dist (y:ℝ²) x=1)↔dist (x:ℝ²) y=1
 constructor
 ·rintro ⟨-,h | h⟩
  ·exact h
  ·rw [dist_comm]
   exact h
 ·intro h
  refine ⟨fun hxy=>?_,Or.inl h⟩
  rw [hxy,dist_self] at h
  exact zero_ne_one h
lemma unitEdges_eq (X:Finset ℝ²):
  ((X ×ˢ X).filter (fun z=>dist z.1 z.2=1)).image (fun z=>s(z.1,z.2))=
    Erdos99.JU X:=by
 ext e
 simp only [Erdos99.JU,Finset.mem_image,Finset.mem_filter,Finset.mem_product]
lemma diamPairs_eq (X:Finset ℝ²):
  ((X ×ˢ X).filter (fun z=>z.1≠z.2∧dist z.1 z.2=Metric.diam (X:Set ℝ²))).image
      (fun z=>s(z.1,z.2))=Erdos99.Bu X:=by
 ext e
 simp only [Erdos99.Bu,Finset.mem_image]
 constructor
 ·rintro ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  rw [Finset.mem_filter] at hz⊢
  exact hz
 ·rintro ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  rw [Finset.mem_filter] at hz⊢
  exact hz
theorem isContactMinimal_iff_written (n:ℕ) (A:Finset ℝ²):
  E99.A2.AI n A↔
   (let T:Finset ℝ²→Prop:=fun B=>B.card=n∧Erdos99.HasMinDist1 B∧
      IsMinOn (fun C:Finset ℝ²=>Metric.diam (C:Set ℝ²))
       {C:Finset ℝ² | C.card=n∧Erdos99.HasMinDist1 C} B∧
      ¬∃p∈B,∃q∈B,∃r∈B,dist p q=1∧dist q r=1∧dist p r=1
     let u:Finset ℝ²→ℕ:=fun B=>((B ×ˢ B).filter (fun z=>dist z.1 z.2=1)).card
     let d:Finset ℝ²→ℕ:=fun B=>
      ((B ×ˢ B).filter (fun z=>dist z.1 z.2=Metric.diam (B:Set ℝ²))).card
     T A∧∀B:Finset ℝ²,T B→u A≤u B∧(u B=u A→d A≤d B)):=
 Iff.rfl
theorem skeleton_eq_written (A:Finset ℝ²):
  E99.Skeleton.skeleton A=A.filter (fun p=>∃q∈A,dist p q=1):=
 rfl
lemma written_of_interface {X:Finset ℝ²}
  (h4:¬Collinear ℝ (X:Set ℝ²))
  (h5:∀x∈X,x∉Erdos99.EY X→∀ν:ℝ²,ν≠0→
    ∃y∈X,dist x y=1∧0< inner ℝ (y-x) ν)
  (h6:(Erdos99.BA X).Connected)
  (h8:2*X.card≤(Erdos99.JU X).card+(Erdos99.Bu X).card+2):
  ¬Collinear ℝ (X:Set ℝ²)∧
   (∀ x∈X,x∉Set.extremePoints ℝ (convexHull ℝ (X:Set ℝ²))→∀ν:ℝ²,ν≠0→
     ∃y∈X,dist x y=1∧0< inner ℝ (y-x) ν)∧
   (SimpleGraph.fromRel (fun x y:X=>dist (x:ℝ²) y=1)).Connected∧
   2*X.card≤
    (((X ×ˢ X).filter (fun z=>dist z.1 z.2=1)).image (fun z=>s(z.1,z.2))).card+
    (((X ×ˢ X).filter (fun z=>z.1≠z.2∧dist z.1 z.2=Metric.diam (X:Set ℝ²))).image
      (fun z=>s(z.1,z.2))).card+2:=by
 refine ⟨h4,fun x hx hxe ν hν=>
  h5 x hx (fun hv=>hxe (mem_hullVertices_iff.1 hv).2) ν hν,?_,?_⟩
 ·rw [fromRel_eq_contactGraph]
  exact h6
 ·rw [unitEdges_eq,diamPairs_eq]
  exact h8
theorem holds:OMA.R_Erdos99_erdos_99_R2_H2_R1.H3:=by
 unfold OMA.R_Erdos99_erdos_99_R2_H2_R1.H3
 exact fun n hn A hA=>
  have hA':E99.A2.AI n A:=hA
  written_of_interface (X:=E99.Skeleton.skeleton A)
   (E99.Skeleton.Ia hA' hn) (E99.Skeleton.IX hA')
   (E99.Skeleton.IW hA') (E99.AZ.Ib hA' hn)
end E99.Reduction.StepH3
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R2_H2_R1.H3 := E99.Reduction.StepH3.holds
