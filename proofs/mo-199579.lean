import OMAStatements.S_mo_199579
import Mathlib

/-!
# Secondary fans in height coordinates and after passage to the quotient

The coarsest subdivision identifies the entire affine-evaluation subspace.
On the pointed side, the image of a coordinate vector is zero or generates
a ray of the fan. Rescaling those vectors positively does not change the
test by complementary cones. A strictly positive dependence then gives the
normalization in which constant functions are affine evaluations.

The affine reconstruction below generalizes the argument in my proof for
MO 268789, lefttosolve2/open-math-agents #264478.
-/

open OMA.S_mo_199579 Finset Module

namespace FanRecognition
section Affine
variable {n d : ℕ} [NeZero n]

private noncomputable def evalMap (p : Points n d) :
    (ℝ × V d) →ₗ[ℝ] (V n) where
  toFun := evalForm p
  map_add' x y := by ext i; simp [evalForm]; ring
  map_smul' c x := by ext i; simp [evalForm, mul_add]

/-- If the rows of allowable evaluations form a space of dimension d+1
containing the constants, read off d coordinates after subtracting the
value at label zero. This realizes the same face family with actual points. -/
private theorem points_of_space (W : Submodule ℝ (V n))
    (dim : finrank ℝ W = d+1) (unit : (fun _ : Fin n => (1 : ℝ)) ∈ W) :
    ∃ p : Points n d, Function.Injective (evalForm p) ∧
      ∀ x : V n, x ∈ W ↔ ∃ a, evalForm p a = x := by
  let L : W →ₗ[ℝ] ℝ := (LinearMap.proj (0 : Fin n)).comp W.subtype
  have onto : Function.Surjective L := by
    intro t
    refine ⟨⟨_, W.smul_mem t unit⟩, ?_⟩
    change t * 1 = t
    exact mul_one _
  have dk : finrank ℝ (Fin d → ℝ) = finrank ℝ (LinearMap.ker L) := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_self, dim] at h
    rw [finrank_pi, Fintype.card_fin]
    omega
  let _ : Module.Free ℝ (LinearMap.ker L) := Module.Free.of_divisionRing ℝ (LinearMap.ker L)
  let e : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.ker L :=
    LinearEquiv.ofFinrankEq (Fin d → ℝ) (LinearMap.ker L) dk
  let g : (Fin d → ℝ) →ₗ[ℝ] (V n) :=
    W.subtype.comp ((LinearMap.ker L).subtype.comp e.toLinearMap)
  let p : Points n d := fun i => (LinearMap.proj i).comp g
  have atZero (a : ℝ × V d) : evalForm p a 0 = a.1 := by
    have h : g a.2 0 = 0 := (e a.2).property
    change a.1 + g a.2 0 = a.1
    rw [h,add_zero]
  refine ⟨p, ?_, ?_⟩
  · intro x y h
    have eq : x.1 = y.1 := by rw [← atZero x, ← atZero y, h]
    refine Prod.ext eq (e.injective ?_)
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have atI : x.1 + g x.2 i = y.1 + g y.2 i := congrFun h i
    rw [eq] at atI
    exact add_left_cancel atI
  · intro x
    constructor
    · intro hx
      let y : W := ⟨_,W.sub_mem hx (W.smul_mem (x 0) unit)⟩
      have hy : y ∈ LinearMap.ker L := by
        change x 0 - x 0 * 1 = 0
        ring
      obtain ⟨z,hz⟩ := e.surjective ⟨y,hy⟩
      refine ⟨(x 0,z), ?_⟩
      funext i
      have he : g z i = x i - x 0 * 1 :=
        congrArg (fun r : LinearMap.ker L => r.val.val i) hz
      change x 0 + g z i = x i
      rw [he]
      ring
    · rintro ⟨a,rfl⟩
      have hg : g a.2 ∈ W := (e a.2).val.property
      have he : evalForm p a = a.1 • (fun _ : Fin n => (1:ℝ)) + g a.2 := by
        funext i
        change a.1 + g a.2 i = a.1 * 1 + g a.2 i
        rw [mul_one]
      rw [he]
      exact W.add_mem (W.smul_mem _ unit) hg

end Affine

variable {m n k : ℕ}

private def regular (p : Points n k) (h g : V n) : Prop :=
  ∀ A, lower p h A ↔ lower p g A

private lemma memRange {p : Points n k} {x : V n} :
    x ∈ LinearMap.range (evalMap p) ↔ ∃ a, evalForm p a = x := Iff.rfl

private lemma lower_range (p : Points n k) (h : V n) (A : Finset (Fin n)) :
    lower p h A ↔ translate (LinearMap.range (evalMap p)) h A := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,⟨z,rfl⟩,hz⟩
  · rintro ⟨x,⟨z,rfl⟩,hz⟩
    exact ⟨z,hz⟩

private lemma coarsest (p : Points n k) (h : V n) :
    regular p h 0 ↔ h ∈ LinearMap.range (evalMap p) := by
  let W := LinearMap.range (evalMap p)
  constructor
  · intro sameCells
    have emptySlack : lower p 0 univ := by
      apply (lower_range _ _ _).mpr
      exact ⟨0,W.zero_mem,by simp [supportOff]⟩
    obtain ⟨a,ha⟩ := (sameCells univ).mpr emptySlack
    refine memRange.mpr ⟨a,?_⟩
    funext i
    exact (sub_eq_zero.mp ((ha i).1 (mem_univ _))).symm
  · intro hh A
    rw [lower_range,lower_range]
    constructor
    · rintro ⟨x,hx,hs⟩
      refine ⟨x-h,W.sub_mem hx hh,?_⟩
      rwa [zero_sub,neg_sub]
    · rintro ⟨x,hx,hs⟩
      refine ⟨h+x,W.add_mem hh hx,?_⟩
      simpa only [sub_add_cancel_left,zero_sub] using hs

private lemma common_iff (F : Fan n) (h : V n) :
    h ∈ common F ↔ same F h 0 ∧ same F (-h) 0 := by
  simp only [common,Submodule.mem_iInf,LinearMap.mem_ker]
  constructor
  · intro hm
    constructor
    · intro C hc
      exact ⟨fun _ l _ => by simp,fun _ l hl => (hm C hc l hl).ge⟩
    · intro C hc
      exact ⟨fun _ l _ => by simp,fun _ l hl => by simp [hm C hc l hl]⟩
  · rintro ⟨h₁,h₂⟩ C hc l hl
    have h0 : ∀ g ∈ C, 0 ≤ g 0 := fun g _ => by simp
    have a := (h₁ C hc).mpr h0 l hl
    have b := (h₂ C hc).mpr h0 l hl
    rw [map_neg,neg_nonneg] at b
    exact le_antisymm b a

private lemma dimension {p : Points n k} (h : Function.Injective (evalForm p)) :
    finrank ℝ (LinearMap.range (evalMap p)) = k + 1 := by
  have h' : Function.Injective (evalMap p) := h
  rw [LinearMap.finrank_range_of_inj h',finrank_prod,finrank_self,finrank_pi,
    Fintype.card_fin,Nat.add_comm]

private lemma constant (p : Points n k) : (fun _ => (1:ℝ)) ∈ LinearMap.range (evalMap p) :=
  memRange.mpr ⟨(1,0),by ext i; simp [evalForm]⟩

private theorem height [NeZero n] (k : ℕ) (F : Fan n) :
    secondary k F (LinearMap.id : V n →ₗ[ℝ] V n) ↔ heightTest k F := by
  constructor
  · rintro ⟨p,⟨hinj,hv⟩,hf⟩
    have eq : common F = LinearMap.range (evalMap p) := by
      ext x
      have hy (y : V n) : same F y 0 ↔ y ∈ LinearMap.range (evalMap p) :=
        (hf y 0).trans (coarsest p y)
      rw [common_iff, hy, hy, Submodule.neg_mem_iff]
      exact and_self_iff
    unfold heightTest
    rw [eq]
    refine ⟨dimension hinj,constant p,?_,?_⟩
    · intro i
      obtain ⟨a,ha⟩ := hv i
      exact ⟨_,⟨a,rfl⟩,ha⟩
    · intro h g
      simpa only [LinearMap.id_apply,lower_range] using hf h g
  · rintro ⟨dim,unit,vert,test⟩
    obtain ⟨p,inj,mem⟩ := points_of_space (common F) dim unit
    have eq : common F = LinearMap.range (evalMap p) := by
      ext x
      exact (mem x).trans memRange.symm
    refine ⟨p,⟨inj,?_⟩,?_⟩
    · intro i
      obtain ⟨x,hx,hs⟩ := vert i
      obtain ⟨a,rfl⟩ := (mem x).mp hx
      exact ⟨a,hs⟩
    · intro h g
      simpa only [LinearMap.id_apply,lower_range,← eq] using test h g

private lemma same_zero {F : Fan m} (pt : pointed F) (x : V m) :
    same F x 0 ↔ x = 0 := by
  exact ⟨pt x, by rintro rfl; intro C _; exact Iff.rfl⟩

private lemma ray_reps (F : Fan m) : ∃ S, representsRays F S := by
  classical
  let stamp (x : V m) : ↥F → Bool :=
    fun C => decide (∀ l ∈ C.val, 0 ≤ l x)
  let B : Finset (↥F → Bool) :=
    univ.filter fun b => ∃ x, ray F x ∧ stamp x = b
  have wit (b : ↥B) : ∃ x, ray F x ∧ stamp x = b.val :=
    (mem_filter.mp b.property).2
  choose chooseRay spec using wit
  refine ⟨univ.image chooseRay, ?_, ?_⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    exact (spec b).1
  · intro x hx
    let b : ↥B := ⟨stamp x,mem_filter.mpr ⟨mem_univ _,x,hx,rfl⟩⟩
    refine ⟨chooseRay b,mem_image_of_mem _ (mem_univ _), ?_⟩
    intro C hc
    have eq : stamp x ⟨C,hc⟩ = stamp (chooseRay b) ⟨C,hc⟩ :=
      congrFun (spec b).2.symm ⟨C,hc⟩
    simpa only [stamp,decide_eq_decide] using eq

private lemma cone_lower {q : V n →ₗ[ℝ] V m} {p : Points n k}
    (ker : q.ker = LinearMap.range (evalMap p)) (h : V n) (A : Finset (Fin n)) :
    cone q A (q h) ↔ lower p h A := by
  rw [lower_range,← ker]
  constructor
  · rintro ⟨w,hw,he⟩
    refine ⟨h-w,LinearMap.mem_ker.mpr ?_,?_⟩
    · rw [map_sub,he,sub_self]
    · rwa [sub_sub_cancel]
  · rintro ⟨x,hx,hpos⟩
    exact ⟨_,hpos, by rw [map_sub,LinearMap.mem_ker.mp hx,sub_zero]⟩

private lemma dim_add {q : V n →ₗ[ℝ] V m} (onto : Function.Surjective q) :
    m + finrank ℝ q.ker = n := by
  have h := q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at h
  simpa only [V,finrank_pi,Fintype.card_fin] using h

private lemma necessary {F : Fan m} (pt : pointed F) {q : V n →ₗ[ℝ] V m}
    (onto : Function.Surjective q) (sec : secondary k F q) :
    n = m + k + 1 ∧ passes F q := by
  obtain ⟨p,⟨inj,vert⟩,hf⟩ := sec
  have ker : q.ker = LinearMap.range (evalMap p) := by
    ext h
    rw [LinearMap.mem_ker,← coarsest,← same_zero pt,← map_zero q]
    exact hf h 0
  refine ⟨?_,onto,?_,?_,?_⟩
  · have hd := dim_add onto
    rw [ker,dimension inj] at hd
    omega
  · refine ⟨fun _ => 1,by simp [supportOff],?_⟩
    apply LinearMap.mem_ker.mp
    rw [ker]
    exact constant p
  · intro i
    obtain ⟨a,ha⟩ := vert i
    refine ⟨_,ha,LinearMap.mem_ker.mp ?_⟩
    rw [ker]
    exact memRange.mpr ⟨a,rfl⟩
  · intro y z
    obtain ⟨h,rfl⟩ := onto y
    obtain ⟨g,rfl⟩ := onto z
    simp only [cone_lower ker]
    exact hf h g

/-- Positive changes of scale of the individual columns leave every
complementary positive span unchanged. -/
private noncomputable def scale (s : V n) : V n →ₗ[ℝ] V n where
  toFun x i := s i * x i
  map_add' x y := by ext; simp [mul_add]
  map_smul' c x := by ext; simp [mul_left_comm]

private lemma scale_onto {s : V n} (hs : ∀ i, 0 < s i) :
    Function.Surjective (scale s) := by
  intro x
  exact ⟨fun i => x i / s i,funext fun i => mul_div_cancel₀ _ (hs i).ne'⟩

private lemma scaled_cone (q : V n →ₗ[ℝ] V m) {s : V n} (hs : ∀ i, 0 < s i)
    (A : Finset (Fin n)) (y : V m) :
    cone (q.comp (scale s)) A y ↔ cone q A y := by
  constructor
  · rintro ⟨w,hw,hq⟩
    refine ⟨scale s w,?_,hq⟩
    intro i
    change (i ∈ A → s i * w i = 0) ∧ _
    exact ⟨fun hi => by rw [(hw i).1 hi,mul_zero],
      fun hi => mul_pos (hs i) ((hw i).2 hi)⟩
  · rintro ⟨w,hw,hq⟩
    obtain ⟨x,rfl⟩ := scale_onto hs w
    refine ⟨x,?_,hq⟩
    intro i
    have h : (i ∈ A → s i * x i = 0) ∧ (i ∉ A → 0 < s i * x i) := hw i
    simpa only [mul_eq_zero,(hs i).ne',false_or,mul_pos_iff_of_pos_left (hs i)] using h

private lemma scaled {q : V n →ₗ[ℝ] V m} {F : Fan m} (test : passes F q)
    {s : V n} (hs : ∀ i, 0 < s i) : passes F (q.comp (scale s)) := by
  refine ⟨test.1.comp (scale_onto hs), (scaled_cone q hs _ _).mpr test.2.1,
    fun i => (scaled_cone q hs _ _).mpr (test.2.2.1 i), ?_⟩
  intro y z
  simp only [scaled_cone q hs]
  exact test.2.2.2 y z

private lemma sufficient [NeZero n] {F : Fan m} {q : V n →ₗ[ℝ] V m}
    (dim : n = m + k + 1) (test : passes F q) :
    ∃ L : V n →ₗ[ℝ] V m, Function.Surjective L ∧ secondary k F L := by
  obtain ⟨w,hw,zero⟩ := test.2.1
  have pos (i : Fin n) : 0 < w i := (hw i).2 (notMem_empty _)
  let L := q.comp (scale w)
  have ht : passes F L := scaled test pos
  have unit : (fun _ => (1:ℝ)) ∈ L.ker := by
    apply LinearMap.mem_ker.mpr
    have h : scale w (fun _ => 1) = w := funext fun i => mul_one _
    exact (congrArg q h).trans zero
  have dk : finrank ℝ L.ker = k+1 := by
    have hd := dim_add ht.1
    omega
  obtain ⟨p,inj,mem⟩ := points_of_space L.ker dk unit
  have ker : L.ker = LinearMap.range (evalMap p) := by
    ext x
    exact (mem x).trans memRange.symm
  refine ⟨L,ht.1,p,⟨inj,?_⟩,?_⟩
  · intro i
    obtain ⟨v,hv,hzero⟩ := ht.2.2.1 i
    obtain ⟨a,rfl⟩ := (mem v).mp (LinearMap.mem_ker.mpr hzero)
    exact ⟨a,hv⟩
  · intro h g
    simpa only [cone_lower ker] using ht.2.2.2 (L h) (L g)

/-- The complement of one label isolates exactly its column ray.
This is why arbitrary unknown Gale vectors are unnecessary. -/
private lemma column_ray {q : V n →ₗ[ℝ] V m} {F : Fan m} (test : passes F q)
    (i : Fin n) (nz : q (Pi.single i 1) ≠ 0) :
    ray F (q (Pi.single i 1)) := by
  refine ⟨nz,?_⟩
  intro y hy
  let A := (univ : Finset (Fin n)).erase i
  have atI : cone q A (q (Pi.single i 1)) := by
    refine ⟨Pi.single i 1, ?_, rfl⟩
    intro j
    by_cases eq : j = i
    · simp [A,eq]
    · simp [A,eq]
  obtain ⟨w,hw,he⟩ := ((test.2.2.2 _ _).mp hy A).mp atI
  have eq : w = w i • (Pi.single i (1:ℝ) : V n) := by
    funext j
    by_cases h : j = i
    · simp [h]
    · have ez : w j = 0 := (hw j).1 (by simp [A,h])
      simp [h, ez]
  exact ⟨w i,(hw i).2 (by simp [A]),he.symm.trans ((congrArg q eq).trans
    (map_smul q (w i) (Pi.single i 1)))⟩

private lemma extract {q : V n →ₗ[ℝ] V m} {F : Fan m} (test : passes F q)
    {S : Finset (V m)} (rep : representsRays F S) : fromList n F S := by
  classical
  have chooseOne (i : Fin n) : ∃ c : V m, ∃ a : ℝ, (c = 0 ∨ c ∈ S) ∧
      0 < a ∧ c = a • q (Pi.single i 1) := by
    by_cases h : q (Pi.single i 1) = 0
    · exact ⟨0,1,.inl rfl,one_pos,by simp [h]⟩
    have hr := column_ray test i h
    obtain ⟨v,hv,he⟩ := rep.2 _ hr
    obtain ⟨a,ha,eq⟩ := hr.2 _ he
    exact ⟨v,a,.inr hv,ha,eq⟩
  choose c a spec using chooseOne
  have eq : columns c = q.comp (scale a) := by
    apply LinearMap.ext
    intro x
    have split : (∑ i, (x i * a i) • (Pi.single i (1:ℝ) : V n)) = scale a x := by
      ext j
      simp [scale,Finset.sum_apply,Pi.single_apply,mul_ite,mul_comm]
    change (∑ i, x i • c i) = q (scale a x)
    rw [← split,map_sum]
    apply sum_congr rfl
    intro i _
    rw [(spec i).2.2,smul_smul,map_smul]
  refine ⟨c,fun i => (spec i).1, ?_⟩
  rw [eq]
  exact scaled test (fun i => (spec i).2.1)

end FanRecognition

open FanRecognition

theorem OMA.solution : type_of% @OMA.S_mo_199579.main := by
  intro n k hn
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨height k,?_⟩
  intro m F pt
  refine ⟨ray_reps F, ?_⟩
  intro S rep
  constructor
  · rintro ⟨q,onto,hq⟩
    obtain ⟨dim,test⟩ := necessary pt onto hq
    exact ⟨dim,extract test rep⟩
  · rintro ⟨dim,c,_,hc⟩
    exact sufficient dim hc
