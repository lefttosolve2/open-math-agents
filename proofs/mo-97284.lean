import OMAStatements.S_mo_97284
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
open OMA.S_mo_97284 OnePoint Complex
open scoped Matrix Classical

namespace Octa
noncomputable section
variable {f g : M}

lemma ident : Mob (Equiv.refl P) := ⟨1, fun z => (one_smul _ z).symm⟩

lemma compose (hf : Mob f) (hg : Mob g) : Mob (f.trans g) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨b*a, fun x => by rw [Equiv.trans_apply, hb, ha, mul_smul]⟩

lemma reverse (hf : Mob f) : Mob f.symm := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a⁻¹, fun x => ?_⟩
  apply f.injective
  rw [Equiv.apply_symm_apply, ha, smul_inv_smul]

lemma preserves (hf : Pres f) (hg : Pres g) : Pres (f.trans g) :=
  ⟨compose hf.1 hg.1, fun x => (hg.2 (f x)).trans (hf.2 x)⟩

lemma revPres (hf : Pres f) : Pres f.symm :=
  ⟨reverse hf.1, fun x => by simpa using (hf.2 (f.symm x)).symm⟩

lemma affine (hf : Mob f) (hi : f ∞ = ∞) :
    ∃ a b : ℂ, ∀ z : ℂ, f z = ↑(a*z+b) := by
  obtain ⟨g, hg⟩ := hf
  rw [hg, OnePoint.smul_infty_eq_self_iff] at hi
  have hd : g 1 1 ≠ 0 := by
    intro h
    exact g.det_ne_zero (by simp [Matrix.det_fin_two, hi, h])
  refine ⟨g 0 0 / g 1 1, g 0 1 / g 1 1, fun z => ?_⟩
  rw [hg, OnePoint.smul_some_eq_ite]
  simp [hi, hd, add_div, div_mul_eq_mul_div]

lemma mkAffine (a b : ℂ) (ha : a ≠ 0) :
    ∃ f : M, Mob f ∧ f ∞ = ∞ ∧ ∀ z : ℂ, f z = ↑(a*z+b) := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a,b;0,1]
    (by simp [Matrix.det_fin_two, ha])
  refine ⟨MulAction.toPerm g, ⟨g, fun _ => rfl⟩, ?_, ?_⟩
  · exact OnePoint.smul_infty_eq_self_iff.mpr rfl
  · intro z
    change g • (z : P) = _
    rw [OnePoint.smul_some_eq_ite]
    change (if (0 : ℂ) * z + 1 = 0 then (∞ : P) else ↑((a*z+b) / (0*z+1))) = _
    simp

lemma infmem : (∞ : P) ∈ base := Finset.mem_insert_self _ _
lemma finmem (z : ℂ) : (z : P) ∈ base ↔ z ∈ pts := by
  simp [base]
lemma im1 : (1 : ℂ) ≠ I := by intro h; simpa using congrArg Complex.im h
lemma im2 : (-1 : ℂ) ≠ I := by intro h; simpa using congrArg Complex.im h
lemma im3 : (1 : ℂ) ≠ -I := by intro h; simpa using congrArg Complex.im h
lemma im4 : (-1 : ℂ) ≠ -I := by intro h; simpa using congrArg Complex.im h
lemma im5 : I ≠ -I := by intro h; have hh := congrArg Complex.im h; norm_num at hh
lemma u4 : U.card = 4 := by
  unfold U
  rw [Finset.card_insert_of_notMem (by norm_num [im1,im3]),
    Finset.card_insert_of_notMem (by simp [im2,im1]),
    Finset.card_insert_of_notMem (by simp [im5]), Finset.card_singleton]
lemma pts_card : pts.card = 5 := by
  rw [pts, Finset.card_insert_of_notMem (by simp [U, I_ne_zero.symm]), u4]
lemma pts_sum : ∑ z ∈ pts, z = 0 := by
  unfold pts U
  rw [Finset.sum_insert (by simp [I_ne_zero.symm]), Finset.sum_insert (by norm_num [im1,im3]),
    Finset.sum_insert (by simp [im2,im1]), Finset.sum_insert (by simp [im5]),
    Finset.sum_singleton]
  ring
lemma b6 : base.card = 6 := by
  have h : (0:ℂ) ∉ U := by simp [U, I_ne_zero.symm]
  have hi : Function.Injective (fun z : ℂ => (z : P)) := OnePoint.coe_injective
  unfold base pts
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ hi,
    Finset.card_insert_of_notMem h, u4]
lemma keep (hf : Mob f) (h : ∀ x ∈ base, f x ∈ base) : Pres f := by
  have he : base.image f = base := Finset.eq_of_subset_of_card_le
    (by intro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; exact h x hx)
    (by rw [Finset.card_image_of_injective _ f.injective])
  refine ⟨hf, fun x => ⟨fun hx => ?_, h x⟩⟩
  rw [← he] at hx
  obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp hx
  exact f.injective heq ▸ hz

lemma rot (hf : Mob f) (hi : f ∞ = ∞) :
    Pres f ↔ ∃ u ∈ U, ∀ z : ℂ, f z = ↑(u*z) := by
  constructor
  · intro hp
    obtain ⟨a,b,he⟩ := affine hf hi
    let l : ℂ → ℂ := fun z => a*z+b
    have hi' : Function.Injective l := by
      intro u v h
      apply OnePoint.coe_injective
      apply f.injective
      rw [he, he, OnePoint.coe_eq_coe]
      exact h
    have hl (z : ℂ) : l z ∈ pts ↔ z ∈ pts := by
      rw [← finmem, ← finmem]
      change (↑(a*z+b) : P) ∈ base ↔ (z : P) ∈ base
      rw [← he]; exact hp.2 z
    have hs : pts.image l = pts := Finset.eq_of_subset_of_card_le
      (by intro y hy; obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy; exact (hl x).mpr hx)
      (by rw [Finset.card_image_of_injective _ hi'])
    have hsum : ∑ z ∈ pts, l z = ∑ z ∈ pts, z := by
      calc
        _ = ∑ z ∈ pts.image l, z := by rw [Finset.sum_image hi'.injOn]
        _ = _ := by rw [hs]
    have hb : b = 0 := by
      unfold l at hsum
      rw [Finset.sum_add_distrib, ← Finset.mul_sum pts (fun z : ℂ => z) a, pts_sum, mul_zero, zero_add, Finset.sum_const, pts_card, nsmul_eq_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
    subst b
    have ha : a ∈ pts := by simpa [l] using (hl 1).mpr (by simp [pts,U])
    have hn : a ≠ 0 := by
      intro hz
      apply zero_ne_one (α := ℂ)
      apply hi'
      simp [l,hz]
    exact ⟨a, (Finset.mem_insert.mp ha).resolve_left hn, fun z => by simpa using he z⟩
  · rintro ⟨u,hu,h⟩
    apply keep hf
    intro x hx
    cases x using OnePoint.rec with
    | infty => rw [hi]; exact infmem
    | coe z =>
      rw [h, finmem]
      rw [finmem] at hx
      simp [pts,U] at hu hx ⊢
      rcases hu with rfl|rfl|rfl|rfl <;>
        rcases hx with rfl|rfl|rfl|rfl|rfl <;> simp [I_mul_I]

lemma rotation {u : ℂ} (hu : u ∈ U) : ∃ f : M, Pres f ∧ f ∞ = ∞ ∧ f (1:ℂ) = ↑u := by
  have hn : u ≠ 0 := by intro he; subst u; simp [U, I_ne_zero.symm] at hu
  obtain ⟨f,hf,hi,h⟩ := mkAffine u 0 hn
  exact ⟨f, (rot hf hi).mpr ⟨u,hu, fun z => by simpa using h z⟩, hi, by simpa using h 1⟩
lemma turn : ∃ f : M, Pres f ∧ f ∞ = ↑(1:ℂ) ∧ f (-1:ℂ) = ↑(0:ℂ) ∧ f (1:ℂ) = ∞ ∧
    ∀ z : ℂ, f z = if z-1 = 0 then (∞:P) else ↑((z+1)/(z-1)) := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(1:ℂ),1;1,-1]
    (by norm_num [Matrix.det_fin_two])
  let f : M := MulAction.toPerm g
  have hi : f ∞ = ↑(1:ℂ) := by
    change g • (∞ : P) = _
    rw [OnePoint.smul_infty_eq_ite]
    change (if (1:ℂ) = 0 then (∞:P) else ↑((1:ℂ)/1)) = _
    simp
  have he (z : ℂ) : f z = if z-1 = 0 then (∞:P) else ↑((z+1)/(z-1)) := by
    change g • (z : P) = _
    rw [OnePoint.smul_some_eq_ite]
    change (if 1*z + -1 = 0 then (∞:P) else ↑((1*z+1)/(1*z + -1))) = _
    simp [sub_eq_add_neg]
  have h1 : f (1:ℂ) = ∞ := by simp [he]
  have hn : f (-1:ℂ) = ↑(0:ℂ) := by rw [he]; norm_num
  have h2 : f (0:ℂ) = ↑(-1:ℂ) := by rw [he]; norm_num
  have h3 : f I = ↑(-I) := by
    rw [he, if_neg (sub_ne_zero.mpr im1.symm), OnePoint.coe_eq_coe,
      div_eq_iff (sub_ne_zero.mpr im1.symm)]
    linear_combination I_mul_I
  have h4 : f (-I:ℂ) = ↑I := by
    rw [he, if_neg (sub_ne_zero.mpr im3.symm), OnePoint.coe_eq_coe,
      div_eq_iff (sub_ne_zero.mpr im3.symm)]
    linear_combination I_mul_I
  refine ⟨f, keep ⟨g, fun _ => rfl⟩ ?_, hi, hn, h1, he⟩
  intro x hx
  cases x using OnePoint.rec with
  | infty => rw [hi, finmem]; simp [pts,U]
  | coe z =>
    rw [finmem] at hx
    simp only [pts,U,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;>
      simp [h1,hn,h2,h3,h4,finmem,infmem,pts,U]

lemma reachU {u : ℂ} (hu : u ∈ U) : ∃ f : M, Pres f ∧ f ∞ = ↑u := by
  obtain ⟨f,hf,hi,_⟩ := turn
  obtain ⟨g,hg,_,h⟩ := rotation hu
  exact ⟨f.trans g, preserves hf hg, by rw [Equiv.trans_apply, hi, h]⟩

lemma reach (y : P) (hy : y ∈ base) : ∃ f : M, Pres f ∧ f ∞ = y := by
  cases y using OnePoint.rec with
  | infty => exact ⟨Equiv.refl P, ⟨ident,fun _ => Iff.rfl⟩,rfl⟩
  | coe u =>
    rw [finmem, pts, Finset.mem_insert] at hy
    rcases hy with rfl | hu
    · obtain ⟨f,hf,hi⟩ := reachU (u := -1) (by simp [U])
      obtain ⟨g,hg,_,hh,_⟩ := turn
      exact ⟨f.trans g, preserves hf hg, by rw [Equiv.trans_apply, hi, hh]⟩
    · exact reachU hu
abbrev H := {f : M // Pres f}
abbrev H0 := {f : M // Pres f ∧ f ∞ = ∞}

lemma fixedSize : Nat.card H0 = 4 := by
  choose r hr hi he using (fun u : ↥U => rotation u.property)
  let m : ↥U → H0 := fun u => ⟨r u, hr u, hi u⟩
  have hbij : Function.Bijective m := by
    constructor
    · intro u v h
      have hh := congrArg (fun f : H0 => f.val (1:ℂ)) h
      change r u (1:ℂ) = r v (1:ℂ) at hh
      rw [he, he, OnePoint.coe_eq_coe] at hh
      exact Subtype.ext hh
    · rintro ⟨f,hf,hfi⟩
      obtain ⟨u,hu,hh⟩ := (rot hf.1 hfi).mp hf
      let v : ↥U := ⟨u,hu⟩
      refine ⟨v, Subtype.ext (Equiv.ext fun z => ?_)⟩
      change r v z = f z
      obtain ⟨w,_,hw⟩ := (rot (hr v).1 (hi v)).mp (hr v)
      have hw' : w = u := by
        have h := he v
        rw [hw, mul_one, OnePoint.coe_eq_coe] at h
        exact h
      cases z using OnePoint.rec with
      | infty => rw [hi, hfi]
      | coe z => rw [hw, hh, hw']
  rw [← Nat.card_congr (Equiv.ofBijective m hbij), Nat.card_eq_fintype_card,
    Fintype.card_coe, u4]

lemma stabSize : Nat.card H = 24 := by
  choose r hr he using (fun x : ↥base => reach x.val x.property)
  let m : ↥base × H0 → H := fun a => ⟨a.2.val.trans (r a.1), preserves a.2.property.1 (hr a.1)⟩
  have hbij : Function.Bijective m := by
    constructor
    · rintro ⟨x,f⟩ ⟨y,g⟩ h
      have hh (z : P) : r x (f.val z) = r y (g.val z) := congrArg (fun a : H => a.val z) h
      have h0 := hh ∞
      rw [f.property.2, g.property.2, he, he] at h0
      have : x = y := Subtype.ext h0
      subst y
      exact Prod.ext rfl (Subtype.ext (Equiv.ext fun z => (r x).injective (hh z)))
    · rintro ⟨f,hf⟩
      let x : ↥base := ⟨f ∞, (hf.2 ∞).mpr infmem⟩
      have hx : (r x).symm (f ∞) = ∞ := (r x).symm_apply_eq.mpr (he x).symm
      refine ⟨(x, ⟨f.trans (r x).symm, preserves hf (revPres (hr x)), hx⟩), ?_⟩
      exact Subtype.ext (Equiv.ext fun z => (r x).apply_symm_apply (f z))
  rw [← Nat.card_congr (Equiv.ofBijective m hbij), Nat.card_prod, fixedSize,
    Nat.card_eq_fintype_card, Fintype.card_coe, b6]
lemma toInf (z : P) : ∃ f : M, Mob f ∧ f z = ∞ := by
  cases z using OnePoint.rec with
  | infty => exact ⟨Equiv.refl P,ident,rfl⟩
  | coe z =>
    obtain ⟨g,hg,_,_,hg1,_⟩ := turn
    obtain ⟨f,hf,_,he⟩ := mkAffine 1 (1-z) one_ne_zero
    exact ⟨f.trans g,compose hf hg.1,by rw [Equiv.trans_apply, he, one_mul, add_sub_cancel, hg1]⟩

lemma asCoord {z : P} (h : z ≠ ∞) : ∃ a : ℂ, z = ↑a := by
  cases z using OnePoint.rec with
  | infty => exact (h rfl).elim
  | coe x => exact ⟨x,rfl⟩

def standard : Fin 3 → P := ![∞, ↑(0:ℂ), ↑(1:ℂ)]

lemma normalize (t : Frame) : ∃ f : M, Mob f ∧ ∀ i, f (t i) = standard i := by
  obtain ⟨g,hg,hi⟩ := toInf (t 0)
  have hd {i j : Fin 3} (h : i ≠ j) : g (t i) ≠ g (t j) :=
    fun e => h (t.injective (g.injective e))
  obtain ⟨a,ha⟩ := asCoord (z := g (t 1)) (by rw [← hi]; exact hd (by decide))
  obtain ⟨b,hb⟩ := asCoord (z := g (t 2)) (by rw [← hi]; exact hd (by decide))
  have hba : b - a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact hd (i := 2) (j := 1) (by decide) (by rw [ha,hb,h])
  obtain ⟨f,hf,hfi,he⟩ := mkAffine (b-a)⁻¹ (-((b-a)⁻¹*a)) (inv_ne_zero hba)
  refine ⟨g.trans f, compose hg hf, ?_⟩
  intro i
  rw [Equiv.trans_apply]
  fin_cases i
  · change f (g (t 0)) = ∞
    rw [hi,hfi]
  · change f (g (t 1)) = ↑(0 : ℂ)
    rw [ha, he, add_neg_cancel]
  · change f (g (t 2)) = ↑(1 : ℂ)
    rw [hb, he, ← sub_eq_add_neg, ← mul_sub, inv_mul_cancel₀ hba]

lemma standardFix (hf : Mob f) (h : ∀ i, f (standard i) = standard i) (z : P) :
    f z = z := by
  have h0 : f ∞ = ∞ := h 0
  have h1 : f (0:ℂ) = ↑(0:ℂ) := h 1
  have h2 : f (1:ℂ) = ↑(1:ℂ) := h 2
  obtain ⟨a,b,he⟩ := affine hf h0
  rw [he, OnePoint.coe_eq_coe, mul_zero, zero_add] at h1
  rw [he, OnePoint.coe_eq_coe, h1, mul_one, add_zero] at h2
  cases z using OnePoint.rec with
  | infty => exact h0
  | coe z => rw [he,h1,h2,one_mul,add_zero]

lemma exactFrame (t u : Frame) : ∃! f : M, Mob f ∧ transport f t = u := by
  obtain ⟨r,hr,he⟩ := normalize t
  obtain ⟨s,hs,hd⟩ := normalize u
  refine ⟨r.trans s.symm, ⟨compose hr (reverse hs), ?_⟩, ?_⟩
  · apply Function.Embedding.ext
    intro i
    change s.symm (r (t i)) = u i
    rw [he, ←hd, Equiv.symm_apply_apply]
  · rintro f ⟨hf,hmap⟩
    have hh (i : Fin 3) : f (t i) = u i := congrArg (fun a : Frame => a i) hmap
    have hx : ∀ i, (r.symm.trans (f.trans s)) (standard i) = standard i := by
      intro i
      rw [← he, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply, hh, hd, he]
    apply Equiv.ext
    intro z
    have h := standardFix (compose (reverse hr) (compose hf hs)) hx (r z)
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply] at h
    exact s.eq_symm_apply.mpr h
abbrev Align (t : Frame) := {f : M // Mob f ∧ ∀ i, f (t i) ∈ base}

def intoBase (t : Frame) (f : Align t) : Fin 3 ↪ ↥base :=
  ⟨fun i => ⟨f.val (t i), f.property.2 i⟩,
    fun _ _ he => t.injective (f.val.injective (congrArg Subtype.val he))⟩

lemma alignSize (t : Frame) : Nat.card (Align t) = 120 := by
  have h : Function.Bijective (intoBase t) := by
    constructor
    · intro f g h
      apply Subtype.ext
      apply (exactFrame t (transport f.val t)).unique
      · exact ⟨f.property.1, rfl⟩
      · refine ⟨g.property.1, Function.Embedding.ext fun i => ?_⟩
        exact congrArg (fun e : Fin 3 ↪ ↥base => (e i).val) h.symm
    · intro v
      let u : Frame := ⟨fun i => (v i).val, fun _ _ e => v.injective (Subtype.ext e)⟩
      obtain ⟨f,⟨hf,he⟩,_⟩ := exactFrame t u
      have hh (i : Fin 3) : f (t i) = (v i).val := congrArg (fun a : Frame => a i) he
      have hmem (i : Fin 3) : f (t i) ∈ base := (hh i).symm ▸ (v i).property
      exact ⟨⟨f,hf,hmem⟩, Function.Embedding.ext fun i => Subtype.ext (hh i)⟩
  rw [Nat.card_congr (Equiv.ofBijective (intoBase t) h), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_coe, b6, Fintype.card_fin]
  decide

lemma five (t : Frame) : Nat.card (Contains t) = 5 := by
  choose r hr he using (fun Y : Contains t => Y.property.1)
  let m : Contains t × H → Align t := fun a =>
    ⟨(r a.1).trans a.2.val, compose (hr a.1) a.2.property.1,
      fun i => (a.2.property.2 _).mpr ((he a.1 _).mp (a.1.property.2 i))⟩
  have h : Function.Bijective m := by
    constructor
    · rintro ⟨Y,f⟩ ⟨Z,g⟩ h
      have hh (x : P) : f.val (r Y x) = g.val (r Z x) :=
        congrArg (fun e : Align t => e.val x) h
      have hz : Y = Z := by
        apply Subtype.ext
        ext x
        rw [he Y, he Z, ← f.property.2, hh, g.property.2]
      subst Z
      refine Prod.ext rfl (Subtype.ext (Equiv.ext fun x => ?_))
      simpa using hh ((r Y).symm x)
    · rintro ⟨f,hf,hmem⟩
      let Y : Contains t := ⟨{x | f x ∈ base}, ⟨f,hf,fun _ => Iff.rfl⟩, hmem⟩
      have hh : Pres ((r Y).symm.trans f) := by
        refine ⟨compose (reverse (hr Y)) hf, fun z => ?_⟩
        change (r Y).symm z ∈ Y.val ↔ z ∈ base
        rw [he Y, Equiv.apply_symm_apply]
      refine ⟨(Y, ⟨_,hh⟩), Subtype.ext (Equiv.ext fun z => ?_)⟩
      exact congrArg f ((r Y).symm_apply_apply z)
  have heq := Nat.card_congr (Equiv.ofBijective m h)
  rw [Nat.card_prod, stabSize, alignSize] at heq
  omega

lemma equivariance (t u : Frame) (hf : Mob f) (h : Relates t u) :
    Relates (transport f t) (transport f u) := by
  obtain ⟨⟨g,hg,he⟩,hd⟩ := h
  refine ⟨⟨f.symm.trans g, compose (reverse hf) hg, fun x => ?_⟩, ?_⟩
  · rw [Equiv.trans_apply, ← he]
    change ((∃ i, f (t i) = x) ∨ (∃ i, f (u i) = x)) ↔
      (∃ i, t i = f.symm x) ∨ (∃ i, u i = f.symm x)
    simp only [Equiv.eq_symm_apply]
  · exact fun i j h => hd i j (f.injective h)

lemma cayley (t : Frame) (f g : M) (hf : Mob f) (_hg : Mob g) :
    Relates (transport f t) (transport g t) ↔ Relates t (transport (g.trans f.symm) t) := by
  have h1 : transport f.symm (transport f t) = t :=
    Function.Embedding.ext fun _ => f.symm_apply_apply _
  have h2 : transport f (transport (g.trans f.symm) t) = transport g t :=
    Function.Embedding.ext fun _ => f.apply_symm_apply _
  constructor
  · intro h
    have he := equivariance _ _ (reverse hf) h
    rw [h1] at he
    exact he
  · intro h
    have he := equivariance _ _ hf h
    rw [h2] at he
    exact he

def missing {t : Frame} (Y : Contains t) := Y.val \ Set.range t

lemma three {t : Frame} (Y : Contains t) : (missing Y).ncard = 3 := by
  have h : Y.val.ncard = 6 := by
    obtain ⟨f,_,he⟩ := Y.property.1
    let e : ↥Y.val ≃ ↥base := f.subtypeEquiv he
    change Nat.card ↥Y.val = 6
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, b6]
  have hs : Set.range t ⊆ Y.val := by
    rintro _ ⟨i,rfl⟩
    exact Y.property.2 i
  rw [missing, Set.ncard_sdiff hs, h, Set.ncard_range_of_injective t.injective, Nat.card_fin]

def enumerate {t : Frame} (Y : Contains t) : Fin 3 ≃ ↥(missing Y) := by
  have h := three Y
  letI := (Set.finite_of_ncard_pos (s := missing Y) (h.symm ▸ (by decide : 0 < 3))).fintype
  change Nat.card ↥(missing Y) = 3 at h
  rw [Nat.card_eq_fintype_card] at h
  exact (Fintype.equivFinOfCardEq h).symm

abbrev Order3 := Fin 3 ↪ Fin 3

def partner {t : Frame} (Y : Contains t) (p : Order3) : Frame :=
  ⟨fun i => (enumerate Y (p i)).val,
    fun _ _ h => p.injective ((enumerate Y).injective (Subtype.ext h))⟩

lemma completed {t : Frame} (Y : Contains t) (p : Order3) :
    Set.range t ∪ Set.range (partner Y p) = Y.val := by
  ext x
  constructor
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · exact Y.property.2 i
    · exact (enumerate Y (p i)).property.1
  · intro hx
    by_cases h : x ∈ Set.range t
    · exact Or.inl h
    right
    obtain ⟨j,hj⟩ := (enumerate Y).surjective ⟨x,hx,h⟩
    obtain ⟨i,rfl⟩ := Finite.surjective_of_injective p.injective j
    exact ⟨i,congrArg Subtype.val hj⟩

lemma degree (t : Frame) : Nat.card {u : Frame // Relates t u} = 30 := by
  have hrel (Y : Contains t) (p : Order3) : Relates t (partner Y p) := by
    refine ⟨?_, fun i j h => (enumerate Y (p j)).property.2 ⟨i,h⟩⟩
    rw [completed]
    exact Y.property.1
  let m : Contains t × Order3 → {u : Frame // Relates t u} :=
    fun a => ⟨partner a.1 a.2, hrel _ _⟩
  have hbij : Function.Bijective m := by
    constructor
    · rintro ⟨Y,p⟩ ⟨Z,q⟩ h
      have he : partner Y p = partner Z q := congrArg Subtype.val h
      have hz : Y = Z := Subtype.ext (by rw [← completed Y p, he, completed])
      subst Z
      refine Prod.ext rfl (Function.Embedding.ext fun i => ?_)
      exact (enumerate Y).injective (Subtype.ext (congrArg (fun e : Frame => e i) he))
    · rintro ⟨u,hc,hd⟩
      let Y : Contains t := ⟨Set.range t ∪ Set.range u,hc,fun i => Or.inl ⟨i,rfl⟩⟩
      have hm (j : Fin 3) : u j ∈ missing Y := by
        refine ⟨Or.inr ⟨j,rfl⟩, ?_⟩
        rintro ⟨i,hi⟩
        exact hd i j hi
      let v : Fin 3 ↪ ↥(missing Y) := ⟨fun j => ⟨u j,hm j⟩,
        fun _ _ e => u.injective (congrArg Subtype.val e)⟩
      let p := v.trans (enumerate Y).symm.toEmbedding
      refine ⟨(Y,p), Subtype.ext (Function.Embedding.ext fun i => ?_)⟩
      exact congrArg Subtype.val ((enumerate Y).apply_symm_apply (v i))
  rw [← Nat.card_congr (Equiv.ofBijective m hbij), Nat.card_prod, five,
    Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin]
  decide

def group : Subgroup M where
  carrier := {f | Pres f}
  one_mem' := ⟨ident,fun _ => Iff.rfl⟩
  mul_mem' hf hg := preserves hg hf
  inv_mem' hf := revPres hf

lemma generators :
    ∃ r t : M, r ∞ = ∞ ∧ (∀ z : ℂ, r z = ↑(I*z)) ∧
      t ∞ = ↑(1:ℂ) ∧ (∀ z : ℂ, t z =
        if z - 1 = 0 then (∞ : P) else ↑((z+1)/(z-1))) ∧
      ∀ f : M, Pres f ↔ f ∈ Subgroup.closure ({r,t} : Set M) := by
  obtain ⟨t,ht,htinf,htn,_,hte⟩ := turn
  obtain ⟨r,hr,hri,hr1⟩ := rotation (u := I) (by simp [U])
  obtain ⟨u,_,hu⟩ := (rot hr.1 hri).mp hr
  have hui : u = I := by rw [hu, mul_one, OnePoint.coe_eq_coe] at hr1; exact hr1
  subst u
  let G := Subgroup.closure ({r,t} : Set M)
  have hrG : r ∈ G := Subgroup.subset_closure (by simp)
  have htG : t ∈ G := Subgroup.subset_closure (by simp)
  have hG : G ≤ group := by
    apply (Subgroup.closure_le group).mpr
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact hr
    · exact ht
  have hrot (a : ℂ) (ha : a ∈ U) : ∃ g : M, g ∈ G ∧ g ∞ = ∞ ∧ g (1:ℂ) = ↑a := by
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact ⟨1, G.one_mem, rfl, rfl⟩
    · refine ⟨r*r, G.mul_mem hrG hrG, ?_, ?_⟩
      · change r (r ∞) = ∞
        rw [hri,hri]
      · change r (r (1:ℂ)) = _
        rw [hr1,hu,I_mul_I]
    · exact ⟨r,hrG,hri,hr1⟩
    · refine ⟨r*(r*r),G.mul_mem hrG (G.mul_mem hrG hrG), ?_, ?_⟩
      · change r (r (r ∞)) = ∞
        rw [hri,hri,hri]
      · change r (r (r (1:ℂ))) = _
        rw [hr1,hu,I_mul_I,hu,mul_neg_one]
  have hall (x : P) (hx : x ∈ base) : ∃ g : M, g ∈ G ∧ g ∞ = x := by
    cases x using OnePoint.rec with
    | infty => exact ⟨1,G.one_mem,rfl⟩
    | coe z =>
      rw [finmem,pts,Finset.mem_insert] at hx
      rcases hx with rfl|hz
      · obtain ⟨g,hg,_,he⟩ := hrot (-1) (by simp [U])
        refine ⟨t*(g*t),G.mul_mem htG (G.mul_mem hg htG), ?_⟩
        change t (g (t ∞)) = _
        rw [htinf,he,htn]
      · obtain ⟨g,hg,_,he⟩ := hrot z hz
        refine ⟨g*t,G.mul_mem hg htG, ?_⟩
        change g (t ∞) = _
        rw [htinf,he]
  have fixed (g : M) (hg : Pres g) (hgi : g ∞ = ∞) : g ∈ G := by
    obtain ⟨a,ha,he⟩ := (rot hg.1 hgi).mp hg
    obtain ⟨f,hf,hfi,hf1⟩ := hrot a ha
    have hf' : Pres f := hG hf
    obtain ⟨b,_,heb⟩ := (rot hf'.1 hfi).mp hf'
    rw [heb,mul_one,OnePoint.coe_eq_coe] at hf1
    subst b
    have hfg : f = g := by
      apply Equiv.ext
      intro z
      cases z using OnePoint.rec with
      | infty => rw [hfi,hgi]
      | coe z => rw [he,heb]
    exact hfg ▸ hf
  refine ⟨r,t,hri,hu,htinf,hte,fun f => ⟨?_,fun h => hG h⟩⟩
  intro hf
  obtain ⟨g,hg,he⟩ := hall (f ∞) ((hf.2 _).mpr infmem)
  have hh : g⁻¹ * f ∈ G := by
    apply fixed _ (preserves hf (revPres (hG hg)))
    change g.symm (f ∞) = ∞
    rw [← he,Equiv.symm_apply_apply]
  simpa only [mul_inv_cancel_left] using G.mul_mem hg hh

end
end Octa

theorem OMA.solution : type_of% @OMA.S_mo_97284.main := by
  exact ⟨Octa.reach, fun _ => Octa.rot, Octa.generators, Octa.stabSize, Octa.five, Octa.degree,
    Octa.exactFrame, Octa.cayley⟩
