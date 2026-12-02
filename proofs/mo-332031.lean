import OMAStatements.S_mo_332031
import Mathlib

-- A contractible ideal I has a unit e (apply contractibility to I with one action zero and the
-- identity derivation); e is central in A. Subtract the inner derivation that agrees with D on I;
-- the rest takes values in Y = {x | e x = 0 = x e}, which is an A/I-bimodule, so it is inner too.

open OMA.S_mo_332031

namespace PF46_332031

universe u

variable {𝕜 : Type} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]

/-- Left multiplication on the ideal as a bounded bilinear map. -/
noncomputable def lmulI [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (I : Submodule 𝕜 A) (hI : IsTwoSidedIdeal I) : I →L[𝕜] I →L[𝕜] I :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (idealMul I hI)
      (fun a b c => Subtype.ext (by simp [idealMul, add_mul]))
      (fun c a b => Subtype.ext (by simp [idealMul, smul_mul_assoc]))
      (fun a b c => Subtype.ext (by simp [idealMul, mul_add]))
      (fun c a b => Subtype.ext (by simp [idealMul, mul_smul_comm]))) 1
    (fun a b => by
      simp only [LinearMap.mk₂_apply, one_mul]
      show ‖(a : A) * b‖ ≤ ‖(a : A)‖ * ‖(b : A)‖
      exact norm_mul_le _ _)

lemma lmulI_apply [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (I : Submodule 𝕜 A) (hI : IsTwoSidedIdeal I) (a b : I) :
    ((lmulI I hI a b : I) : A) = a * b := rfl

/-- A contractible ideal has a two-sided unit. -/
lemma unit_of [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] (I : Submodule 𝕜 A) (hI : IsTwoSidedIdeal I) [CompleteSpace I]
    (h : Contractible 𝕜 I (idealMul I hI)) :
    ∃ e : I, ∀ i : I, (i : A) * e = i ∧ (e : A) * i = i := by
  obtain ⟨x, hx⟩ := h I (lmulI I hI) 0
    ⟨fun a b c => Subtype.ext (by simp [lmulI_apply, idealMul, mul_assoc]),
     fun a b c => by simp, fun a b c => by simp⟩
    (ContinuousLinearMap.id 𝕜 I)
    (fun a b => Subtype.ext (by simp [lmulI_apply, idealMul]))
  obtain ⟨y, hy⟩ := h I 0 (lmulI I hI).flip
    ⟨fun a b c => by simp,
     fun a b c => Subtype.ext (by simp [lmulI_apply, idealMul, mul_assoc]),
     fun a b c => by simp⟩
    (ContinuousLinearMap.id 𝕜 I)
    (fun a b => Subtype.ext (by simp [lmulI_apply, idealMul]))
  have hR : ∀ i : I, (i : A) * x = i := fun i => by
    have := congrArg Subtype.val (hx i); simp [lmulI_apply] at this; exact this.symm
  have hL : ∀ i : I, -((y : A) * i) = i := fun i => by
    have := congrArg Subtype.val (hy i); simp [lmulI_apply] at this; exact this.symm
  have hxy : (x : A) = -((y : A)) := by
    rw [← hL x, hR y]
  refine ⟨x, fun i => ⟨hR i, ?_⟩⟩
  rw [hxy, neg_mul]; exact hL i


/-- Restrict a bounded bilinear action to an invariant closed subspace. -/
noncomputable def restr {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Y : Submodule 𝕜 X)
    (L : A →L[𝕜] X →L[𝕜] X) (h : ∀ a y, y ∈ Y → L a y ∈ Y) : A →L[𝕜] Y →L[𝕜] Y :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun a (y : Y) => (⟨L a y, h a y y.2⟩ : Y))
      (fun a b y => Subtype.ext (by simp))
      (fun c a y => Subtype.ext (by simp))
      (fun a y z => Subtype.ext (by simp))
      (fun c a y => Subtype.ext (by simp))) ‖L‖
    (fun a y => by
      simp only [LinearMap.mk₂_apply]
      show ‖L a y‖ ≤ ‖L‖ * ‖a‖ * ‖(y : X)‖
      exact L.le_opNorm₂ a y)

lemma restr_apply {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (Y : Submodule 𝕜 X)
    (L : A →L[𝕜] X →L[𝕜] X) (h : ∀ a y, y ∈ Y → L a y ∈ Y) (a : A) (y : Y) :
    ((restr Y L h a y : Y) : X) = L a y := rfl

/-- Descend a bounded linear map vanishing on `I` to the quotient. -/
noncomputable def desc (I : Submodule 𝕜 A) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (f : A →L[𝕜] Z) (h : ∀ i ∈ I, f i = 0) : (A ⧸ I) →L[𝕜] Z :=
  ⟨I.liftQ f.toLinearMap (fun i hi => by simpa using h i hi),
    (Submodule.isQuotientMap_mkQ I).continuous_iff.mpr f.continuous⟩

lemma desc_mk (I : Submodule 𝕜 A) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (f : A →L[𝕜] Z) (h : ∀ i ∈ I, f i = 0) (a : A) :
    desc I f h (Submodule.Quotient.mk a) = f a := rfl

theorem key [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A] (I : Submodule 𝕜 A) (hI : IsTwoSidedIdeal I)
    (hcl : IsClosed (I : Set A)) (hIc : Contractible 𝕜 I (idealMul I hI))
    (hQ : Contractible 𝕜 (A ⧸ I) (quotMul I hI)) : Contractible 𝕜 A (fun a b => a * b) := by
  have : CompleteSpace I := hcl.completeSpace_coe
  obtain ⟨e, he⟩ := unit_of I hI hIc
  have hcomm : ∀ a : A, (e : A) * a = a * e := fun a => by
    have h1 := (he ⟨e * a, (hI a e e.2).2⟩).1
    have h2 := (he ⟨a * e, (hI a e e.2).1⟩).2
    simp only at h1 h2
    rw [← h1, mul_assoc, h2]
  intro X _ _ _ l r hb D hD
  obtain ⟨hb1, hb2, hb3⟩ := hb
  replace hb1 : ∀ a b x, l (a * b) x = l a (l b x) := hb1
  replace hb2 : ∀ a b x, r (a * b) x = r b (r a x) := hb2
  have hD2 : ∀ a b, D (a * b) = l a (D b) + r b (D a) := hD
  obtain ⟨x1, hx1⟩ := hIc X (l.comp I.subtypeL) (r.comp I.subtypeL)
    ⟨fun a b x => hb1 a b x, fun a b x => hb2 a b x, fun a b x => hb3 a b x⟩
    (D.comp I.subtypeL) (fun a b => hD2 a b)
  set D' : A →L[𝕜] X := D - (l.flip x1 - r.flip x1) with hD'def
  have hD'a : ∀ a, D' a = D a - (l a x1 - r a x1) := fun a => rfl
  have hD'0 : ∀ i ∈ I, D' i = 0 := fun i hi => by
    rw [hD'a]; have := hx1 ⟨i, hi⟩; simp only [ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] at this; rw [this]; simp
  have hD'd : ∀ a b, D' (a * b) = l a (D' b) + r b (D' a) := fun a b => by
    simp only [hD'a, map_sub, hD2, hb1, hb2, hb3]; abel
  have he'1 : ∀ a, l e (D' a) = 0 := fun a => by
    have := hD'd e a
    rw [hD'0 _ (hI a e e.2).2, hD'0 _ e.2] at this; simpa using this.symm
  have he'2 : ∀ a, r e (D' a) = 0 := fun a => by
    have := hD'd a e
    rw [hD'0 _ (hI a e e.2).1, hD'0 _ e.2] at this; simpa using this.symm
  set Y : Submodule 𝕜 X := LinearMap.ker (l e : X →ₗ[𝕜] X) ⊓ LinearMap.ker (r e : X →ₗ[𝕜] X) with hYdef
  have hY : ∀ y, y ∈ Y ↔ l e y = 0 ∧ r e y = 0 := fun y => by simp [hYdef]
  have hYc : IsClosed (Y : Set X) := by
    rw [hYdef, Submodule.coe_inf]
    exact (ContinuousLinearMap.isClosed_ker (l e)).inter (ContinuousLinearMap.isClosed_ker (r e))
  have : CompleteSpace Y := hYc.completeSpace_coe
  have hl : ∀ a y, y ∈ Y → l a y ∈ Y := fun a y hy => by
    rw [hY] at hy ⊢
    constructor
    · rw [← hb1, hcomm, hb1, hy.1, map_zero]
    · rw [hb3, hy.2, map_zero]
  have hr : ∀ a y, y ∈ Y → r a y ∈ Y := fun a y hy => by
    rw [hY] at hy ⊢
    constructor
    · rw [← hb3, hy.1, map_zero]
    · rw [← hb2, ← hcomm, hb2, hy.2, map_zero]
  have hl0 : ∀ i ∈ I, restr Y l hl i = 0 := fun i hi => by
    ext y
    rw [restr_apply]
    have h1 := (he ⟨i, hi⟩).1
    simp only at h1
    rw [← h1, hb1, ((hY y).1 y.2).1, map_zero]; rfl
  have hr0 : ∀ i ∈ I, restr Y r hr i = 0 := fun i hi => by
    ext y
    rw [restr_apply]
    have h1 := (he ⟨i, hi⟩).2
    simp only at h1
    rw [← h1, hb2, ((hY y).1 y.2).2, map_zero]; rfl
  let DY : A →L[𝕜] Y := D'.codRestrict Y (fun a => (hY _).2 ⟨he'1 a, he'2 a⟩)
  have hDY0 : ∀ i ∈ I, DY i = 0 := fun i hi => Subtype.ext (hD'0 i hi)
  obtain ⟨y0, hy0⟩ := hQ Y (desc I (restr Y l hl) hl0) (desc I (restr Y r hr) hr0)
    ⟨fun p q y => by
      induction p using Submodule.Quotient.induction_on
      induction q using Submodule.Quotient.induction_on
      exact Subtype.ext (hb1 _ _ _),
     fun p q y => by
      induction p using Submodule.Quotient.induction_on
      induction q using Submodule.Quotient.induction_on
      exact Subtype.ext (hb2 _ _ _),
     fun p q y => by
      induction p using Submodule.Quotient.induction_on
      induction q using Submodule.Quotient.induction_on
      exact Subtype.ext (hb3 _ _ _)⟩
    (desc I DY hDY0)
    (fun p q => by
      induction p using Submodule.Quotient.induction_on
      induction q using Submodule.Quotient.induction_on
      exact Subtype.ext (hD'd _ _))
  refine ⟨x1 + (y0 : X), fun a => ?_⟩
  have h := congrArg Subtype.val (hy0 (Submodule.Quotient.mk a))
  change D' a = l a y0 - r a y0 at h
  rw [hD'a] at h
  rw [map_add, map_add]
  rw [sub_eq_iff_eq_add] at h
  rw [h]; abel

end PF46_332031

theorem OMA.solution : type_of% @OMA.S_mo_332031.main := by
  intro 𝕜 _ A _ _ _ _ _ I hI hcl hIc hQ
  exact PF46_332031.key I hI hcl hIc hQ
