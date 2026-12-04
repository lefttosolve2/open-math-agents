import OMAStatements.S_mo_253581
import Mathlib

namespace Mo253581

abbrev F2 := FreeGroup (Fin 2)
abbrev GG := Multiplicative (ZMod 5 × ZMod 5)

def ab : F2 →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) else Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))

def expHom {H : Type*} [CommGroup H] (u v : H) : Multiplicative (ℤ × ℤ) →* H where
  toFun m := u ^ (Multiplicative.toAdd m).1 * v ^ (Multiplicative.toAdd m).2
  map_one' := by simp
  map_mul' m n := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

theorem factor {H : Type*} [CommGroup H] (f : F2 →* H) :
    f = (expHom (f (FreeGroup.of 0)) (f (FreeGroup.of 1))).comp ab := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · show f (FreeGroup.of 0) = expHom _ _ (ab (FreeGroup.of 0))
    simp [ab, expHom]
  · show f (FreeGroup.of 1) = expHom _ _ (ab (FreeGroup.of 1))
    simp [ab, expHom]

def detf (f : F2 →* GG) : ZMod 5 :=
  (Multiplicative.toAdd (f (FreeGroup.of 0))).1 * (Multiplicative.toAdd (f (FreeGroup.of 1))).2
    - (Multiplicative.toAdd (f (FreeGroup.of 0))).2 * (Multiplicative.toAdd (f (FreeGroup.of 1))).1

def mdet (σ : MulAut F2) : ℤ :=
  (Multiplicative.toAdd (ab (σ (FreeGroup.of 0)))).1
      * (Multiplicative.toAdd (ab (σ (FreeGroup.of 1)))).2
    - (Multiplicative.toAdd (ab (σ (FreeGroup.of 0)))).2
      * (Multiplicative.toAdd (ab (σ (FreeGroup.of 1)))).1

theorem toAdd_exp (u v : GG) (m : Multiplicative (ℤ × ℤ)) :
    Multiplicative.toAdd (expHom u v m)
      = (((Multiplicative.toAdd m).1 : ZMod 5) * (Multiplicative.toAdd u).1
          + ((Multiplicative.toAdd m).2 : ZMod 5) * (Multiplicative.toAdd v).1,
        ((Multiplicative.toAdd m).1 : ZMod 5) * (Multiplicative.toAdd u).2
          + ((Multiplicative.toAdd m).2 : ZMod 5) * (Multiplicative.toAdd v).2) := by
  show Multiplicative.toAdd (u ^ (Multiplicative.toAdd m).1 * v ^ (Multiplicative.toAdd m).2) = _
  rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
  ext <;> simp

theorem detf_comp (f : F2 →* GG) (σ : MulAut F2) :
    detf (f.comp σ.toMonoidHom) = (mdet σ : ZMod 5) * detf f := by
  have h0 : f (σ (FreeGroup.of 0)) = expHom (f (FreeGroup.of 0)) (f (FreeGroup.of 1))
      (ab (σ (FreeGroup.of 0))) := DFunLike.congr_fun (factor f) (σ (FreeGroup.of 0))
  have h1 : f (σ (FreeGroup.of 1)) = expHom (f (FreeGroup.of 0)) (f (FreeGroup.of 1))
      (ab (σ (FreeGroup.of 1))) := DFunLike.congr_fun (factor f) (σ (FreeGroup.of 1))
  show (Multiplicative.toAdd (f (σ (FreeGroup.of 0)))).1
        * (Multiplicative.toAdd (f (σ (FreeGroup.of 1)))).2
      - (Multiplicative.toAdd (f (σ (FreeGroup.of 0)))).2
        * (Multiplicative.toAdd (f (σ (FreeGroup.of 1)))).1 = (mdet σ : ZMod 5) * detf f
  rw [h0, h1, toAdd_exp, toAdd_exp]
  unfold mdet detf
  push_cast
  ring

theorem toAdd_expZ (u v m : Multiplicative (ℤ × ℤ)) :
    Multiplicative.toAdd (expHom u v m)
      = ((Multiplicative.toAdd m).1 * (Multiplicative.toAdd u).1
          + (Multiplicative.toAdd m).2 * (Multiplicative.toAdd v).1,
        (Multiplicative.toAdd m).1 * (Multiplicative.toAdd u).2
          + (Multiplicative.toAdd m).2 * (Multiplicative.toAdd v).2) := by
  show Multiplicative.toAdd (u ^ (Multiplicative.toAdd m).1 * v ^ (Multiplicative.toAdd m).2) = _
  rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
  ext <;> simp

theorem ab_of0 : Multiplicative.toAdd (ab (FreeGroup.of 0)) = ((1, 0) : ℤ × ℤ) := by
  simp [ab]

theorem ab_of1 : Multiplicative.toAdd (ab (FreeGroup.of 1)) = ((0, 1) : ℤ × ℤ) := by
  simp [ab]

theorem mdet_unit (σ : MulAut F2) : mdet σ = 1 ∨ mdet σ = -1 := by
  have key : ∀ w : F2, ab (σ w) = expHom (ab (σ (FreeGroup.of 0))) (ab (σ (FreeGroup.of 1)))
      (ab w) := fun w => DFunLike.congr_fun (factor (ab.comp σ.toMonoidHom)) w
  have k0 := congrArg Multiplicative.toAdd (key (σ⁻¹ (FreeGroup.of 0)))
  have k1 := congrArg Multiplicative.toAdd (key (σ⁻¹ (FreeGroup.of 1)))
  rw [MulAut.apply_inv_self, toAdd_expZ] at k0 k1
  rw [ab_of0] at k0
  rw [ab_of1] at k1
  have k0a := congrArg Prod.fst k0
  have k0b := congrArg Prod.snd k0
  have k1a := congrArg Prod.fst k1
  have k1b := congrArg Prod.snd k1
  simp only at k0a k0b k1a k1b
  apply Int.eq_one_or_neg_one_of_mul_eq_one
    (v := (Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 0)))).1
        * (Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 1)))).2
      - (Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 0)))).2
        * (Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 1)))).1)
  unfold mdet
  linear_combination
    (-((Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 1)))).1
        * (Multiplicative.toAdd (ab (σ (FreeGroup.of 0)))).2
      + (Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 1)))).2
        * (Multiplicative.toAdd (ab (σ (FreeGroup.of 1)))).2)) * k0a - k1b
    + ((Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 1)))).1
        * (Multiplicative.toAdd (ab (σ (FreeGroup.of 0)))).1
      + (Multiplicative.toAdd (ab (σ⁻¹ (FreeGroup.of 1)))).2
        * (Multiplicative.toAdd (ab (σ (FreeGroup.of 1)))).1) * k0b

def Good (f : F2 →* GG) : Prop := detf f = 1 ∨ detf f = -1

theorem good_comp (f : F2 →* GG) (σ : MulAut F2) : Good (f.comp σ.toMonoidHom) ↔ Good f := by
  unfold Good
  rw [detf_comp]
  rcases mdet_unit σ with h | h
  · rw [h]
    simp
  · rw [h]
    push_cast
    constructor
    · rintro (h1 | h1)
      · right
        linear_combination -h1
      · left
        linear_combination -h1
    · rintro (h1 | h1)
      · right
        rw [h1]
        ring
      · left
        rw [h1]
        ring

theorem inv_surj (f : F2 →* GG) (hf : Function.Surjective f) :
    Function.Surjective (f⁻¹ : F2 →* GG) := by
  intro y
  obtain ⟨w, hw⟩ := hf y⁻¹
  exact ⟨w, by rw [MonoidHom.inv_apply, hw, inv_inv]⟩

theorem detf_inv (f : F2 →* GG) : detf f⁻¹ = detf f := by
  unfold detf
  simp only [MonoidHom.inv_apply, toAdd_inv, Prod.fst_neg, Prod.snd_neg]
  ring

open Classical in
noncomputable def phiFun (f : {f : F2 →* GG // Function.Surjective f}) :
    {f : F2 →* GG // Function.Surjective f} :=
  if Good f.1 then f else ⟨f.1⁻¹, inv_surj f.1 f.2⟩

theorem phi_pos (f : {f : F2 →* GG // Function.Surjective f}) (h : Good f.1) :
    phiFun f = f := if_pos h

theorem phi_neg (f : {f : F2 →* GG // Function.Surjective f}) (h : ¬ Good f.1) :
    phiFun f = ⟨f.1⁻¹, inv_surj f.1 f.2⟩ := if_neg h

theorem phi_invol : Function.Involutive phiFun := by
  intro f
  by_cases h : Good f.1
  · show phiFun (phiFun f) = f
    rw [phi_pos f h, phi_pos f h]
  · have h2 : ¬ Good (f.1⁻¹ : F2 →* GG) := by
      unfold Good
      rw [detf_inv]
      exact h
    show phiFun (phiFun f) = f
    rw [phi_neg f h, phi_neg ⟨f.1⁻¹, inv_surj f.1 f.2⟩ h2]
    apply Subtype.ext
    exact inv_inv f.1

def f1 : F2 →* GG :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5)
    else Multiplicative.ofAdd ((0, 1) : ZMod 5 × ZMod 5))

def f2 : F2 →* GG :=
  FreeGroup.lift (fun i : Fin 2 =>
    if i = 0 then Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5)
    else Multiplicative.ofAdd ((0, 2) : ZMod 5 × ZMod 5))

theorem f1_surj : Function.Surjective f1 := by
  intro y
  refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd y).1.val
    * FreeGroup.of 1 ^ (Multiplicative.toAdd y).2.val, ?_⟩
  apply Multiplicative.toAdd.injective
  ext <;> simp [f1]

theorem f2_surj : Function.Surjective f2 := by
  intro y
  refine ⟨FreeGroup.of 0 ^ (Multiplicative.toAdd y).1.val
    * FreeGroup.of 1 ^ (3 * (Multiplicative.toAdd y).2).val, ?_⟩
  apply Multiplicative.toAdd.injective
  have h6 : ∀ b : ZMod 5, 3 * b * 2 = b := by decide
  ext <;> simp [f2, h6]

theorem main' : ∃ (G : Type) (_ : Group G) (_ : Finite G)
    (φ : Equiv.Perm {f : FreeGroup (Fin 2) →* G // Function.Surjective f}),
    (∀ (σ : MulAut (FreeGroup (Fin 2)))
        (f g : {f : FreeGroup (Fin 2) →* G // Function.Surjective f}),
        g.1 = f.1.comp σ.toMonoidHom → (φ g).1 = (φ f).1.comp σ.toMonoidHom) ∧
    ¬ ∃ α : MulAut G, ∀ f, (φ f).1 = α.toMonoidHom.comp f.1 := by
  refine ⟨GG, inferInstance, inferInstance, Function.Involutive.toPerm phiFun phi_invol, ?_, ?_⟩
  · intro σ f g hg
    show (phiFun g).1 = (phiFun f).1.comp σ.toMonoidHom
    by_cases hgood : Good f.1
    · have hg' : Good g.1 := by
        rw [hg]
        exact (good_comp f.1 σ).mpr hgood
      rw [phi_pos g hg', phi_pos f hgood]
      exact hg
    · have hg' : ¬ Good g.1 := by
        rw [hg]
        exact fun h => hgood ((good_comp f.1 σ).mp h)
      rw [phi_neg g hg', phi_neg f hgood]
      show (g.1⁻¹ : F2 →* GG) = (f.1⁻¹ : F2 →* GG).comp σ.toMonoidHom
      rw [hg]
      rfl
  · rintro ⟨α, hα⟩
    have hg1 : Good f1 := by
      left
      simp [detf, f1]
    have hg2 : ¬ Good f2 := by
      have hd : detf f2 = 2 := by simp [detf, f2]
      unfold Good
      rw [hd]
      decide
    have a1 := hα ⟨f1, f1_surj⟩
    have a2 := hα ⟨f2, f2_surj⟩
    have b1 : (phiFun ⟨f1, f1_surj⟩).1 = f1 := by rw [phi_pos ⟨f1, f1_surj⟩ hg1]
    have b2 : (phiFun ⟨f2, f2_surj⟩).1 = f2⁻¹ := by rw [phi_neg ⟨f2, f2_surj⟩ hg2]
    have c1 : f1 = α.toMonoidHom.comp f1 := b1.symm.trans a1
    have c2 : (f2⁻¹ : F2 →* GG) = α.toMonoidHom.comp f2 := b2.symm.trans a2
    have d1 := DFunLike.congr_fun c1 (FreeGroup.of 0)
    have d2 := DFunLike.congr_fun c2 (FreeGroup.of 0)
    have e1 : f1 (FreeGroup.of 0) = Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5) := by
      simp [f1]
    have e2 : f2 (FreeGroup.of 0) = Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5) := by
      simp [f2]
    have d1' : Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5)
        = α (Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5)) := by
      rw [← e1]
      exact d1
    have d2' : (Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5))⁻¹
        = α (Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5)) := by
      rw [← e2]
      exact d2
    have hcon : Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5)
        = (Multiplicative.ofAdd ((1, 0) : ZMod 5 × ZMod 5))⁻¹ := d1'.trans d2'.symm
    have h5 : (1 : ZMod 5) = -1 := congrArg (fun z : GG => (Multiplicative.toAdd z).1) hcon
    revert h5
    decide

end Mo253581

theorem OMA.solution : type_of% @OMA.S_mo_253581.main := Mo253581.main'
