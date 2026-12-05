import OMAStatements.S_mo_253581
import Mathlib

namespace OMA.P_mo_253581

open Multiplicative

abbrev FF := FreeGroup (Fin 2)
abbrev AA := Multiplicative (ZMod 5 × ZMod 5)

/-- The abelianisation map of the free group of rank 2. -/
noncomputable def ab : FF →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift (fun i : Fin 2 => ofAdd (if i = 0 then ((1 : ℤ), (0 : ℤ)) else (0, 1)))

lemma ab0 : toAdd (ab (FreeGroup.of 0)) = (1, 0) := by simp [ab]
lemma ab1 : toAdd (ab (FreeGroup.of 1)) = (0, 1) := by simp [ab]

lemma key {R : Type} [CommRing R] (f : FF →* Multiplicative (R × R)) (w : FF) :
    toAdd (f w) = (((toAdd (ab w)).1 : ℤ) : R) • toAdd (f (FreeGroup.of 0))
      + (((toAdd (ab w)).2 : ℤ) : R) • toAdd (f (FreeGroup.of 1)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    fin_cases i
    · simp [ab0]
    · simp [ab1]
  | inv_of i ih =>
    rw [map_inv f, map_inv ab, toAdd_inv, toAdd_inv, ih]
    ext <;> simp <;> ring
  | mul x y hx hy =>
    rw [map_mul f, map_mul ab, toAdd_mul, toAdd_mul, hx, hy]
    ext <;> simp <;> ring

/-- The determinant of the images of the two generators. -/
def dt {R : Type} [CommRing R] (f : FF →* Multiplicative (R × R)) : R :=
  (toAdd (f (FreeGroup.of 0))).1 * (toAdd (f (FreeGroup.of 1))).2
    - (toAdd (f (FreeGroup.of 0))).2 * (toAdd (f (FreeGroup.of 1))).1

lemma dt_comp {R : Type} [CommRing R] (f : FF →* Multiplicative (R × R)) (σ : FF →* FF) :
    dt (f.comp σ) = ((dt (ab.comp σ) : ℤ) : R) * dt f := by
  have h0 := key f (σ (FreeGroup.of 0))
  have h1 := key f (σ (FreeGroup.of 1))
  simp only [dt, MonoidHom.comp_apply, h0, h1]
  simp
  ring

lemma dt_ab : dt ab = 1 := by simp [dt, ab0, ab1]

lemma dt_sq (σ : MulAut FF) : (dt (ab.comp σ.toMonoidHom)) ^ 2 = 1 := by
  have h := dt_comp (ab.comp σ.toMonoidHom) σ.symm.toMonoidHom
  have e : (ab.comp σ.toMonoidHom).comp σ.symm.toMonoidHom = ab := by
    ext x <;> simp
  rw [e, dt_ab] at h
  simp only [Int.cast_id] at h
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h.symm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> norm_num

lemma dt_inv (f : FF →* AA) : dt (invMonoidHom.comp f) = dt f := by
  simp [dt]

abbrev SS := {f : FF →* AA // Function.Surjective f}

noncomputable def phiFun (f : SS) : SS :=
  if (dt f.1) ^ 2 = 1 then f else ⟨invMonoidHom.comp f.1, inv_surjective.comp f.2⟩

lemma phiFun_invol : Function.Involutive phiFun := by
  intro f
  by_cases h : (dt f.1) ^ 2 = 1
  · simp [phiFun, h]
  · have h' : ¬ (dt (invMonoidHom.comp f.1)) ^ 2 = 1 := by rwa [dt_inv]
    simp only [phiFun, h, h', if_false]
    apply Subtype.ext
    ext x <;> simp

noncomputable def f0 : FF →* AA :=
  FreeGroup.lift (fun i : Fin 2 => ofAdd (if i = 0 then ((1 : ZMod 5), (0 : ZMod 5)) else (0, 1)))

noncomputable def f1 : FF →* AA :=
  FreeGroup.lift (fun i : Fin 2 => ofAdd (if i = 0 then ((2 : ZMod 5), (0 : ZMod 5)) else (0, 1)))

lemma f0_surj : Function.Surjective f0 := by
  intro y
  refine ⟨FreeGroup.of 0 ^ (toAdd y).1.val * FreeGroup.of 1 ^ (toAdd y).2.val, ?_⟩
  apply toAdd.injective
  ext <;> simp [f0]

lemma f1_surj : Function.Surjective f1 := by
  intro y
  refine ⟨FreeGroup.of 0 ^ (3 * (toAdd y).1).val * FreeGroup.of 1 ^ (toAdd y).2.val, ?_⟩
  apply toAdd.injective
  have h6 : (3 : ZMod 5) * 2 = 1 := by decide
  ext
  · simp [f1, mul_comm]
    rw [← mul_assoc, mul_comm 2 3, h6, one_mul]
  · simp [f1]

end OMA.P_mo_253581

open OMA.P_mo_253581 Multiplicative in
theorem OMA.solution : type_of% @OMA.S_mo_253581.main := by
  refine ⟨AA, inferInstance, inferInstance, phiFun_invol.toPerm phiFun, ?_, ?_⟩
  · intro σ f g hg
    have hd : (dt g.1) ^ 2 = (dt f.1) ^ 2 := by
      rw [hg, dt_comp, mul_pow, ← Int.cast_pow, dt_sq]
      simp
    show (phiFun g).1 = (phiFun f).1.comp σ.toMonoidHom
    by_cases h : (dt f.1) ^ 2 = 1
    · have h' : (dt g.1) ^ 2 = 1 := by rw [hd, h]
      simp only [phiFun, h, h', if_true]
      exact hg
    · have h' : ¬ (dt g.1) ^ 2 = 1 := by rwa [hd]
      simp only [phiFun, h, h', if_false]
      rw [hg]
      rfl
  · rintro ⟨α, hα⟩
    have e0 := hα ⟨f0, f0_surj⟩
    have e1 := hα ⟨f1, f1_surj⟩
    have d0 : (dt f0) ^ 2 = 1 := by simp [dt, f0]
    have d1 : ¬ (dt f1) ^ 2 = 1 := by
      have : dt f1 = 2 := by simp [dt, f1]
      rw [this]; decide
    have e0' : f0 = α.toMonoidHom.comp f0 := by
      simpa [Function.Involutive.toPerm, phiFun, d0] using e0
    have e1' : invMonoidHom.comp f1 = α.toMonoidHom.comp f1 := by
      simpa [Function.Involutive.toPerm, phiFun, d1] using e1
    have a0 := DFunLike.congr_fun e0' (FreeGroup.of 1)
    have a1 := DFunLike.congr_fun e1' (FreeGroup.of 1)
    have v0 : f0 (FreeGroup.of 1) = ofAdd ((0 : ZMod 5), (1 : ZMod 5)) := by simp [f0]
    have v1 : f1 (FreeGroup.of 1) = ofAdd ((0 : ZMod 5), (1 : ZMod 5)) := by simp [f1]
    simp only [MonoidHom.comp_apply, v0, v1] at a0 a1
    rw [← a0] at a1
    revert a1
    simp only [invMonoidHom_apply]
    decide
