import OMAStatements.S_mo_374723
import Mathlib

-- Problem: mo-374723
-- Upstream: https://mathoverflow.net/questions/374723
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

noncomputable section


noncomputable section
namespace OMA.Aux_mo_374723

open OMA.S_mo_374723

private theorem imag_of_star_eq_neg (a : H) (h : star a = -a) :
    imag (vec a) = a := by
  have hre := Quaternion.star_eq_neg.mp h
  exact Quaternion.ext (imag (vec a)) a hre.symm rfl rfl rfl

theorem rot_inverse (q : U) (v : D) :
    rot q (vec (star q.val * imag v * q.val)) = v := by
  have hp : star (imag v) = -(imag v) := Quaternion.star_eq_neg.mpr rfl
  have hc : star (star q.val * imag v * q.val) = -(star q.val * imag v * q.val) := by
    simp [star_mul, hp, mul_assoc]
  have hq : q.val * star q.val = 1 := q.property.2
  unfold rot
  rw [imag_of_star_eq_neg _ hc]
  have hcancel : q.val * (star q.val * imag v * q.val) * star q.val = imag v := calc
    _ = (q.val * star q.val) * imag v * (q.val * star q.val) := by
      simp only [mul_assoc]
    _ = imag v := by rw [hq, one_mul, mul_one]
  rw [hcancel]
  funext i
  fin_cases i <;> rfl

private def flip (x : P × H) : P × H := (x.1, star x.2)

def quotientFlip (act : P → U → P) : Quot (frameRel act) ≃ Quot (coRel act) where
  toFun := Quot.map flip (by
    rintro a _ ⟨q, rfl⟩
    exact ⟨q, by simp [flip, star_mul]⟩)
  invFun := Quot.map flip (by
    rintro a _ ⟨q, rfl⟩
    exact ⟨q, by simp [flip, star_mul]⟩)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      rcases a with ⟨p, a⟩
      change Quot.mk _ (p, star (star a)) = Quot.mk _ (p, a)
      rw [star_star]
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ a =>
      rcases a with ⟨p, a⟩
      change Quot.mk _ (p, star (star a)) = Quot.mk _ (p, a)
      rw [star_star]

def conjugation : H ≃ₗᵢ[ℝ] H where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_add' := star_add
  map_smul' := Quaternion.star_smul
  norm_map' := Quaternion.norm_star

theorem omega_action (r s t : ℝ) (v : D) :
    imag ((omega r s t).mulVec v) = rho r s t * imag v - imag v * rho r s t := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [imag, rho, omega, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem spin_action (r s t : ℝ) (a : H) :
    spin (omega r s t) a = rho r s t * a := by
  unfold spin
  apply Quaternion.ext <;>
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [omega, rho, I, J, K] <;> ring

theorem left_action (r s t : ℝ) (a d : H) :
    d + rho r s t * a = leftForm r s t a d := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [leftForm, rho] <;> ring

theorem right_action (r s t : ℝ) (a d : H) :
    d - a * rho r s t = rightForm r s t a d := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [rightForm, rho] <;> ring

theorem star_rho (r s t : ℝ) : star (rho r s t) = -rho r s t :=
  Quaternion.star_eq_neg.mpr rfl

theorem star_left (r s t : ℝ) (a d : H) :
    star (d + rho r s t * a) = star d - star a * rho r s t := by
  rw [star_add, star_mul, star_rho, mul_neg, sub_eq_add_neg]

end OMA.Aux_mo_374723

open OMA.S_mo_374723 OMA.Aux_mo_374723 in
theorem OMA.solution : type_of% @OMA.S_mo_374723.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro P V _ _ act E hE
    refine ⟨?_, fun _ => rfl, ⟨quotientFlip act, fun _ _ => rfl⟩⟩
    intro p q x
    apply (E (act p q)).injective
    rw [LinearEquiv.apply_symm_apply, hE, rot_inverse, LinearEquiv.apply_symm_apply]
  · have hcont : (conjugation.toContinuousLinearEquiv.toContinuousLinearMap : H → H) =
        (conjugation.toLinearEquiv : H → H) := rfl
    refine ⟨conjugation.toLinearEquiv, fun _ => rfl, ?_, ?_, ?_⟩
    · rw [← hcont]
      exact conjugation.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    · intro a d
      rw [← hcont, ContinuousLinearMap.fderiv]
      rfl
    · intro q a
      exact star_mul _ _
  · intro r s t
    dsimp only
    refine ⟨omega_action r s t, ?_, ?_, ?_, ?_, ?_⟩
    · have hskew (i j : Fin 3) : omega r s t i j + omega r s t j i = 0 := by
        fin_cases i <;> fin_cases j <;> simp [omega]
      intro B
      constructor
      · intro h
        funext i j
        have h₁ := h j i
        have h₂ := hskew i j
        linarith
      · rintro rfl i j
        exact hskew j i
    · intro a d
      rw [spin_action]
      refine ⟨left_action r s t a d, rfl, right_action r s t a d, ?_⟩
      rw [← left_action, star_left, right_action]
    · intro q dq a d
      have hq : q.val * star q.val = 1 := q.property.2
      rw [← right_action, sub_mul, ← mul_assoc (a * q.val), mul_assoc a q.val,
        hq, mul_one, mul_add, add_sub_add_right_eq_sub, mul_assoc]
    · intro φ
      simp only [spin_action, star_left]
      constructor
      · intro h
        have h₁ := h (1 : H) (0 : H)
        simpa using h₁.symm
      · rintro rfl a d
        rfl
    · constructor
      · intro h
        have hK := congrArg (fun a : H => a.imK) (h I 0)
        have hJ := congrArg (fun a : H => a.imJ) (h I 0)
        have hR := congrArg (fun a : H => a.imK) (h J 0)
        simp [I, J, leftForm, rightForm, Quaternion.imI_zero, Quaternion.imJ_zero,
          Quaternion.imK_zero] at hK hJ hR
        have hr : r = 0 := by linarith
        have hs : s = 0 := by linarith
        have ht : t = 0 := by linarith
        subst r
        subst s
        subst t
        rfl
      · intro h a d
        have hr : r = 0 := congrArg (fun a : H => a.imI) h
        have hs : s = 0 := congrArg (fun a : H => a.imJ) h
        have ht : t = 0 := congrArg (fun a : H => a.imK) h
        rw [← left_action, ← right_action, h, hr, hs, ht]
        have hzero : rho 0 0 0 = 0 := rfl
        simp [hzero]
