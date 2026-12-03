import OMAStatements.S_mo_172342
import Mathlib

namespace OMA.X_mo_172342

open Complex

noncomputable def shiftedRecip (z : ℂ) : ℂ := (Gamma (z + 1))⁻¹

lemma recip_recurrence (z : ℂ) : (Gamma z)⁻¹ = z * shiftedRecip z :=
  one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z

lemma shiftedRecip_analytic : AnalyticAt ℂ shiftedRecip 0 := by
  have hd : Differentiable ℂ shiftedRecip :=
    differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 : ℂ))
  exact hd.analyticAt 0

lemma shiftedRecip_zero : shiftedRecip 0 = 1 := by simp [shiftedRecip, Gamma_one]

lemma shiftedRecip_deriv : deriv shiftedRecip 0 = (Real.eulerMascheroniConstant : ℂ) := by
  have h := hasDerivAt_Gamma_one.inv (by simp [Gamma_one])
  have hshift : HasDerivAt (fun z : ℂ => z + 1) 1 0 := (hasDerivAt_id (0 : ℂ)).add_const 1
  have h' := h.comp_of_eq 0 hshift (by simp)
  change deriv (fun z : ℂ => (Gamma (z + 1))⁻¹) 0 = _
  simpa [Function.comp_def, Gamma_one] using h'.deriv

lemma reflection (z : ℂ) :
    z * (shiftedRecip z * shiftedRecip (-z)) = sin ((Real.pi : ℂ) * z) / Real.pi := by
  rw [← mul_assoc, ← recip_recurrence, shiftedRecip, add_comm (-z) 1, ← sub_eq_add_neg,
    ← mul_inv, Gamma_mul_Gamma_one_sub, inv_div]

lemma deriv_id_mul (f : ℂ → ℂ) (n : ℕ) (hf : ContDiffAt ℂ (n + 1 : ℕ) f 0) :
    iteratedDeriv (n + 1) (fun z => z * f z) 0 = (n + 1 : ℂ) * iteratedDeriv n f 0 := by
  have hi : ContDiffAt ℂ (n + 1 : ℕ) (fun z : ℂ => z) 0 := contDiffAt_id
  have hdiff : ContDiffAt ℂ (↑(n + 1) : WithTop ℕ∞) f 0 := by exact hf
  rw [iteratedDeriv_fun_mul (show ContDiffAt ℂ (↑(n + 1) : WithTop ℕ∞) (fun z : ℂ => z) 0 from hi) hdiff]
  simp only [iteratedDeriv_fun_id_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega : 1 < n + 1 + 1))]
  simp [Nat.choose_one_right]

lemma shiftedRecip_second : iteratedDeriv 2 shiftedRecip 0 =
    (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 6 := by
  let H : ℂ → ℂ := fun z => shiftedRecip z * shiftedRecip (-z)
  have ha : AnalyticAt ℂ (fun z => shiftedRecip (-z)) 0 :=
    shiftedRecip_analytic.comp_of_eq (by fun_prop) (neg_zero : -(0 : ℂ) = 0)
  have hH : ContDiffAt ℂ (3 : ℕ) H 0 := (shiftedRecip_analytic.mul ha).contDiffAt
  have hs : iteratedDeriv 3 (fun z : ℂ => sin ((Real.pi : ℂ) * z) / Real.pi) 0 =
      -(Real.pi : ℂ) ^ 2 := by
    rw [iteratedDeriv_div_const, iteratedDeriv_comp_const_mul (f := sin) contDiff_sin]
    rw [show (3 : ℕ) = 2 * 1 + 1 by decide, iteratedDeriv_odd_sin]
    simp only [mul_zero, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, pow_one,
      cos_zero, mul_one, mul_neg, neg_mul]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    <;> ring
  have h₃ : 3 * iteratedDeriv 2 H 0 = -(Real.pi : ℂ) ^ 2 := by
    calc
      _ = iteratedDeriv 3 (fun z => z * H z) 0 := by
        have h := (deriv_id_mul H 2 hH).symm
        norm_num at h
        exact h
      _ = _ := by
        rw [show (fun z => z * H z) = _ from funext reflection]
        exact hs
  have h₂ : iteratedDeriv 2 H 0 =
      2 * iteratedDeriv 2 shiftedRecip 0 - 2 * (Real.eulerMascheroniConstant : ℂ) ^ 2 := by
    change iteratedDeriv 2 (fun z => shiftedRecip z * shiftedRecip (-z)) 0 = _
    rw [iteratedDeriv_fun_mul shiftedRecip_analytic.contDiffAt ha.contDiffAt]
    norm_num [Finset.sum_range_succ, iteratedDeriv_comp_neg, shiftedRecip_zero,
      iteratedDeriv_one, shiftedRecip_deriv, smul_eq_mul]
    ring
  rw [h₂] at h₃
  linear_combination h₃ / 6

end OMA.X_mo_172342

open OMA.X_mo_172342

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  rw [funext recip_recurrence]
  have h₁ := deriv_id_mul shiftedRecip 0 shiftedRecip_analytic.contDiffAt
  have h₂ := deriv_id_mul shiftedRecip 1 shiftedRecip_analytic.contDiffAt
  have h₃ := deriv_id_mul shiftedRecip 2 shiftedRecip_analytic.contDiffAt
  norm_num [h₁, h₂, h₃, shiftedRecip_zero, iteratedDeriv_one, shiftedRecip_deriv, shiftedRecip_second] <;> ring
