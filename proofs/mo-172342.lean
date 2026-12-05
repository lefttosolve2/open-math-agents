import OMAStatements.S_mo_172342
import Mathlib

/-
Proof idea.  Put h z = 1 / Gamma (z + 1), an entire function.  Then 1 / Gamma z = z * h z for
all z, so by the Leibniz rule the (n+1)-st derivative of 1 / Gamma at 0 is (n+1) times the n-th
derivative of h at 0.  We have h 0 = 1 and h' 0 = -Gamma' 1 = gamma.  For h'' 0 we use the
reflection formula in the form z * (h z * h (-z)) = sin (pi z) / pi: taking three derivatives
at 0 gives 3 * (2 h'' 0 - 2 gamma^2) = -pi^2.
-/

namespace OMA.Aux172342

open Complex

noncomputable def h (z : ℂ) : ℂ := (Gamma (z + 1))⁻¹

lemma h_diff : Differentiable ℂ h :=
  differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)

lemma h_zero : h 0 = 1 := by simp [h, Gamma_one]

lemma leib (H : ℂ → ℂ) (hH : Differentiable ℂ H) (n : ℕ) :
    iteratedDeriv (n + 1) (fun z : ℂ => z * H z) 0 = (n + 1) * iteratedDeriv n H 0 := by
  rw [iteratedDeriv_fun_mul (f := fun z : ℂ => z) contDiff_id.contDiffAt hH.contDiff.contDiffAt]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro b _ hb
    simp [iteratedDeriv_fun_id_zero, hb]
  · intro h1
    simp at h1

lemma g_eq : (fun z : ℂ => (Gamma z)⁻¹) = fun z => z * h z :=
  funext one_div_Gamma_eq_self_mul_one_div_Gamma_add_one

lemma h_deriv : HasDerivAt h (Real.eulerMascheroniConstant : ℂ) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => Gamma (z + 1)) (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    apply HasDerivAt.comp_add_const
    simpa using Complex.hasDerivAt_Gamma_one
  have h2 := h1.fun_inv (by simp [Gamma_one])
  change HasDerivAt (fun z : ℂ => (Gamma (z + 1))⁻¹) _ 0
  simpa [Gamma_one] using h2

lemma refl_eq (z : ℂ) :
    z * (h z * h (-z)) = Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
  have h1 := Gamma_mul_Gamma_one_sub z
  have h2 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z
  have h3 : (Gamma z)⁻¹ * (Gamma (1 - z))⁻¹
      = Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
    rw [← mul_inv, h1, inv_div]
  unfold h
  rw [← mul_assoc, ← h2, show -z + 1 = 1 - z by ring, h3]

lemma sin_deriv3 :
    iteratedDeriv 3 (fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ)) 0
      = -(Real.pi : ℂ) ^ 2 := by
  rw [iteratedDeriv_div_const, iteratedDeriv_comp_const_mul Complex.contDiff_sin]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [iteratedDeriv_succ]
  field_simp

lemma F_deriv2 : iteratedDeriv 2 (fun z : ℂ => h z * h (-z)) 0
    = 2 * iteratedDeriv 2 h 0 - 2 * (Real.eulerMascheroniConstant : ℂ) ^ 2 := by
  have hc : ContDiff ℂ 2 (fun z : ℂ => h (-z)) := h_diff.contDiff.comp contDiff_neg
  rw [iteratedDeriv_fun_mul (f := h) (g := fun z : ℂ => h (-z))
    h_diff.contDiff.contDiffAt hc.contDiffAt]
  simp [Finset.sum_range_succ, iteratedDeriv_comp_neg, iteratedDeriv_one, h_deriv.deriv, h_zero]
  ring

lemma h_deriv2 : iteratedDeriv 2 h 0
    = (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 6 := by
  have hF : Differentiable ℂ (fun z : ℂ => h z * h (-z)) :=
    h_diff.mul (h_diff.comp differentiable_neg)
  have e1 := leib _ hF 2
  have e2 : (fun z : ℂ => z * (h z * h (-z)))
      = fun z : ℂ => Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) :=
    funext refl_eq
  rw [e2] at e1
  have e3 : -(Real.pi : ℂ) ^ 2
      = 3 * (2 * iteratedDeriv 2 h 0 - 2 * (Real.eulerMascheroniConstant : ℂ) ^ 2) := by
    rw [← F_deriv2, ← sin_deriv3]
    refine e1.trans ?_
    norm_num
  linear_combination (-1 / 6 : ℂ) * e3

lemma a1 : iteratedDeriv 1 (fun z : ℂ => z * h z) 0 = 1 := by
  refine (leib h h_diff 0).trans ?_
  simp [h_zero]

lemma a2 : iteratedDeriv 2 (fun z : ℂ => z * h z) 0
    = 2 * (Real.eulerMascheroniConstant : ℂ) := by
  refine (leib h h_diff 1).trans ?_
  rw [iteratedDeriv_one, h_deriv.deriv]
  norm_num

lemma a3 : iteratedDeriv 3 (fun z : ℂ => z * h z) 0
    = 3 * ((Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 6) := by
  refine (leib h h_diff 2).trans ?_
  rw [h_deriv2]
  norm_num

end OMA.Aux172342

open Complex OMA.Aux172342 in
theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  rw [g_eq, a1, a2, a3]
  have f2 : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num [Nat.factorial]
  have f3 : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num [Nat.factorial]
  rw [f2, f3]
  refine ⟨by simp, by simp, ?_, ?_⟩
  · ring
  · ring
