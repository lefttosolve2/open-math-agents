import OMAStatements.S_mo_172342
import Mathlib

namespace OMA.W241G

noncomputable def h (z : ℂ) : ℂ := (Complex.Gamma (z + 1))⁻¹

lemma h_diff : Differentiable ℂ h :=
  Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const 1)

lemma h_cd (n : ℕ) (x : ℂ) : ContDiffAt ℂ n h x := (h_diff.contDiff).contDiffAt

lemma hneg_cd (n : ℕ) (x : ℂ) : ContDiffAt ℂ n (fun z => h (-z)) x :=
  ((h_diff.comp differentiable_neg).contDiff).contDiffAt

lemma g_eq : (fun z : ℂ => (Complex.Gamma z)⁻¹) = fun z => z * h z := by
  funext z
  by_cases hz : z = 0
  · subst hz; simp [Complex.Gamma_zero]
  · simp only [h]
    rw [Complex.Gamma_add_one z hz, mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]

lemma h0 : h 0 = 1 := by simp [h, Complex.Gamma_one]

lemma h1 : iteratedDeriv 1 h 0 = (Real.eulerMascheroniConstant : ℂ) := by
  rw [iteratedDeriv_one]
  have H : HasDerivAt (fun z : ℂ => Complex.Gamma (z + 1)) (-(Real.eulerMascheroniConstant : ℂ)) 0 := by
    have := Complex.hasDerivAt_Gamma_one
    rw [show (1:ℂ) = 0 + 1 by ring] at this
    exact this.comp_add_const 0 1
  have H2 := H.inv (by simp [Complex.Gamma_one])
  have : h = fun z : ℂ => (Complex.Gamma (z + 1))⁻¹ := rfl
  rw [this, show (fun z : ℂ => (Complex.Gamma (z+1))⁻¹) = (fun z => Complex.Gamma (z+1))⁻¹ from rfl,
    H2.deriv]
  simp [Complex.Gamma_one]

lemma mulid (n : ℕ) (f : ℂ → ℂ) (hf : ∀ m : ℕ, ContDiffAt ℂ m f 0) :
    iteratedDeriv (n + 1) (fun z => z * f z) 0 = (n + 1) * iteratedDeriv n f 0 := by
  rw [iteratedDeriv_fun_mul (f := fun z : ℂ => z) contDiffAt_id (hf _)]
  rw [Finset.sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h1; simp at h1

lemma S_ident (z : ℂ) : z * ((Real.pi : ℂ) * (h z * h (-z))) = Complex.sin (Real.pi * z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · have : h z * h (-z) = (z * ((Real.pi : ℂ) / Complex.sin (Real.pi * z)))⁻¹ := by
      simp only [h]
      rw [← mul_inv, Complex.Gamma_add_one z hz, show -z + 1 = 1 - z by ring, mul_assoc,
        Complex.Gamma_mul_Gamma_one_sub]
    rw [this]
    by_cases hs : Complex.sin (Real.pi * z) = 0
    · simp [hs]
    · have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp

lemma sin3 : iteratedDeriv 3 (fun z : ℂ => Complex.sin (Real.pi * z)) 0 = -(Real.pi : ℂ)^3 := by
  rw [iteratedDeriv_comp_const_mul Complex.contDiff_sin]
  have : iteratedDeriv 3 Complex.sin = fun x => - Complex.cos x := by
    simp [iteratedDeriv_succ, Complex.deriv_sin, Complex.deriv_cos']
  simp [this]

lemma S2 : iteratedDeriv 2 (fun z => h z * h (-z)) 0
    = 2 * iteratedDeriv 2 h 0 - 2 * (Real.eulerMascheroniConstant : ℂ)^2 := by
  rw [iteratedDeriv_fun_mul (h_cd _ _) (hneg_cd _ _)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_comp_neg, neg_zero]
  rw [← h1]
  simp [h0]
  ring

lemma h2 : iteratedDeriv 2 h 0
    = (Real.eulerMascheroniConstant : ℂ)^2 - (Real.pi : ℂ)^2 / 6 := by
  have e := congrArg (fun f => iteratedDeriv 3 f 0) (funext S_ident)
  rw [sin3, mulid 2 _ (fun m => (contDiffAt_const.mul ((h_cd m 0).mul (hneg_cd m 0))))] at e
  rw [iteratedDeriv_const_mul_field, S2] at e
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e2 : (Real.pi : ℂ) * (3 * (2 * iteratedDeriv 2 h 0 - 2 * (Real.eulerMascheroniConstant : ℂ)^2)
      + (Real.pi : ℂ)^2) = 0 := by
    push_cast at e ⊢; linear_combination e
  have e3 := (mul_eq_zero.1 e2).resolve_left hp
  linear_combination e3 / 6

end OMA.W241G

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  rw [OMA.W241G.g_eq]
  have hc : ∀ m : ℕ, ContDiffAt ℂ m OMA.W241G.h 0 := fun m => OMA.W241G.h_cd m 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · rw [OMA.W241G.mulid 0 _ hc]; simp [OMA.W241G.h0]
  · rw [OMA.W241G.mulid 1 _ hc, OMA.W241G.h1]; simp; ring
  · rw [OMA.W241G.mulid 2 _ hc, OMA.W241G.h2]; simp [Nat.factorial]; ring
