import OMAStatements.S_mo_172342

import Mathlib

namespace OMA.Aux_mo172342
open Complex

noncomputable def f : ℂ → ℂ := fun z => (Gamma z)⁻¹

lemma f_diff : Differentiable ℂ f := differentiable_one_div_Gamma

lemma f_cd : ContDiff ℂ ⊤ f := f_diff.contDiff

lemma f_mul : f = (id : ℂ → ℂ) * (fun z => f (z + 1)) := by
  funext z
  exact one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z

lemma f_one : f 1 = 1 := by simp [f]

lemma deriv_f_one : deriv f 1 = (Real.eulerMascheroniConstant : ℂ) := by
  have h := (Complex.hasDerivAt_Gamma_one).inv (by simp)
  have : deriv f 1 = _ := h.deriv
  rw [this]; simp

lemma k_cd {n : WithTop ℕ∞} : ContDiff ℂ n (fun z => f (z + 1)) :=
  f_diff.contDiff.comp (contDiff_id.add contDiff_const)

lemma d1 : iteratedDeriv 1 f 0 = 1 := by
  rw [f_mul, iteratedDeriv_mul contDiff_id.contDiffAt k_cd.contDiffAt]
  simp [Finset.sum_range_succ, iteratedDeriv_id, f_one]

lemma d2 : iteratedDeriv 2 f 0 = 2 * (Real.eulerMascheroniConstant : ℂ) := by
  rw [f_mul, iteratedDeriv_mul contDiff_id.contDiffAt k_cd.contDiffAt]
  have : iteratedDeriv 1 (fun z => f (z + 1)) 0 = (Real.eulerMascheroniConstant : ℂ) := by
    rw [iteratedDeriv_one, deriv_comp_add_const, zero_add, deriv_f_one]
  simp [Finset.sum_range_succ, iteratedDeriv_id, this]

lemma prod_eq : (f * fun z => f (-z)) = fun z => (-(z * Complex.sin ((Real.pi : ℂ) * z))) / (Real.pi : ℂ) := by
  funext z
  rcases eq_or_ne z 0 with rfl | hz
  · simp [f]
  · have h1 := Gamma_mul_Gamma_one_sub z
    have h2 : Gamma (1 - z) = (-z) * Gamma (-z) := by
      rw [← Gamma_add_one (-z) (neg_ne_zero.mpr hz)]; ring_nf
    rw [h2] at h1
    have hz' : (-z) ≠ 0 := neg_ne_zero.mpr hz
    have h3 : Gamma z * Gamma (-z) = (Real.pi : ℂ) / sin ((Real.pi : ℂ) * z) / (-z) := by
      rw [eq_div_iff hz', ← h1]; ring
    simp only [Pi.mul_apply, f]
    rw [← mul_inv, h3, inv_div]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    by_cases hs : sin ((Real.pi : ℂ) * z) = 0
    · simp [hs]
    · field_simp

lemma dsin (c : ℂ) : deriv (fun x : ℂ => Complex.sin (c * x)) = fun x => c * Complex.cos (c * x) := by
  funext x
  have := ((hasDerivAt_id x).const_mul c).csin
  simpa [mul_comm] using this.deriv

lemma dcos (c : ℂ) : deriv (fun x : ℂ => c * Complex.cos (c * x)) = fun x => -(c * c) * Complex.sin (c * x) := by
  funext x
  have := (((hasDerivAt_id x).const_mul c).ccos).const_mul c
  simp at this
  rw [this.deriv]; ring

lemma d3sin (c : ℂ) : iteratedDeriv 3 (fun x : ℂ => Complex.sin (c * x)) 0 = -(c ^ 3) := by
  have h : deriv (fun x : ℂ => -(c * c) * Complex.sin (c * x)) = fun x => -(c * c) * (c * Complex.cos (c * x)) := by
    funext x
    rw [deriv_const_mul_field, congrFun (dsin c) x]
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, dsin, dcos, h]
  simp; ring

lemma d4G : iteratedDeriv 4 (fun z : ℂ => (-(z * Complex.sin ((Real.pi : ℂ) * z))) / (Real.pi : ℂ)) 0 = 4 * (Real.pi : ℂ) ^ 2 := by
  have hP : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (fun z : ℂ => (-(z * Complex.sin ((Real.pi : ℂ) * z))) / (Real.pi : ℂ)) = (fun z => z * (-(Complex.sin ((Real.pi : ℂ) * z)) / (Real.pi : ℂ))) := by
    funext z; ring
  have s : ∀ n, ContDiff ℂ n (fun z : ℂ => -(Complex.sin ((Real.pi : ℂ) * z)) / (Real.pi : ℂ)) := fun n => by fun_prop
  rw [e, iteratedDeriv_fun_mul (by fun_prop) (s 4).contDiffAt]
  simp [Finset.sum_range_succ, iteratedDeriv_fun_id]
  rw [d3sin]
  field_simp

lemma d3 : iteratedDeriv 3 f 0 = 3 * (Real.eulerMascheroniConstant : ℂ) ^ 2 - (Real.pi : ℂ) ^ 2 / 2 := by
  have h := congrArg (fun F => iteratedDeriv 4 F 0) prod_eq
  rw [iteratedDeriv_mul (by exact f_diff.contDiff.contDiffAt) (by exact (f_diff.contDiff.comp contDiff_neg).contDiffAt)] at h
  rw [d4G] at h
  have g : ∀ i, iteratedDeriv i (fun z => f (-z)) 0 = (-1) ^ i * iteratedDeriv i f 0 := by
    intro i; rw [iteratedDeriv_comp_neg]; simp
  simp only [g, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have h0 : iteratedDeriv 0 f 0 = 0 := by simp [f]
  simp [d1, d2, h0] at h
  have c : (Nat.choose 4 2 : ℂ) = 6 := by norm_num [Nat.choose]
  rw [c] at h
  linear_combination (-1/8 : ℂ) * h

end OMA.Aux_mo172342

theorem OMA.solution : type_of% @OMA.S_mo_172342.main := by
  have h0 : iteratedDeriv 0 OMA.Aux_mo172342.f 0 = 0 := by simp [OMA.Aux_mo172342.f]
  have h1 := OMA.Aux_mo172342.d1
  have h2 := OMA.Aux_mo172342.d2
  have h3 := OMA.Aux_mo172342.d3
  refine ⟨?_, ?_, ?_, ?_⟩
  · change iteratedDeriv 0 OMA.Aux_mo172342.f 0 / _ = _
    rw [h0]; simp
  · change iteratedDeriv 1 OMA.Aux_mo172342.f 0 / _ = _
    rw [h1]; simp
  · change iteratedDeriv 2 OMA.Aux_mo172342.f 0 / _ = _
    rw [h2]; simp [Nat.factorial]
  · change iteratedDeriv 3 OMA.Aux_mo172342.f 0 / _ = _
    rw [h3]; simp [Nat.factorial]; ring
