import OMAStatements.S_mo_53739
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_53739.main := fun c hc => ⟨fun x hx => by
    have hne : x + c ≠ 0 := by linarith
    have h0 : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id' x).add_const c
    constructor
    · have h1 : HasDerivAt (fun y : ℝ => (y + c)⁻¹) (-1 / (x + c) ^ 2) x := h0.inv hne
      have e : (-1 : ℝ) / (x + c) ^ 2 = -((x + c) ^ 2)⁻¹ := by rw [neg_div, one_div]
      exact h1.congr_deriv e
    · have h2 : HasDerivAt (fun y : ℝ => (y + c)^2) (((2:ℕ):ℝ) * (x + c) ^ (2 - 1) * 1) x :=
        h0.pow 2
      have h3 : HasDerivAt (fun y : ℝ => ((y + c)^2)⁻¹)
          (-(((2:ℕ):ℝ) * (x + c) ^ (2 - 1) * 1) / ((x + c) ^ 2) ^ 2) x :=
        h2.inv (pow_ne_zero 2 hne)
      have h4 : HasDerivAt (fun y : ℝ => -((y + c)^2)⁻¹)
          (-(-(((2:ℕ):ℝ) * (x + c) ^ (2 - 1) * 1) / ((x + c) ^ 2) ^ 2)) x := h3.neg
      refine h4.congr_deriv ?_
      have e1 : (2 - 1 : ℕ) = 1 := rfl
      have hu : (x + c)⁻¹ * (x + c) = 1 := inv_mul_cancel₀ hne
      rw [e1, pow_one, neg_div, neg_neg, div_eq_iff (pow_ne_zero 2 (pow_ne_zero 2 hne))]
      push_cast
      linear_combination (-(2 * (x + c)) * (1 + (x + c)⁻¹ * (x + c)
        + ((x + c)⁻¹ * (x + c))^2)) * hu,
  by norm_num, by norm_num, by norm_num⟩
