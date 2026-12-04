import OMAStatements.S_arxiv_2606_09096
import Mathlib

open Complex in
theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hfun : (fun x : ℝ => OMA.S_arxiv_2606_09096.intervalMode a n x * exp (I * z * x)) =
      fun x : ℝ => exp ((I * (z + (Real.pi : ℂ) * n / a)) * x) := by
    funext x
    unfold OMA.S_arxiv_2606_09096.intervalMode
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hfun]
  split_ifs with hw
  · rw [hw]
    simp only [mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
    push_cast
    rw [Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : I * (z + (Real.pi : ℂ) * n / a) ≠ 0 := mul_ne_zero I_ne_zero hw
    rw [integral_exp_mul_complex hc]
    have e0 : (a : ℂ) * z + n * (Real.pi : ℂ) = a * (z + (Real.pi : ℂ) * n / a) := by
      field_simp
    rw [e0, Complex.sin]
    have e1 : I * (z + (Real.pi : ℂ) * n / a) * ((a : ℝ) : ℂ) =
        (a : ℂ) * (z + (Real.pi : ℂ) * n / a) * I := by ring
    have e2 : I * (z + (Real.pi : ℂ) * n / a) * ((-a : ℝ) : ℂ) =
        -((a : ℂ) * (z + (Real.pi : ℂ) * n / a)) * I := by push_cast; ring
    rw [e1, e2]
    generalize Complex.exp ((a : ℂ) * (z + (Real.pi : ℂ) * n / a) * I) = A
    generalize Complex.exp (-((a : ℂ) * (z + (Real.pi : ℂ) * n / a)) * I) = B
    generalize z + (Real.pi : ℂ) * n / a = w at hc hw ⊢
    rw [div_eq_div_iff hc hw]
    linear_combination (A - B) * w * I_sq
