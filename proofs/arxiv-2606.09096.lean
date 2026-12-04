import OMAStatements.S_arxiv_2606_09096
import Mathlib

open OMA.S_arxiv_2606_09096

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set w := z + (Real.pi : ℂ) * n / a with hw
  have hfun : ∀ x : ℝ, intervalMode a n x * Complex.exp (Complex.I * z * x) =
      Complex.exp ((Complex.I * w) * x) := by
    intro x
    unfold intervalMode
    rw [← Complex.exp_add, hw]
    congr 1
    ring
  rw [intervalIntegral.integral_congr (fun x _ => hfun x)]
  split_ifs with hw0
  · rw [hw0]
    simp
    ring
  · have hc : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw0
    rw [integral_exp_mul_complex hc]
    have e1 : Complex.I * w * (a : ℂ) = (w * a) * Complex.I := by ring
    have e2 : Complex.I * w * ((-a : ℝ) : ℂ) = (-(w * a)) * Complex.I := by rw [Complex.ofReal_neg]; ring
    have e3 : (a : ℂ) * z + n * (Real.pi : ℂ) = w * a := by
      rw [hw]; field_simp
    rw [e1, e2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, e3]
    field_simp
    ring_nf