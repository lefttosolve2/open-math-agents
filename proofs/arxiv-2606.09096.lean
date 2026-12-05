import OMAStatements.S_arxiv_2606_09096
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := by
  intro a n z ha
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hint : ∀ x : ℝ, OMA.S_arxiv_2606_09096.intervalMode a n x * Complex.exp (Complex.I * z * x) =
      Complex.exp ((Complex.I * (z + (Real.pi : ℂ) * n / a)) * x) := by
    intro x
    unfold OMA.S_arxiv_2606_09096.intervalMode
    rw [← Complex.exp_add]
    congr 1
    ring
  simp only [hint]
  have e1 : (a : ℂ) * z + n * (Real.pi : ℂ) = (z + (Real.pi : ℂ) * n / a) * a := by
    field_simp
  rw [e1]
  generalize z + (Real.pi : ℂ) * n / a = w
  split_ifs with h0
  · subst h0
    simp
    ring
  · have hc : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero h0
    rw [integral_exp_mul_complex hc, Complex.sin]
    have h1 : Complex.I * w * ((-a : ℝ) : ℂ) = -(w * a) * Complex.I := by push_cast; ring
    have h2 : Complex.I * w * (a : ℂ) = w * a * Complex.I := by ring
    rw [h1, h2, div_eq_iff hc]
    simp only [neg_mul]
    field_simp
    linear_combination (Complex.exp (w * a * Complex.I) - Complex.exp (-(w * a * Complex.I))) * Complex.I_sq
