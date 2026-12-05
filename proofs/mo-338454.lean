import OMAStatements.S_mo_338454
import Mathlib
open MeasureTheory Set

private lemma lap (s : ℂ) (hs : 0 < s.re) : ∫ t : ℝ in Ioi 0, Complex.exp (-s * t) = 1 / s := by
  simpa using (integral_exp_mul_complex_Ioi (a := -s) (by simpa using neg_lt_zero.mpr hs) 0)

theorem OMA.solution : type_of% @OMA.S_mo_338454.main := by
  intro s hs
  have hp : 0 < (s + 1).re := by simp; linarith
  have nz (z : ℂ) (hz : 0 < z.re) : z ≠ 0 := by rintro rfl; simp at hz
  have hi (z : ℂ) (hz : 0 < z.re) : IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Ioi 0) := by
    by_contra hn
    have h := integral_undef hn
    have hh := lap z hz
    rw [h] at hh
    exact (one_div_ne_zero (nz z hz)) hh.symm
  have he : (fun t : ℝ => Complex.exp (-s * t) * (1 - Complex.exp (-t))) =
      (fun t : ℝ => Complex.exp (-s * t) - Complex.exp (-(s + 1) * t)) := by
    funext t
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [he, integral_sub (hi s hs) (hi _ hp), lap s hs, lap _ hp]
  field_simp [nz s hs, nz _ hp]
  <;> ring
