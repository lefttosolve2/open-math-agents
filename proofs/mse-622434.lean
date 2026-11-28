import OMAStatements.S_mse_622434
import Mathlib

/-!
A cube with integer edge `a > 0` cannot be a perfect cuboid: its face diagonal `d` would satisfy
`d² = 2a²`, so `√2 = d / a` would be rational, contradicting the irrationality of `√2`.
-/

/-- No positive integers satisfy `d² = a² + a²`. -/
lemma no_sq_eq_two_sq (a d : ℕ) (ha : 0 < a) (h : d ^ 2 = a ^ 2 + a ^ 2) : False := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  -- In the reals, `(d / a)² = 2` with `d / a ≥ 0`, so `d / a = √2`.
  have hsq : ((d : ℝ) / a) ^ 2 = 2 := by
    have hR : (d : ℝ) ^ 2 = 2 * (a : ℝ) ^ 2 := by exact_mod_cast (by omega : d ^ 2 = 2 * a ^ 2)
    rw [div_pow, hR]; field_simp
  have hroot : Real.sqrt 2 = (d : ℝ) / a := by
    rw [← hsq, Real.sqrt_sq (by positivity)]
  -- That makes `√2` rational.
  exact irrational_sqrt_two ⟨(d : ℚ) / a, by push_cast; exact hroot.symm⟩

theorem OMA.solution : type_of% @OMA.S_mse_622434.main := by
  intro a ⟨ha, _, _, ⟨d, hd⟩, _⟩
  exact no_sq_eq_two_sq a d ha hd
