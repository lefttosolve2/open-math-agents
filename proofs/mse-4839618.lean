import OMAStatements.S_mse_4839618
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4839618.main := by
  intro θ n h
  have key : ∀ y : ℝ, Real.cos y ≠ 0 → Real.cos (3 * y) ≠ 0 →
      Real.tan (3 * y) - Real.tan y = 2 * (Real.sin y / Real.cos (3 * y)) := by
    intro y h1 h3
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_sub_div _ _ h3 h1, mul_div_assoc',
      div_eq_div_iff (mul_ne_zero h3 h1) h3, ← Real.sin_sub, show 3 * y - y = 2 * y by ring, Real.sin_two_mul]
    ring
  have hterm : ∀ r ∈ Finset.range (n + 1), Real.tan (3 ^ (r + 1) * θ) - Real.tan (3 ^ r * θ) =
      2 * (Real.sin (3 ^ r * θ) / Real.cos (3 ^ (r + 1) * θ)) := by
    intro r hr
    have hr' : r < n + 1 := Finset.mem_range.mp hr
    have e : (3 : ℝ) ^ (r + 1) * θ = 3 * (3 ^ r * θ) := by ring
    rw [e]
    exact key _ (h r (by omega)) (by rw [← e]; exact h (r + 1) (by omega))
  have tel := Finset.sum_range_sub (fun r => Real.tan (3 ^ r * θ)) (n + 1)
  simp only [pow_zero, one_mul] at tel
  rw [Finset.mul_sum, ← Finset.sum_congr rfl hterm, tel]
