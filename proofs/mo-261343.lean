import OMAStatements.S_mo_261343
import Mathlib

/-!
The only root of `a₁ x + a₀` is `x = -a₀ / a₁`, whose absolute value is `|a₀| / |a₁|`;
so a root lies in `(-r, r)` iff `|a₀| < r |a₁|`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r ha
  have hpos : 0 < |a₁| := abs_pos.mpr ha
  constructor
  · rintro ⟨x, hx, hxe⟩
    have h0 : a₀ = -(a₁ * x) := by linarith
    rw [h0, abs_neg, abs_mul, mul_comm]
    exact mul_lt_mul_of_pos_right hx hpos
  · intro h
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ hpos]
      exact h
    · linear_combination (-a₀) * (mul_inv_cancel₀ ha)
