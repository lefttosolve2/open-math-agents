import OMAStatements.S_mo_261343
import Mathlib

/- The unique root is `x = -a₀ / a₁`, and `|x| = |a₀| / |a₁|`. -/
theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r h
  have hpos : 0 < |a₁| := abs_pos.mpr h
  constructor
  · rintro ⟨x, hx, he⟩
    have e : a₀ = -(a₁ * x) := by linarith
    rw [e, abs_neg, abs_mul]
    nlinarith [mul_lt_mul_of_pos_left hx hpos]
  · intro hlt
    have e : a₁ * (-a₀ / a₁) = -a₀ := by field_simp
    refine ⟨-a₀ / a₁, ?_, by linarith⟩
    rw [abs_div, abs_neg, div_lt_iff₀ hpos]
    exact hlt
