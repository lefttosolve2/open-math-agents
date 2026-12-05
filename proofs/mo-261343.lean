import OMAStatements.S_mo_261343
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r h
  have hpos : 0 < |a₁| := abs_pos.mpr h
  constructor
  · rintro ⟨x, hx, hxe⟩
    have e : a₀ = -(a₁ * x) := by linarith
    rw [e, abs_neg, abs_mul]
    have := mul_lt_mul_of_pos_left hx hpos
    linarith
  · intro hr
    refine ⟨-a₀ / a₁, ?_, by field_simp <;> ring⟩
    rw [abs_div, abs_neg, div_lt_iff₀ hpos]
    linarith
