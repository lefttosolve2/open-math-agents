import OMAStatements.S_mo_261343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by
  intro a₀ a₁ r h
  have ha : 0 < |a₁| := abs_pos.mpr h
  constructor
  · rintro ⟨x, hx, hx0⟩
    have : a₀ = -(a₁ * x) := by linarith
    rw [this, abs_neg, abs_mul]
    calc |a₁| * |x| < |a₁| * r := mul_lt_mul_of_pos_left hx ha
      _ = r * |a₁| := mul_comm _ _
  · intro hlt
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ ha]
      exact hlt
    · field_simp
      ring
