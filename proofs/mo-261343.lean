import OMAStatements.S_mo_261343
open OMA.S_mo_261343
namespace OMAAux_S_mo_261343

theorem main_aux : ∀ (a₀ a₁ r : ℝ), a₁ ≠ 0 →
    ((∃ x : ℝ, |x| < r ∧ a₁*x + a₀ = 0) ↔ |a₀| < r * |a₁|)  := by
  intro a₀ a₁ r h
  constructor
  · rintro ⟨x, hx, e⟩
    have : a₀ = -(a₁ * x) := by linarith
    rw [this, abs_neg, abs_mul, mul_comm r]
    exact mul_lt_mul_of_pos_left hx (abs_pos.mpr h)
  · intro hl
    refine ⟨-a₀ / a₁, ?_, ?_⟩
    · rw [abs_div, abs_neg, div_lt_iff₀ (abs_pos.mpr h)]
      exact hl
    · field_simp
      ring
end OMAAux_S_mo_261343

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := by exact @OMAAux_S_mo_261343.main_aux
