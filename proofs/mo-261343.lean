import OMAStatements.S_mo_261343

namespace OMA.P_mo_261343
open OMA.S_mo_261343

theorem solution : ∀ (a₀ a₁ r : ℝ), a₁ ≠ 0 →
    ((∃ x : ℝ, |x| < r ∧ a₁*x + a₀ = 0) ↔ |a₀| < r * |a₁|) := by
  intro a₀ a₁ r ha₁
  have hpos : 0 < |a₁| := abs_pos.mpr ha₁
  constructor
  · rintro ⟨x, hx, hEq⟩
    have ha₀ : a₀ = -(a₁ * x) := by linarith
    rw [ha₀, abs_neg, abs_mul, mul_comm |a₁| |x|]
    exact mul_lt_mul_of_pos_right hx hpos
  · intro hlt
    refine ⟨-a₀ / a₁, ?_, by field_simp [ha₁]; ring⟩
    rw [abs_div, abs_neg, div_lt_iff₀ hpos]
    exact hlt

end OMA.P_mo_261343

theorem OMA.solution : type_of% @OMA.S_mo_261343.main := OMA.P_mo_261343.solution
