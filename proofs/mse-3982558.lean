import OMAStatements.S_mse_3982558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3982558.main := by
  intro x y a b ha hb
  have hab : 0 < a + b := by linarith
  rw [le_div_iff₀ hab, div_le_iff₀ hab]
  constructor
  · intro h
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h hb.le, mul_le_mul_of_nonneg_left h ha.le]
  · rintro ⟨h1, h2⟩
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_left hc hb]
