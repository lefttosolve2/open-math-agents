import OMAStatements.S_mse_3821185
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3821185.main := by
  intro a x y hx hy
  have key : ∀ z : ℤ, z ^ 4 + 7 * z ^ 3 + (a + 2) * z ^ 2 - 11 * z + a = 0 →
      (z = 0 ∧ a = 0) ∨ (z = 18 ∧ a = -450) ∨ (z = -2 ∧ a = 2) := by
    intro z hz
    have e : (z ^ 2 + 1) * (z ^ 2 + 7 * z + a + 1) = 18 * z + 1 := by linear_combination hz
    generalize hk : z ^ 2 + 7 * z + a + 1 = k at e
    have hpos : (0 : ℤ) ≤ z ^ 2 + 1 := by positivity
    have hb : -17 ≤ z ∧ z ≤ 18 := by
      rcases le_or_gt 1 k with h | h
      · have := mul_le_mul_of_nonneg_left h hpos
        constructor <;> nlinarith
      · have h' : k ≤ -1 := by
          rcases lt_trichotomy k 0 with h0 | h0 | h0
          · omega
          · rw [h0, mul_zero] at e
            omega
          · omega
        have := mul_le_mul_of_nonneg_left h' hpos
        constructor <;> nlinarith
    obtain ⟨h1, h2⟩ := hb
    interval_cases z <;> norm_num at e hk ⊢ <;> omega
  rcases key x hx with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨rfl, ha⟩ <;>
    rcases key y hy with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> omega
