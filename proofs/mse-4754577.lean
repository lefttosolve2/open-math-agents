import OMAStatements.S_mse_4754577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4754577.main := by
  intro x y hx hD hy
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (1 + x) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt (1 + 2 * x) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt x := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hc] at hD hy
  have ha2 : a ^ 2 = 1 + x := by
    rw [ha]
    exact Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = 1 + 2 * x := by
    rw [hb]
    exact Real.sq_sqrt (by linarith)
  have hc2 : c ^ 2 = x := by
    rw [hc]
    exact Real.sq_sqrt hx
  have e1 : y * (a - b + c) = a + b + c := by
    rw [hy]
    exact div_mul_cancel₀ _ hD
  have e2 : (y - 1) * (a - b + c) = 2 * b := by linear_combination e1
  have e3 : (a + b + c) * (a - b + c) = 2 * a * c := by linear_combination ha2 + hc2 - hb2
  have key : 4 * y ^ 2 * (1 + 2 * x) ^ 2 * (a - b + c) ^ 4 = (y - 1) ^ 4 * x * (x + 1) * (a - b + c) ^ 4 := by
    calc 4 * y ^ 2 * (1 + 2 * x) ^ 2 * (a - b + c) ^ 4 = 4 * (y * (a - b + c) * (a - b + c)) ^ 2 * (1 + 2 * x) ^ 2 := by ring
      _ = 4 * (2 * a * c) ^ 2 * (1 + 2 * x) ^ 2 := by rw [e1, e3]
      _ = 16 * a ^ 2 * c ^ 2 * (1 + 2 * x) ^ 2 := by ring
      _ = 16 * (1 + x) * x * (b ^ 2) ^ 2 := by rw [ha2, hc2, hb2]
      _ = ((y - 1) * (a - b + c)) ^ 4 * x * (x + 1) := by rw [e2]; ring
      _ = (y - 1) ^ 4 * x * (x + 1) * (a - b + c) ^ 4 := by ring
  exact mul_right_cancel₀ (pow_ne_zero 4 hD) key
