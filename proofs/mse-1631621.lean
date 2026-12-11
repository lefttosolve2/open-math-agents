import OMAStatements.S_mse_1631621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1631621.main := by
  intro M
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M < m ∧ 0 < m := ⟨⌈M⌉₊ + 1, by
    have := Nat.le_ceil M
    push_cast
    constructor <;> [linarith; omega]⟩
  obtain ⟨hMm, hm0⟩ := hm
  refine ⟨m ^ 2, ?_⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have key := Finset.card_nsmul_le_sum (Finset.range (m ^ 2)) (fun k : ℕ => (1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) (1 / (m : ℝ)) (by
    intro k hk
    rw [Finset.mem_range] at hk
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
    have hk' : (k : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by exact_mod_cast hk
    calc Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt hk'
      _ = m := Real.sqrt_sq hmpos.le)
  rw [Finset.card_range, nsmul_eq_mul] at key
  have e : ((m ^ 2 : ℕ) : ℝ) * (1 / (m : ℝ)) = m := by
    push_cast
    field_simp
  linarith
