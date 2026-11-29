import OMAStatements.S_mse_1726236
import Mathlib

open OMA.S_mse_1726236 in
theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have step : ∀ n : ℕ, 0 < n →
      product n = product (n - 1) * (if n.Prime then (1 - 1 / (n : ℚ))⁻¹ else 1) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [product, Nat.add_sub_cancel]
    rw [Finset.prod_range_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      have h3 : (1 : ℚ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      apply inv_pos.2
      linarith
    · exact one_pos
  · intro p hp
    rw [step p hp.pos, if_pos hp]
    have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have e : (1 - 1 / (p : ℚ))⁻¹ = p / (p - 1) := by
      field_simp
    rw [e]
    field_simp
    ring
  · intro n hn hnp
    rw [step n hn, if_neg hnp, mul_one]
