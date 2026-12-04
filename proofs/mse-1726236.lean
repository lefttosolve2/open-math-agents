import OMAStatements.S_mse_1726236
import Mathlib

open OMA.S_mse_1726236 in
theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  have hsucc : ∀ m : ℕ, product (m + 1) =
      product m * (if (m + 1).Prime then (1 - 1 / ((m + 1 : ℕ) : ℚ))⁻¹ else 1) := by
    intro m
    unfold product
    rw [Finset.prod_range_succ]
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have h2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      have : 0 < 1 - 1 / (p : ℚ) := by
        rw [sub_pos, div_lt_one (by linarith)]
        linarith
      positivity
    · norm_num
  · intro p hp
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
    rw [hsucc m, if_pos hp, Nat.add_sub_cancel]
    have h2 : (2 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by exact_mod_cast hp.two_le
    have hm : (1 : ℚ) ≤ m := by push_cast at h2; linarith
    push_cast
    have h1 : (m : ℚ) ≠ 0 := by linarith
    have h3 : (m : ℚ) + 1 ≠ 0 := by linarith
    have e : (1 - 1 / ((m : ℚ) + 1))⁻¹ = ((m : ℚ) + 1) / m := by
      rw [inv_eq_iff_eq_inv, inv_div]
      field_simp
      ring
    rw [e, add_sub_cancel_right]
    field_simp
    ring
  · intro n hn hnp
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hsucc m, if_neg hnp, mul_one, Nat.add_sub_cancel]
