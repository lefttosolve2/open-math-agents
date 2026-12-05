import OMAStatements.S_mse_1067059
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1067059.main := by
  have key : ∀ k : ℕ, 0 < k → (2 ^ (4 * k) - 1) % 10 = 5 := by
    intro k hk
    have h6 : 2 ^ (4 * k) % 10 = 6 := by
      induction k with
      | zero => omega
      | succ j ih =>
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · norm_num
        · have h := ih hj
          have e : 2 ^ (4 * (j + 1)) = 2 ^ (4 * j) * 16 := by ring
          rw [e]
          generalize 2 ^ (4 * j) = t at h ⊢
          omega
    have hpos : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
    generalize 2 ^ (4 * k) = t at h6 hpos ⊢
    omega
  have h := key 30496323 (by norm_num)
  rwa [show 4 * 30496323 = 121985292 by norm_num] at h
