import OMAStatements.S_mse_520194
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_520194.main := by
  intro a k ha hk
  have claim : ∀ j : ℕ, (2 : ℤ) ^ (j + 3) ∣ a ^ (2 ^ (j + 1)) - 1 := by
    intro j
    induction j with
    | zero =>
      obtain ⟨m, rfl⟩ := ha
      obtain ⟨t, ht⟩ := Int.even_mul_succ_self m
      refine ⟨t, ?_⟩
      norm_num
      linear_combination 4 * ht
    | succ j ih =>
      obtain ⟨s, hs⟩ := ha.pow (n := 2 ^ (j + 1))
      have h2 : (2 : ℤ) ∣ a ^ 2 ^ (j + 1) + 1 := ⟨s + 1, by rw [hs]; ring⟩
      have e : a ^ 2 ^ (j + 1 + 1) - 1 = (a ^ 2 ^ (j + 1) - 1) * (a ^ 2 ^ (j + 1) + 1) := by
        rw [pow_succ 2 (j + 1), pow_mul]
        ring
      rw [e, show j + 1 + 3 = (j + 3) + 1 by ring, pow_succ]
      exact mul_dvd_mul ih h2
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  rw [show j + 3 - 2 = j + 1 by omega]
  exact claim j
