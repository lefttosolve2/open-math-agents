import OMAStatements.S_mse_878731
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_878731.main := by
  intro n
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    obtain ⟨h1, h2⟩ := hc
    have h0 : 1 ≤ n := Nat.pos_of_ne_zero h1
    interval_cases n <;> norm_num at h
  · rintro (rfl | h)
    · norm_num
    · induction n, h using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have h3 : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by nlinarith
        calc (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := h3
          _ ≤ 2 * 2 ^ m := by linarith
          _ = 2 ^ (m + 1) := by ring
