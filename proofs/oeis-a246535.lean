import OMAStatements.S_oeis_a246535
import Mathlib

open OMA.S_oeis_a246535 in

theorem OMA.solution : type_of% @OMA.S_oeis_a246535.main := by
  have key : ∀ n m : ℕ, 0 < n →
      (Good n m ↔ ∀ b : ℕ, 2 ≤ b → b ^ n ≤ m → distinct b m ≤ n) := by
    intro n m hn
    constructor
    · intro h b hb _; exact h b hb
    · intro h b hb
      by_cases hc : b ^ n ≤ m
      · exact h b hb hc
      · push Not at hc
        have : (Nat.digits b m).length ≤ n :=
          (Nat.digits_length_le_iff hb m).2 hc
        exact le_trans (List.toFinset_card_le _) this
  refine ⟨key, ?_, ?_, ?_, ?_⟩
  · rw [key 6 _ (by norm_num)]
    intro b hb hbm
    have : b ≤ 37 := by
      by_contra h
      push Not at h
      have : 38 ^ 6 ≤ b ^ 6 := Nat.pow_le_pow_left h 6
      omega
    interval_cases b <;> simp [distinct]
  · intro h
    have := h 8 (by norm_num)
    revert this
    simp [distinct]
  · simp [distinct]
  · simp [distinct]

