import OMAStatements.S_oeis_a004125

-- Adapted from the divisor correction in the upstream proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a004125.lean

open OMA.S_oeis_a004125 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a004125.main := by
  rintro (_ | m) h
  · omega
  have e : ∑ k ∈ Icc 1 (m + 1), ((m + 1) % k + if k ∣ m + 1 then k else 0) =
      ∑ k ∈ Icc 1 (m + 1), (m % k + 1) :=
    sum_congr rfl fun k _ => by
      have := Nat.mod_add_div m k
      have g := Nat.mod_add_div (m + 1) k
      rw [Nat.succ_div, mul_add, mul_ite, mul_one, mul_zero] at g
      omega
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter,
    sum_Icc_succ_top (Nat.succ_pos m) (m % ·), Nat.mod_succ] at e
  simp [Nat.card_Icc] at e
  change a (m + 1) + σ (m + 1) = a m + m + (m + 1) at e
  rw [Nat.add_sub_cancel]
  omega
