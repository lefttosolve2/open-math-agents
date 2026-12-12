import OMAStatements.S_oeis_a037301

-- The parity obstruction is from the upstream proof
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a037301.lean
-- On the whole interval the binary digit sum would have to alternate in parity.
open OMA.S_oeis_a037301

theorem OMA.solution : type_of% @OMA.S_oeis_a037301.main := by
  refine ⟨fun n h => ?_, by unfold equalDigitSums; decide⟩
  have P (m : ℕ) (l : n ≤ m) (u : m < n+5) :
      m % 2 = (Nat.digits 2 m).sum % 2 := by
    have e := h (m-n) (by omega)
    unfold equalDigitSums at e
    rw [Nat.add_sub_of_le l] at e
    rw [e]
    exact Nat.modEq_digits_sum 2 3 (by decide) m
  have d (k : ℕ) : (Nat.digits 2 (2*k)).sum = (Nat.digits 2 k).sum := by
    cases k with
    | zero => rfl
    | succ k => rw [Nat.digits_base_mul (b := 2) (by decide) (Nat.succ_pos k), List.sum_cons, Nat.zero_add]
  have o (k : ℕ) := Nat.digits_add 2 (by decide) 1 k (by decide) (.inl one_ne_zero)
  let k := (n+2)/4
  have a := P (1+2*(2*k)) (by omega) (by omega)
  have b := P (2*(1+2*k)) (by omega) (by omega)
  rw [o, List.sum_cons, d] at a
  rw [d, o, List.sum_cons] at b
  omega
