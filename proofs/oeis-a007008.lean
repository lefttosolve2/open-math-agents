import OMAStatements.S_oeis_a007008

open OMA.S_oeis_a007008 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007008.main := by
  rintro (_ | k) hk
  · omega
  simp only [a, a000346, Nat.mul_succ, Nat.succ_sub_one]
  rw [show (2 * k + 2) / 2 = k + 1 by omega,
    Nat.choose_succ_succ', Nat.choose_symm_half, ← two_mul, pow_add 2 (2 * k + 1) 2]
  simp
