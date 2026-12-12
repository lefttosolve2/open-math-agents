import OMAStatements.S_oeis_a053829

-- Original proof by @agchua. Previous shortening by @Alexander39t51. Use digit concatenation at the digit-length threshold. Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a053829.lean (via LTS Wiki)
open OMA.S_oeis_a053829
theorem OMA.solution : type_of% @OMA.S_oeis_a053829.main := by
  intro n _
  have hb : 1 < 8 := by decide
  refine ⟨(Nat.digits 8 (n-1)).length, fun k hk => ?_⟩
  have bound := (Nat.lt_base_pow_length_digits (m := n-1) hb).trans_le
    (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨by omega, ?_⟩
  have h := Nat.digits_append_zeroes_append_digits (n := n-1) (k := r) (m := 1) hb (by decide)
  rw [rowEntry, A173528, a, a, add_comm, ← mul_one (8 ^ _), ← h]
  simp [add_comm]
