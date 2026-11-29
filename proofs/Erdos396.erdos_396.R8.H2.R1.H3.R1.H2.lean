import OMAReductions.R_Erdos396_erdos_396_R8_H2_R1_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R8_H2_R1_H3_R1.H2 := by
  intro n p hp
  dsimp only
  rw [two_mul]
  have hbig := Nat.lt_succ_of_le (Nat.log_le_self p (n + n))
  have hsmall : Nat.log p n < (n + n).succ := by
    have := Nat.log_le_self p n
    omega
  have hc := Nat.multiplicity_choose_aux (n := n + n) (k := n)
    (b := (n + n).succ) hp (by omega)
  simp only [Nat.add_sub_cancel_left] at hc
  rw [← Nat.factorization_factorial hp hbig, ← Nat.factorization_factorial hp hsmall] at hc
  have hi : Finset.Ico 1 (n + n).succ = Finset.Icc 1 (n + n) := by
    ext a
    simp only [Finset.mem_Ico, Finset.mem_Icc, Nat.lt_succ_iff]
  rw [hi] at hc
  have hm := congrArg (fun x : ℕ => (p - 1) * x) hc
  simp only [Nat.mul_add, Nat.sub_one_mul_factorization_factorial hp] at hm
  have := Nat.digit_sum_le p n
  have := Nat.digit_sum_le p (n + n)
  simp only [two_mul] at *
  omega
