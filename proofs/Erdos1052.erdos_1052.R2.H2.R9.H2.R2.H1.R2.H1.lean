import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2

/-! Exclude divisors of powers of two plus one using an odd Mersenne exponent. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R2_H1_R2.H1 := by
  intro p hp hr hc a hd
  let k := (1+p).factorization 2
  have hk : 2^k = 1+p := by
    simpa [k, hc] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have hodd : Odd k := by
    rcases Nat.even_or_odd k with he | ho
    · have h3 : (2 : ZMod 3)^k = 1 + (p : ZMod 3) := by
        simpa using congrArg (fun n : ℕ => (n : ZMod 3)) hk
      have hp3 : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod p 3, hr]; rfl
      rw [show (2 : ZMod 3) = -1 by decide, he.neg_one_pow, hp3] at h3
      exact False.elim ((by decide : (1 : ZMod 3) ≠ 1+1) h3)
    · exact ho
  have hperiod : (2 : ZMod p)^k = 1 := by
    have h : (2 : ZMod p)^k = 1 + (p : ZMod p) := by
      simpa using congrArg (fun n : ℕ => (n : ZMod p)) hk
    simpa using h
  have hneg : (2 : ZMod p)^a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) p).2 hd
  have heq : (-1 : ZMod p) = 1 := calc
    _ = ((2 : ZMod p)^a)^k := by rw [hneg, hodd.neg_one_pow]
    _ = ((2 : ZMod p)^k)^a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = 1 := by rw [hperiod, one_pow]
  have hz : (2 : ZMod p) = 0 := by
    calc
      (2 : ZMod p) = 1 + 1 := by ring
      _ = -1 + 1 := by rw [heq]
      _ = 0 := neg_add_cancel _
  have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).1 hz)
  have := hp.two_le
  omega
