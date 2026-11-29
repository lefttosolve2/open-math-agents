import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1

private theorem shift_power {t : ℕ} (h : ordCompl[2] (1 + t) = 1) :
    1 + t = 2 ^ (1 + t).factorization 2 := by
  simpa only [h, mul_one] using (Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2).symm

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R1.H1 := by
  intro c hc hpower a S b u ha hsub hS
  constructor
  · intro t ht hodd
    have he := shift_power hodd
    have hm : (mersenne ((1 + t).factorization 2)).Prime := by
      have hmt : mersenne ((1 + t).factorization 2) = t := by
        unfold mersenne
        rw [← he]
        omega
      rw [hmt]
      exact (hS t ht).1
    have hp := Nat.Prime.of_mersenne hm
    exact ⟨hp.two_le, hp, he⟩
  · intro x hx y hy hxy
    have hx' := shift_power (Finset.mem_filter.mp hx).2
    have hy' := shift_power (Finset.mem_filter.mp hy).2
    change (1 + x).factorization 2 = (1 + y).factorization 2 at hxy
    rw [hxy, ← hy'] at hx'
    omega
