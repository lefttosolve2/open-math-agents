import OMAReductions.R_Erdos7_erdos_7_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos7_erdos_7_R2_H1_R1.H1 := by
  have hc : 0 < ((Nat.divisors 3).erase 1).card :=
    Finset.card_pos.mpr ⟨3, by simp [Finset.mem_erase, Nat.mem_divisors]⟩
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  refine ⟨3, 5, 7, 0, 0, p5, p7, by norm_num, by norm_num, by norm_num, ⟨1, by norm_num⟩,
    (Nat.coprime_primes p5 p3).mpr (by norm_num),
    (Nat.coprime_primes p7 p3).mpr (by norm_num), ?_, ?_⟩
  · rw [Nat.mul_zero]; exact hc
  · rw [Nat.mul_zero]; exact hc
