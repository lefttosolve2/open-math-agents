import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R4.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ p m : ℕ, p.Prime → m.centralBinom.factorization p ≤     ((Finset.Icc 1 (Nat.log p (2 * m))).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R1.H1
  intro p m hp
  have hf := Nat.factorization_choose' (p := p) (n := m) (k := m) (b := Nat.log p (m + m) + 1) hp (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf]
  apply le_of_eq
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega
