import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1.H1 states the same proposition as OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R2.H1,
-- solved in proofs/Erdos1052.erdos_1052.R4.H2.R2.H2.R1.H2.R1.H2.R2.H1.lean (LTS 8df6f28). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/proofs/Erdos1052.erdos_1052.R4.H2.R2.H2.R1.H2.R1.H2.R2.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p e hp he hd
  have hf : Nat.Prime 5 := by decide
  letI : Fact (Nat.Prime 5) := ⟨hf⟩
  have hnd : ¬ 5 ∣ p := by
    intro h
    have := dvd_pow h he.ne'
    omega
  have hmod : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have h := Nat.mod_lt p (by decide : 0 < 5)
    have hne : p % 5 ≠ 0 := fun hz => hnd (Nat.dvd_of_mod_eq_zero hz)
    interval_cases p % 5 <;> norm_num at *
  have hx : 1 < p ^ 4 := one_lt_pow₀ hp.one_lt (by decide)
  have hbase : 5 ∣ p ^ 4 - 1 := by omega
  have hlt : 1 < (p ^ 4) ^ e := one_lt_pow₀ hx he.ne'
  have hdiv : 1 + p ^ e ∣ (p ^ 4) ^ e - 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    have hpos : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
    let x := p ^ e
    change 1 + x ∣ x ^ 4 - 1
    refine ⟨(x - 1) * (x ^ 2 + 1), ?_⟩
    have h : x - 1 + 1 = x := Nat.sub_add_cancel hpos
    have hprod : x ^ 4 = (1 + x) * ((x - 1) * (x ^ 2 + 1)) + 1 := by
      nlinarith only [congrArg (fun t : ℕ => t * ((1 + x) * (x ^ 2 + 1))) h]
    omega
  have hle := (Nat.factorization_le_iff_dvd (by positivity : 1 + p ^ e ≠ 0)
    (Nat.sub_ne_zero_of_lt hlt)).mpr hdiv 5
  simp only [Nat.factorization_def _ hf] at hle ⊢
  have hl := padicValNat.pow_sub_pow (by decide : Odd 5) hx hbase
    (show ¬ 5 ∣ p ^ 4 by omega) he.ne'
  simpa only [one_pow] using hle.trans_eq (by simpa only [one_pow] using hl)
