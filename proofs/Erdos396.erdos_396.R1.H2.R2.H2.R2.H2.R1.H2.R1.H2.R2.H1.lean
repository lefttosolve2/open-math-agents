import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ p v u : ℕ, p.Prime →     (p ^ v * u).centralBinom.factorization p =       ((Finset.Icc 1 (Nat.log p (2 * u))).filter         (fun j => p ^ j ≤ 2 * (u % p ^ j))).card

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H1
  intro p v u hp
  have step : ∀ q : ℕ, (p * q).centralBinom.factorization p = q.centralBinom.factorization p := by
    intro q
    have key : ∀ n : ℕ, (Nat.centralBinom n).factorization p + 2 * (n.factorial).factorization p
        = ((2 * n).factorial).factorization p := by
      intro n
      have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
      rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
      rw [← h, Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)) (Nat.factorial_ne_zero n),
        Nat.factorization_mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)]
      simp only [Finsupp.coe_add, Pi.add_apply]
      ring
    have a := key (p * q)
    have b := key q
    have c : ((2 * (p * q)).factorial).factorization p = ((2 * q).factorial).factorization p + 2 * q := by
      rw [show 2 * (p * q) = p * (2 * q) by ring]
      exact Nat.factorization_factorial_mul hp
    have d : ((p * q).factorial).factorization p = (q.factorial).factorization p + q :=
      Nat.factorization_factorial_mul hp
    omega
  have hv : (p ^ v * u).centralBinom.factorization p = u.centralBinom.factorization p := by
    induction v with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_comm (p ^ k) p, mul_assoc, step, ih]
  rw [hv]
  have hf := Nat.factorization_choose' (p := p) (n := u) (k := u) (b := Nat.log p (u + u) + 1) hp (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hf]
  congr 1
  ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega
