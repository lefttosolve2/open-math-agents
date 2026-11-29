import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R1.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ p q : ℕ, p.Prime →     (p * q).centralBinom.factorization p = q.centralBinom.factorization p

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1.H1
  intro p q hp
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
