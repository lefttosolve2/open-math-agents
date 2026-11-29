import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R1.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R3.H1 := by
  intro p k n hp hkn
  have hne : ∀ m : ℕ, m ≤ n → n.descFactorial m ≠ 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      rw [Nat.descFactorial_succ]
      exact mul_ne_zero (by omega) (ih (by omega))
  have hsum : ∀ m : ℕ, m ≤ n →
      (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro h
      rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
        Nat.factorization_mul (by omega) (hne m (by omega)),
        Finsupp.coe_add, Pi.add_apply, Nat.add_comm]
  have e : (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p =
      (n.descFactorial (k + 1)).factorization p := by
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hkn).ne',
      Finsupp.coe_add, Pi.add_apply]
  rw [e, hsum (k + 1) hkn]
  have e2 : ∀ m : ℕ, m.factorization p = padicValNat p m := fun m => Nat.factorization_def m hp
  simp only [e2]
