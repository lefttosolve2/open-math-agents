import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1

private lemma geom_div_eq_sum (a b : ℕ) (ha : 2 ≤ a) :
    (a ^ b - 1) / (a - 1) = ∑ i ∈ Finset.range b, a ^ i := by
  have hmul : (∑ i ∈ Finset.range b, a ^ i) * (a - 1) = a ^ b - 1 := by
    induction b with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ a ^ k := Nat.one_le_pow k a (by omega)
      have h2 : a ^ k * (a - 1) = a ^ (k + 1) - a ^ k := by
        rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
      rw [h2]
      have h3 : a ^ k ≤ a ^ (k + 1) := by
        rw [pow_succ]
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

theorem OMA.solution : OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H1 := by
  intro h p q hp hq hpq hmod hcong hprime
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    by_contra hlt
    have hp_eq : p = 2 := by omega
    subst hp_eq
    have hq_ne2 : q ≠ 2 := by omega
    have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
    obtain ⟨k, hk⟩ := hq_odd
    have : q % 2 = 1 := by omega
    exact hmod this
  have hqp : (q ^ p - 1) / (q - 1) = ∑ i ∈ Finset.range p, q ^ i :=
    geom_div_eq_sum q p hq.two_le
  have hpq' : (p ^ q - 1) / (p - 1) = ∑ j ∈ Finset.range q, p ^ j :=
    geom_div_eq_sum p q hp.two_le
  rw [hqp] at hprime ⊢
  rw [hpq']
  exact h p q hp3 hp hq hpq hmod hcong hprime
