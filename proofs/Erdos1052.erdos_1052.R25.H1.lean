import OMAReductions.R_Erdos1052_erdos_1052_R25

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R25.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R25.H1
  intro n hn hprod
  have hdvd_iff : ∀ r x : ℕ, 0 < r → (r ∣ 1 + x ↔ x % r = r - 1) := by
    intro r x hr
    have hx := Nat.div_add_mod x r
    have ht := Nat.mod_lt x hr
    generalize x % r = t at hx ht ⊢
    generalize x / r = k at hx
    subst hx
    rw [show 1 + (r * k + t) = r * k + (t + 1) by ring, Nat.dvd_add_right (dvd_mul_right r k)]
    constructor
    · intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    · intro h
      rw [show t + 1 = r by omega]
  have hsum : ∀ r : ℕ, r.Prime → r ≠ 2 →
      n.factorization r = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r := by
    intro r hr hr2
    have h1 := congrArg (fun x => x.factorization r) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finset.sum_apply'] at h1
    rw [h1, Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd
        (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)), zero_add]
  have hself : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ 1 + r ^ n.factorization r := by
    intro r hr hr2 h
    rcases Nat.eq_zero_or_pos (n.factorization r) with h0 | h0
    · rw [h0, pow_zero] at h
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h)
    · have hrr : r ∣ r ^ n.factorization r := dvd_pow_self r h0.ne'
      rw [add_comm] at h
      have h1 := (Nat.dvd_add_right hrr).1 h
      exact hr.one_lt.ne' (Nat.dvd_one.1 h1)
  refine ⟨fun r hr hr2 => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization r) n.primeFactors
      (Nat.factorization_eq_zero_of_not_dvd (hself r hr hr2))]
    exact hsum r hr hr2
  · rw [hsum r hr hr2, Finset.card_eq_sum_ones]
    calc (∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p), 1)
        ≤ ∑ p ∈ n.primeFactors.filter (fun p => r ∣ 1 + p ^ n.factorization p),
            (1 + p ^ n.factorization p).factorization r := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          exact hr.factorization_pos_of_dvd (by positivity) hp.2
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization r :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  · constructor
    · intro hndvd p hp hmod
      have hd : r ∣ 1 + p ^ n.factorization p := (hdvd_iff r _ hr.pos).2 hmod
      have h0 : n.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
      rw [hsum r hr hr2] at h0
      have h3 := Finset.sum_eq_zero_iff.1 h0 p hp
      exact (hr.factorization_pos_of_dvd (by positivity) hd).ne' h3
    · intro hall hrn
      have hpos : 0 < n.factorization r := hr.factorization_pos_of_dvd hn.ne' hrn
      rw [hsum r hr hr2] at hpos
      obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
      apply hall p hp
      rw [← hdvd_iff r _ hr.pos]
      exact Nat.dvd_of_factorization_pos hne
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_erase] at hr
    exact hsum r (Nat.prime_of_mem_primeFactors hr.2) hr.1
