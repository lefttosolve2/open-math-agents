import OMAReductions.R_oeis_a160433_R1_H1_R1

/-! A least composite shift exists and is at least the square of the first
prime greater than the factorial index. -/

namespace OMA.R_oeis_a160433_R1_H1_R1

open OMA.S_oeis_a160433

private theorem tail_infinite (n : ℕ) :
    (Set.ofPred fun p => p.Prime ∧ n.factorial + 1 < p).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max B (n.factorial + 1) + 1)
  exact ⟨p, ⟨hp, by omega⟩, by omega⟩

theorem primeAfter_spec (n k : ℕ) :
    (primeAfter n k).Prime ∧ n.factorial + 1 < primeAfter n k :=
  Nat.nth_mem_of_infinite (tail_infinite n) _

/-- Every fixed factorial has arbitrarily late prime translates of composite offsets. -/
theorem exists_composite_shift_above (n B : ℕ) :
    ∃ p > B, p.Prime ∧ n.factorial + 1 < p ∧ ¬ (p - n.factorial).Prime := by
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (n + 1)
  have coprime := (hq.coprime_factorial_of_lt (by omega : n < q)).symm
  obtain ⟨p, hpB, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B (n.factorial + q)) hq.ne_zero coprime
  have hdiv : q ∣ p - n.factorial := Nat.ModEq.dvd' hmod.symm
  exact ⟨p, by omega, hp, by have := hq.two_le; omega,
    Nat.not_prime_of_dvd_of_lt hdiv hq.two_le (by omega)⟩

/-- The minimum defining A160433 is attained at a positive index. -/
theorem a_spec (n : ℕ) :
    1 ≤ a n ∧ ¬ (primeAfter n (a n) - n.factorial).Prime := by
  change a n ∈ {k : ℕ | 1 ≤ k ∧ ¬ (primeAfter n k - n.factorial).Prime}
  unfold a
  apply csInf_mem
  obtain ⟨p, _, hp, hcut, hcomposite⟩ := exists_composite_shift_above n 0
  obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := fun p => p.Prime ∧ n.factorial + 1 < p)
    (a := p) ⟨hp, hcut⟩
  exact ⟨k + 1, by simp, by simpa [primeAfter, hk] using hcomposite⟩

/-- A small prime divisor of a positive offset also divides its factorial translate. -/
theorem lt_prime_dvd_shift {n p q : ℕ} (hp : p.Prime)
    (hcut : n.factorial + 1 < p) (hq : q.Prime) (hdvd : q ∣ p - n.factorial) : n < q := by
  by_contra! hqn
  have hdvdF := hq.dvd_factorial.mpr hqn
  have hdvdP : q ∣ p := by
    simpa [Nat.add_sub_of_le (by omega : n.factorial ≤ p)] using Nat.dvd_add hdvdF hdvd
  have hqp : q < p := (Nat.le_of_dvd (Nat.factorial_pos n) hdvdF).trans_lt (by omega)
  exact Nat.not_prime_of_dvd_of_lt hdvdP hq.two_le hqp hp

private noncomputable def firstLargerPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (Nat.primeCounting n)

theorem firstLargerPrime_spec (n : ℕ) :
    (firstLargerPrime n).Prime ∧ n < firstLargerPrime n ∧
      ∀ p : ℕ, p.Prime → n < p → firstLargerPrime n ≤ p := by
  have inf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine ⟨Nat.nth_mem_of_infinite inf _, Nat.le_nth_count inf (n+1), ?_⟩
  intro p hp hnp
  unfold firstLargerPrime Nat.primeCounting Nat.primeCounting'
  rw [← Nat.nth_count hp]
  exact (Nat.nth_monotone inf) ((Nat.count_monotone (p := Nat.Prime)) (by omega))

/-- The least prime factor of a composite offset is already greater than n. -/
theorem firstLargerPrime_sq_le_shift {n p : ℕ} (hp : p.Prime)
    (hcut : n.factorial + 1 < p) (hc : ¬ (p - n.factorial).Prime) :
    firstLargerPrime n ^ 2 ≤ p - n.factorial := by
  let d := p - n.factorial
  have hd : 2 ≤ d := by dsimp [d]; omega
  have hm : d.minFac.Prime := Nat.minFac_prime (by omega)
  have hlarge : n < d.minFac := lt_prime_dvd_shift hp hcut hm (Nat.minFac_dvd d)
  have lemin := (firstLargerPrime_spec n).2.2 _ hm hlarge
  exact (Nat.pow_le_pow_left lemin 2).trans (Nat.minFac_sq_le_self (by omega) hc)

theorem firstLargerPrime_sq_le_first_shift (n : ℕ) :
    firstLargerPrime n ^ 2 ≤ primeAfter n (a n) - n.factorial :=
  firstLargerPrime_sq_le_shift (primeAfter_spec n (a n)).1
    (primeAfter_spec n (a n)).2 (a_spec n).2

theorem count_primeAfter (n k : ℕ) :
    Nat.primeCounting' (primeAfter n k) = Nat.primeCounting (n.factorial + 1) + (k - 1) := by
  let z := primeAfter n k
  let cutoff := n.factorial + 1
  let primes := (Finset.range z).filter Nat.Prime
  have hcut : cutoff < z := (primeAfter_spec n k).2
  have hprefix :
      (primes.filter fun p => ¬ cutoff < p) = (Finset.range (cutoff + 1)).filter Nat.Prime := by
    ext p
    by_cases hp : p.Prime
    · simp [primes, hp]
      omega
    · simp [primes, hp]
  have hrank : Nat.count (fun p => p.Prime ∧ cutoff < p) z = k - 1 :=
    Nat.count_nth_of_infinite (tail_infinite n) _
  have hsplit := Finset.card_filter_add_card_filter_not (s := primes) (p := fun p => cutoff < p)
  rw [hprefix] at hsplit
  simp only [primes, Finset.filter_filter, ← Nat.count_eq_card_filter_range, hrank] at hsplit
  exact hsplit.symm.trans (Nat.add_comm _ _)

/-- Every prime from just above n!+1 up to the square threshold has a prime offset. -/
theorem primeCounting_lower_bound (n : ℕ) :
    Nat.primeCounting' (n.factorial + firstLargerPrime n ^ 2) + 1 ≤
      Nat.primeCounting (n.factorial + 1) + a n := by
  have hshift := firstLargerPrime_sq_le_first_shift n
  have hcut := (primeAfter_spec n (a n)).2
  have hpos := (a_spec n).1
  have hcount := Nat.monotone_primeCounting'
    (show n.factorial + firstLargerPrime n ^ 2 ≤ primeAfter n (a n) by omega)
  rw [count_primeAfter] at hcount
  omega

end OMA.R_oeis_a160433_R1_H1_R1

/-- The first composite offset cannot precede the square threshold. -/
theorem OMA.solution : OMA.R_oeis_a160433_R1_H1_R1.H1 := by
  intro n
  exact ⟨OMA.R_oeis_a160433_R1_H1_R1.a_spec n,
    OMA.R_oeis_a160433_R1_H1_R1.primeCounting_lower_bound n⟩
