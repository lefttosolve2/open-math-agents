import OMAReductions.R_oeis_a351228_R1

open OMA.S_oeis_a351228

theorem ad_eq (n : ℕ) :
    ad n = ∑ p ∈ n.primeFactorsList.toFinset, n.primeFactorsList.count p * (n / p) := by
  unfold ad Nat.primeFactors
  simp_rw [Nat.primeFactorsList_count_eq]

set_option maxHeartbeats 40000000 in
theorem OMA.solution : OMA.R_oeis_a351228_R1.H1 := by
  intro k hk
  interval_cases k <;> rw [ad_eq] <;> simp [Nat.primeFactorsList_ofNat, A276086, pe, Nat.nth_prime_zero_eq_two,
    Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven]
