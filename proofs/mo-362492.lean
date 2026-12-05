import OMAStatements.S_mo_362492
open OMA.S_mo_362492
namespace OMAAux_S_mo_362492

theorem main_aux : ∀ n : ℕ, Odd n → Nat.Perfect n →
  ∃ k : ℕ, IsLeast (feasibleSizes n) k ∧ 2 ≤ k ∧ k ≤ n.primeFactors.card  := by
  intro n _ hperf
  obtain ⟨hsum, hn0⟩ := hperf
  have hn : n ≠ 0 := hn0.ne'
  have hn1 : n ≠ 1 := by
    intro h
    rw [h] at hsum
    simp at hsum
  have hsig : ∏ p ∈ n.primeFactors, factor n p = 2 * n := by
    have h1 := Nat.sum_divisors hn
    have h2 : ∑ d ∈ n.divisors, d = 2 * n := by
      rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, hsum, two_mul]
    rw [h2] at h1
    exact h1.symm
  have hrad : radical n ∣ n := Nat.prod_primeFactors_dvd n
  have hfull : n.primeFactors.card ∈ feasibleSizes n :=
    ⟨n.primeFactors, Finset.Subset.refl _, rfl, by rw [hsig]; exact dvd_mul_of_dvd_right hrad 2⟩
  classical
  have hex : ∃ k, k ∈ feasibleSizes n := ⟨_, hfull⟩
  have hpf : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rcases Nat.primeFactors_eq_empty.mp h with h | h
    · exact hn h
    · exact hn1 h
  have hrad_dvd : ∀ p ∈ n.primeFactors, p ∣ radical n := fun p hp => Finset.dvd_prod_of_mem _ hp
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩, ?_, Nat.find_min' hex hfull⟩
  obtain ⟨S, hS, hcard, hdvd⟩ := Nat.find_spec hex
  rcases Nat.lt_or_ge (Nat.find hex) 2 with h2 | h2
  swap
  · exact h2
  exfalso
  rcases Nat.lt_or_ge (Nat.find hex) 1 with h1 | h1
  · have : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this, Finset.prod_empty, Nat.dvd_one] at hdvd
    obtain ⟨p, hp⟩ := hpf
    have h3 := hrad_dvd p hp
    rw [hdvd, Nat.dvd_one] at h3
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' h3
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    have hpm : p ∈ n.primeFactors := hS (by rw [hp]; exact Finset.mem_singleton_self p)
    rw [hp, Finset.prod_singleton] at hdvd
    have h3 : p ∣ factor n p := (hrad_dvd p hpm).trans hdvd
    unfold factor at h3
    rw [Finset.sum_range_succ', pow_zero] at h3
    have h4 : p ∣ ∑ i ∈ Finset.range (n.factorization p), p ^ (i+1) :=
      Finset.dvd_sum (fun i _ => dvd_pow_self p (Nat.succ_ne_zero i))
    have h5 := (Nat.dvd_add_right h4).mp h3
    rw [Nat.dvd_one] at h5
    exact (Nat.prime_of_mem_primeFactors hpm).one_lt.ne' h5
end OMAAux_S_mo_362492

theorem OMA.solution : type_of% @OMA.S_mo_362492.main := by exact @OMAAux_S_mo_362492.main_aux
