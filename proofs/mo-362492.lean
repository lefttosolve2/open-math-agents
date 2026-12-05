import OMAStatements.S_mo_362492
import Mathlib

open OMA.S_mo_362492 in
theorem OMA.prod_factor_eq (n : ℕ) (h : n ≠ 0) :
    ∏ p ∈ n.primeFactors, factor n p = ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    ArithmeticFunction.isMultiplicative_sigma h,
    Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.sigma_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  simp [factor]

open OMA.S_mo_362492 in
theorem OMA.not_dvd_factor (n q : ℕ) (hq : q.Prime) : ¬ q ∣ factor n q := by
  intro h
  unfold factor at h
  rw [Finset.sum_range_succ'] at h
  have h2 : q ∣ ∑ i ∈ Finset.range (n.factorization q), q ^ (i + 1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self q (Nat.succ_ne_zero i)
  have h3 : q ∣ q ^ 0 := (Nat.dvd_add_right h2).mp h
  simp at h3
  exact hq.one_lt.ne' h3

open OMA.S_mo_362492 in
theorem OMA.solution : type_of% @OMA.S_mo_362492.main := by
  intro n _ hp
  have hn0 : n ≠ 0 := hp.2.ne'
  have hn1 : n ≠ 1 := by
    rintro rfl
    have := hp.1
    simp at this
  have hne : (n.primeFactors).Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  have hrad : radical n ∣ n := Nat.prod_primeFactors_dvd n
  have hfeas : n.primeFactors.card ∈ feasibleSizes n := by
    refine ⟨n.primeFactors, subset_rfl, rfl, ?_⟩
    rw [OMA.prod_factor_eq n hn0, ArithmeticFunction.sigma_one_apply,
      (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp]
    exact hrad.trans (dvd_mul_left n 2)
  have hlow : ∀ m ∈ feasibleSizes n, 2 ≤ m := by
    rintro m ⟨S, hS, rfl, hdvd⟩
    by_contra hlt
    rw [not_le] at hlt
    interval_cases hc : S.card
    · rw [Finset.card_eq_zero] at hc
      subst hc
      obtain ⟨p, hpm⟩ := hne
      have : p ∣ radical n := Finset.dvd_prod_of_mem _ hpm
      have h1 : p ∣ 1 := this.trans (by simpa using hdvd)
      exact (Nat.prime_of_mem_primeFactors hpm).one_lt.ne' (Nat.dvd_one.mp h1)
    · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hc
      have hqm : q ∈ n.primeFactors := hS (Finset.mem_singleton_self q)
      have : q ∣ radical n := Finset.dvd_prod_of_mem _ hqm
      have h1 : q ∣ factor n q := this.trans (by simpa using hdvd)
      exact OMA.not_dvd_factor n q (Nat.prime_of_mem_primeFactors hqm) h1
  have hmem : sInf (feasibleSizes n) ∈ feasibleSizes n := Nat.sInf_mem ⟨_, hfeas⟩
  refine ⟨sInf (feasibleSizes n), ⟨hmem, fun m hm => Nat.sInf_le hm⟩, hlow _ hmem,
    Nat.sInf_le hfeas⟩
