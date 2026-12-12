import OMAReductions.R_Erdos1052_erdos_1052_R48_H2_R1

/-! Unitary divisors correspond to subsets of the prime support. -/

open Finset Erdos1052

private theorem block_support (n : ℕ) (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p) ≠ 0 ∧
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    obtain ⟨h, e⟩ := ih (subset_trans (subset_insert _ _) hs)
    have hm := hs (mem_insert_self p s)
    have pp := Nat.prime_of_mem_primeFactors hm
    have he : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hm
    have hz := pow_ne_zero (n.factorization p) pp.ne_zero
    rw [prod_insert hp, Nat.primeFactors_mul hz h, Nat.primeFactors_prime_pow he pp, e]
    exact ⟨mul_ne_zero hz h, by simp⟩

private theorem unitary_product (n : ℕ) (hn : IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = 2 * n := by
  have nz := hn.2.ne'
  let T := insert n (properUnitaryDivisors n)
  have mem (d : ℕ) : d ∈ T ↔ d ∣ n ∧ d.Coprime (n / d) := by
    simp only [T, mem_insert, properUnitaryDivisors, mem_filter, mem_Ico]
    constructor
    · rintro (rfl | h)
      · simp [Nat.div_self hn.2]
      · exact h.2
    · intro h
      have := Nat.pos_of_dvd_of_pos h.1 hn.2
      have := Nat.le_of_dvd hn.2 h.1
      exact or_iff_not_imp_left.mpr fun hne => ⟨⟨by omega, by omega⟩, h⟩
  have ht : ∑ d ∈ T, d = 2 * n := by
    have h : n ∉ properUnitaryDivisors n := by simp [properUnitaryDivisors]
    unfold T
    rw [sum_insert h, hn.1, two_mul]
  rw [prod_add_one, ← ht]
  refine sum_bij' (fun s _ => ∏ p ∈ s, p ^ n.factorization p)
    (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro s hs
    have sub := mem_powerset.mp hs
    obtain ⟨hz, he⟩ := block_support n s sub
    obtain ⟨hz', he'⟩ := block_support n (n.primeFactors \ s) sdiff_subset
    have eq : (∏ p ∈ s, p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors \ s, p ^ n.factorization p) = n := by
      rw [mul_comm, prod_sdiff sub, ← Nat.prod_primeFactors_pow_factorization nz]
    apply (mem _).mpr
    refine ⟨⟨_, eq.symm⟩, ?_⟩
    conv => rhs; lhs; rw [← eq]
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hz),
      ← Nat.disjoint_primeFactors hz hz', he, he']
    exact disjoint_sdiff_self_right
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono ((mem d).mp hd).1 nz)
  · intro s hs
    exact (block_support n s (mem_powerset.mp hs)).2
  · intro d hd
    obtain ⟨hdn, hc⟩ := (mem d).mp hd
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization
      (Nat.pos_of_dvd_of_pos hdn hn.2).ne').symm
    apply prod_congr rfl
    intro p hp
    have e := Nat.factorization_eq_of_coprime_left hc
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    rw [Nat.mul_div_cancel' hdn] at e
    rw [e]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R48_H2_R1.H1 := by
  intro n hn
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hn.2.ne'
  have hu := unitary_product n hn
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at he
    subst m
    have hd := OMA.R_Erdos1052_erdos_1052_R48_H2_R1.support_dvd n hm
    rw [hu] at hd
    have h := (hm.coprime_two_left.pow_left n.primeFactors.card).dvd_of_dvd_mul_right hd
    have hc : n.primeFactors.card ≤ 1 :=
      (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (by simpa using h)
    rcases hc.eq_or_lt with h1 | h0
    · obtain ⟨p, hp⟩ := card_eq_one.mp h1
      have e := Nat.prod_primeFactors_pow_factorization hn.2.ne'
      rw [hp, prod_singleton] at hu e
      have hne : n ≠ 1 := by
        intro h
        simp [h] at hp
      omega
    · have h0' := card_eq_zero.mp (show n.primeFactors.card = 0 by omega)
      rw [h0', prod_empty] at hu
      omega
  refine ⟨a, m, Nat.pos_of_ne_zero ha, hm, he, ?_⟩
  have mz : m ≠ 0 := by rintro rfl; simp at hm
  have hc := hm.coprime_two_left.pow_left a
  have ht : 2 ∉ m.primeFactors := fun h =>
    hm.not_two_dvd_nat (Nat.mem_primeFactors.mp h).2.1
  rw [he, Nat.primeFactors_mul (by positivity) mz,
    Nat.primeFactors_prime_pow ha Nat.prime_two, singleton_union, prod_insert ht] at hu
  rw [he, ← hu]
  have e := Nat.factorization_eq_of_coprime_left (p := 2) hc
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp (by
      rw [Nat.primeFactors_prime_pow ha Nat.prime_two]; simp))
  rw [e, Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.factorization_eq_of_coprime_right hc
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
