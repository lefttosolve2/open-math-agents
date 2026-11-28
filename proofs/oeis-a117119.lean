import OMAStatements.S_oeis_a117119

-- Problem: A117119: Number of partitions of 2*n into two odd prime powers.
-- Upstream: formal-conjectures statements/oeis-a117119.lean:0 (declaration OMA.S_oeis_a117119.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Disprove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Idea: n = 164 is a counterexample to a(n) > A002375(n). The odd prime powers below 328 that
-- are not prime are 1, 9, 25, 27, 49, 81, 121, 125, 169, 243, 289, and 328 minus each of them
-- (327, 319, 303, 301, 279, 247, 207, 203, 159, 85, 39) has two distinct prime factors. So every
-- partition of 328 into two odd prime powers is a partition into two odd primes, the first filter
-- is a subset of the second, and a(164) <= A002375(164).

namespace H01A117119

open OMA.S_oeis_a117119

theorem oddpp_odd {m : ℕ} (h : IsOddPrimePow m) : Odd m := h.elim (· ▸ odd_one) And.left

theorem nopp (n p q : ℕ) (h : IsOddPrimePow n) (hn : n ≠ 1 := by norm_num) (hp : p.Prime := by norm_num)
    (hq : q.Prime := by norm_num) (hpq : p ≠ q := by norm_num) (h1 : p ∣ n := by norm_num)
    (h2 : q ∣ n := by norm_num) : False := by
  obtain h | ⟨-, h⟩ := h
  · exact hn h
  obtain ⟨r, k, hr, -, rfl⟩ := (isPrimePow_nat_iff _).mp h
  exact hpq (((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow h1)).trans
    ((Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h2)).symm)

theorem L1 (m : ℕ) (hm : m ≤ 328) (h : IsOddPrimePow m) (hnp : ¬ m.Prime) :
    m = 1 ∨ m = 9 ∨ m = 25 ∨ m = 27 ∨ m = 49 ∨ m = 81 ∨ m = 121 ∨ m = 125 ∨ m = 169 ∨
      m = 243 ∨ m = 289 := by
  unfold IsOddPrimePow at h
  rcases h with h | ⟨hodd, hpp⟩
  · exact Or.inl h
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra hk2
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnp
      exact hnp hp
    have hp2 : 2 ≤ p := hp.two_le
    have hp3 : 3 ≤ p := by
      by_contra hp3
      have hp2' : p = 2 := by omega
      subst hp2'
      have o1 := Nat.odd_iff.mp hodd
      have o2 := Nat.even_iff.mp (Nat.even_pow.mpr ⟨even_two, (by omega : k ≠ 0)⟩)
      omega
    have hsq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
    have hp18 : p ≤ 18 := by
      by_contra hp18
      have h19 : 19 * 19 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
      have e : p ^ 2 = p * p := by ring
      omega
    have hk5 : k ≤ 5 := by
      by_contra hk5
      have h1 : 3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp3 k
      have h2 : 729 ≤ 3 ^ k :=
        calc 729 = 3 ^ 6 := by norm_num
          _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    revert hp hm
    interval_cases p <;> interval_cases k <;> norm_num

theorem key (i j : ℕ) (hij : i + j = 328) (hle : i ≤ j) (hi : IsOddPrimePow i)
    (hj : IsOddPrimePow j) : Odd i ∧ i.Prime ∧ Odd j ∧ j.Prime := by
  obtain rfl : j = 328 - i := by omega
  have hpi : i.Prime := by
    by_contra hpi
    rcases L1 i (by omega) hi hpi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      try omega
    exacts [nopp _ 3 109 hj, nopp _ 11 29 hj, nopp _ 3 101 hj, nopp _ 7 43 hj, nopp _ 3 31 hj,
      nopp _ 13 19 hj, nopp _ 3 23 hj, nopp _ 7 29 hj]
  have hpj : (328 - i).Prime := by
    by_contra hpj
    rcases L1 _ (by omega) hj hpj with h | h | h | h | h | h | h | h | h | h | h <;>
      first | omega | (rw [show i = 328 - (328 - i) by omega, h] at hpi; norm_num at hpi)
  exact ⟨oddpp_odd hi, hpi, oddpp_odd hj, hpj⟩

theorem a_le : a 164 ≤ A002375 164 :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨hi.1, key i _ (by omega) (by omega) hi.2.1 hi.2.2⟩

end H01A117119

open OMA.S_oeis_a117119 H01A117119 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a117119.main) := fun H =>
  (H 164 (by norm_num)).2.not_ge a_le
