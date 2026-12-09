import OMAReductions.R_oeis_a087319_R1
import Mathlib

namespace A087319H1

theorem five_le (A B N : ℕ) (h2A : 2 < A) (hAB : A < B) (hBN : B < N)
    (d2 : 2 ∣ N) (dA : A ∣ N) (dB : B ∣ N) : 5 ≤ (Nat.divisors N).card := by
  have hN : N ≠ 0 := by omega
  have hsub : ({1, 2, A, B, N} : Finset ℕ) ⊆ Nat.divisors N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Nat.mem_divisors]
    rcases hx with h | h | h | h | h <;> subst h
    · exact ⟨one_dvd _, hN⟩
    · exact ⟨d2, hN⟩
    · exact ⟨dA, hN⟩
    · exact ⟨dB, hN⟩
    · exact ⟨dvd_refl _, hN⟩
  have hc : ({1, 2, A, B, N} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp <;> omega
  calc 5 = ({1, 2, A, B, N} : Finset ℕ).card := hc.symm
    _ ≤ (Nat.divisors N).card := Finset.card_le_card hsub

theorem case27 (k : ℕ) : (Nat.divisors (27 ^ k + 1)).card ≠ (Nat.divisors 27).card := by
  have t27 : (Nat.divisors 27).card = 4 := by decide
  rw [t27]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    decide
  · obtain ⟨s, hs⟩ : Odd (3 ^ k) := Odd.pow (by decide)
    have h3 : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have hs1 : 1 ≤ s := by omega
    have e : 27 ^ k + 1 = (2 * s + 2) * (4 * s ^ 2 + 2 * s + 1) := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, mul_comm 3 k, pow_mul, hs]
      ring
    rw [e]
    intro h
    have h5 := five_le (2 * s + 2) (2 * (4 * s ^ 2 + 2 * s + 1))
      ((2 * s + 2) * (4 * s ^ 2 + 2 * s + 1)) (by omega) (by nlinarith) (by nlinarith)
      ⟨(s + 1) * (4 * s ^ 2 + 2 * s + 1), by ring⟩ (dvd_mul_right _ _)
      ⟨s + 1, by ring⟩
    omega

theorem sq_of_card_three (M : ℕ) (hM : M ≠ 0) (h : (Nat.divisors M).card = 3) :
    ∃ r, M = r ^ 2 := by
  rw [Nat.card_divisors hM] at h
  have he : ∀ p ∈ M.primeFactors, M.factorization p = 2 := by
    intro p hp
    have hd : M.factorization p + 1 ∣ 3 := by
      rw [← h]
      exact Finset.dvd_prod_of_mem _ hp
    have hpos : M.factorization p ≠ 0 := by
      rw [← Nat.support_factorization] at hp
      exact Finsupp.mem_support_iff.mp hp
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h1 <;> omega
  refine ⟨∏ p ∈ M.primeFactors, p, ?_⟩
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hM]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun p hp => by rw [he p hp])

theorem case45 (k : ℕ) : (Nat.divisors (45 ^ k + 1)).card ≠ (Nat.divisors 45).card := by
  have t45 : (Nat.divisors 45).card = 6 := by decide
  rw [t45]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    decide
  · have m4 : 45 ^ k % 4 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have d3 : 3 ∣ 45 ^ k := dvd_pow (by norm_num) (by omega)
    obtain ⟨v, hv⟩ := d3
    obtain ⟨u, hu⟩ : ∃ u, 45 ^ k = 4 * u + 1 := ⟨45 ^ k / 4, by omega⟩
    have e : 45 ^ k + 1 = 2 * (2 * u + 1) := by omega
    rw [e]
    intro h
    have hcop : Nat.Coprime 2 (2 * u + 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hm := (ArithmeticFunction.isMultiplicative_sigma (k := 0)).map_mul_of_coprime hcop
    simp only [ArithmeticFunction.sigma_zero_apply] at hm
    have t2 : (Nat.divisors 2).card = 2 := by decide
    rw [hm, t2] at h
    obtain ⟨r, hr⟩ := sq_of_card_three (2 * u + 1) (by omega) (by omega)
    have hmod : (2 * u + 1) % 3 = 2 := by omega
    rw [hr] at hmod
    have hp : r ^ 2 % 3 = (r % 3) ^ 2 % 3 := Nat.pow_mod r 2 3
    have hq : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases hh : r % 3 <;> norm_num at hp <;> omega

end A087319H1

theorem OMA.solution : OMA.R_oeis_a087319_R1.H1 := by
  intro n hn k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  unfold OMA.S_oeis_a087319.tau
  rcases hn with h | h <;> subst h
  · exact A087319H1.case27 k
  · exact A087319H1.case45 k
