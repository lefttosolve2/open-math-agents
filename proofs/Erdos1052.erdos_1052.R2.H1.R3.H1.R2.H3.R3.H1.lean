import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R3

/-!
# Two-adic balance for unitary perfect numbers

Taking the valuation at 2 in the unitary divisor product separates the odd primes with
exponent one from those with higher exponent. For odd `e`, the divisor `1 + q` of
`1 + q ^ e` supplies a second factor of 2 when `q ≡ 3` modulo 4.

Contributed by @yuka30240.
-/

private theorem valuation_of_odd_shift {m : ℕ} (hm : Odd m) :
    1 ≤ (1 + m).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by omega)
    (even_iff_two_dvd.mp (odd_one.add_odd hm))

private theorem valuation_of_odd_power_shift {q e : ℕ} (hq : q % 4 = 3) (he : Odd e) :
    2 ≤ (1 + q ^ e).factorization 2 := by
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp
  have hfour : 4 ∣ 1 + q := by omega
  have hshift : 1 + q ∣ 1 + q ^ e := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow 1 q
  exact hfour.trans hshift

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R3.H1 := by
  intro n hn
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  change 4 ≤ S.card → _
  intro hcard
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have hbalance : n.factorization 2 + 1 =
      (∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ S, (1 + p).factorization 2) := by
    calc
      n.factorization 2 + 1 = (2 * n).factorization 2 := by
        simp [Nat.factorization_mul (by decide : 2 ≠ 0) hnpos.ne',
          Nat.prime_two.factorization_self, add_comm]
      _ = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        rw [← hprod, Nat.factorization_prod_apply (fun _ _ => by omega)]
      _ = _ := by
        simp only [R, S, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hp2 : p = 2
        · subst p
          have he := Nat.prime_two.factorization_pos_of_dvd hnpos.ne'
            (Nat.dvd_of_mem_primeFactors hp)
          have hd := dvd_pow_self 2 he.ne'
          have hodd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by omega
          simp [Nat.factorization_eq_zero_of_not_dvd hodd]
        · by_cases he : n.factorization p = 1 <;> simp [hp2, he]
  have hR (q) (hq : q ∈ R) : 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    obtain ⟨hqf, hq2, _⟩ := Finset.mem_filter.mp hq
    exact valuation_of_odd_shift ((Nat.prime_of_mem_primeFactors hqf).odd_of_ne_two hq2).pow
  have hS (p) (hp : p ∈ S) : 1 ≤ (1 + p).factorization 2 := by
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    exact valuation_of_odd_shift ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2)
  have hcount : S.card ≤ ∑ p ∈ S, (1 + p).factorization 2 := calc
    S.card = ∑ _p ∈ S, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum hS
  exact ⟨by omega, hbalance, hR, hS, fun _ _ hq he => valuation_of_odd_power_shift hq he⟩

