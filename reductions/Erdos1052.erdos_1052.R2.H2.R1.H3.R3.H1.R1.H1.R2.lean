import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1
import Mathlib

/-!
Size-and-parity decomposition of Fermat-root prime supply in `S` for multi-prime cores
(`225 <= c`) in Erdos problem 1052.

1. `H1` isolates the large-prime regime `2 ^ a + 1 < p ^ 2`, where at most one prime in `S`
   can divide `2 ^ a + 1`.
2. `H2` isolates the small-prime regime `p ^ 2 <= 2 ^ a + 1` when `Even a`, exposing the
   forced congruence `p % 4 = 1` for every Fermat-root prime in `S`.
3. `H3` isolates the small-prime regime `p ^ 2 <= 2 ^ a + 1` when `Odd a`, exposing the
   forced divisibility `3 | 2 ^ a + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R2

theorem even_exp_mod_four {a p : ℕ} (ha5 : 5 ≤ a) (ha_even : Even a)
    (hp : p.Prime) (h2k : 2 ^ (a.factorization 2 + 1) ∣ p - 1) : p % 4 = 1 := by
  have ha0 : a ≠ 0 := by omega
  have h2dvd_a : 2 ∣ a := even_iff_two_dvd.mp ha_even
  have h1_le : 1 ≤ a.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two ha0).mp h2dvd_a
  have h4_dvd_pow : 2 ^ 2 ∣ 2 ^ (a.factorization 2 + 1) := Nat.pow_dvd_pow 2 (by omega)
  have h4_dvd_sub : 4 ∣ p - 1 := h4_dvd_pow.trans h2k
  have hp2 : 2 ≤ p := hp.two_le
  omega

theorem odd_exp_three_dvd {a : ℕ} (ha_odd : Odd a) : 3 ∣ 2 ^ a + 1 := by
  rcases ha_odd with ⟨k, hk⟩
  have hmod : (2 ^ a + 1) % 3 = 0 := by
    rw [hk, pow_add, pow_mul, pow_one]
    norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  exact Nat.dvd_of_mod_eq_zero hmod

/-- Large Fermat-root prime regime `2 ^ a + 1 < p ^ 2`: at most one prime in `S` can divide `2 ^ a + 1`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M1 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => 2 ^ a + 1 < p ^ 2 ∧ p ∣ 2 ^ a + 1 ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1)).card ≤ M1

/-- Small Fermat-root prime regime `p ^ 2 <= 2 ^ a + 1` with `Even a` and forced `p % 4 = 1`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (∀ p ∈ S, p ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ p - 1 → p % 4 = 1) →
      (S.filter (fun p => p ^ 2 ≤ 2 ^ a + 1 ∧ p ∣ 2 ^ a + 1 ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1)).card ≤ M2

/-- Small Fermat-root prime regime `p ^ 2 <= 2 ^ a + 1` with `Odd a` and forced `3 | 2 ^ a + 1`. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ M3 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → Odd a → 3 ∣ 2 ^ a + 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => p ^ 2 ≤ 2 ^ a + 1 ∧ p ∣ 2 ^ a + 1 ∧
        2 ^ (a.factorization 2 + 1) ∣ p - 1)).card ≤ M3

/-- Combines the large-prime bound with the even-exponent and odd-exponent small-prime branches. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1.H1 := by
  intro h1 h2 h3 c hc_odd hc_pow hc_card hc225
  obtain ⟨M1, hM1⟩ := h1 c hc_odd hc_pow hc_card hc225
  obtain ⟨M2, hM2⟩ := h2 c hc_odd hc_pow hc_card hc225
  obtain ⟨M3, hM3⟩ := h3 c hc_odd hc_pow hc_card hc225
  refine ⟨M1 + max M2 M3, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSsub hSprime heq hbal
  set S_all := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ 2 ^ (a.factorization 2 + 1) ∣ p - 1)
  set S_large := S.filter (fun p => 2 ^ a + 1 < p ^ 2 ∧ p ∣ 2 ^ a + 1 ∧
    2 ^ (a.factorization 2 + 1) ∣ p - 1)
  set S_small := S.filter (fun p => p ^ 2 ≤ 2 ^ a + 1 ∧ p ∣ 2 ^ a + 1 ∧
    2 ^ (a.factorization 2 + 1) ∣ p - 1)
  have hsub : S_all ⊆ S_large ∪ S_small := by
    intro p hp
    obtain ⟨hpS, hpd, h2k⟩ := Finset.mem_filter.mp hp
    by_cases hlt : 2 ^ a + 1 < p ^ 2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hlt, hpd, h2k⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpS, by omega, hpd, h2k⟩)
  have hlarge : S_large.card ≤ M1 := hM1 a S ha5 hS4 hSsub hSprime heq hbal
  have hsmall : S_small.card ≤ max M2 M3 := by
    rcases Nat.even_or_odd a with ha_even | ha_odd
    · have hmod4 : ∀ p ∈ S, p ∣ 2 ^ a + 1 → 2 ^ (a.factorization 2 + 1) ∣ p - 1 → p % 4 = 1 :=
        fun p hp _ h2k => even_exp_mod_four ha5 ha_even (hSprime p hp).1 h2k
      exact (hM2 a S ha5 ha_even hS4 hSsub hSprime heq hbal hmod4).trans (le_max_left M2 M3)
    · have h3dvd : 3 ∣ 2 ^ a + 1 := odd_exp_three_dvd ha_odd
      exact (hM3 a S ha5 ha_odd h3dvd hS4 hSsub hSprime heq hbal).trans (le_max_right M2 M3)
  calc S_all.card
      ≤ (S_large ∪ S_small).card := Finset.card_le_card hsub
    _ ≤ S_large.card + S_small.card := Finset.card_union_le S_large S_small
    _ ≤ M1 + max M2 M3 := add_le_add hlarge hsmall

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H1_R2
