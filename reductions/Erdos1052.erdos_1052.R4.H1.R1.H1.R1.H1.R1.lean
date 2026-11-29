import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
# Sharpened Exact 3-Adic Valuation Decomposition of the Unitary Divisor Balance Equation

For any unitary perfect number `n`, taking the `3`-adic valuation of the unitary divisor balance
identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
(`OMA.R_Erdos1052_erdos_1052_R4.balance_eq`) yields a sharpened exact decomposition:

1. **Right-hand side and self-term elimination**:
   - The factor `2` on the right-hand side contributes `0` to the `3`-adic valuation.
   - The self-term `1 + 3 ^ e` (when `3 ∣ n`) satisfies `3 ∤ 1 + 3 ^ e`, so its `3`-adic
     valuation is `0`.
2. **Binary factor separation**:
   - Splitting out `p = 2` isolates `(1 + 2 ^ n.factorization 2).factorization 3` (which vanishes
     when `2 ∤ n`).
3. **Elimination of all non-contributing odd prime powers**:
   - Simple odd primes `p ∥ n` (`p ≠ 2, 3`) satisfy `3 ∣ 1 + p` only when `p % 3 = 2`, eliminating
     all simple primes with `p % 3 ≠ 2`.
   - Higher-power odd primes `p ^ e ∥ n` (`p ≠ 2, 3`, `e ≥ 2`) contribute `0` whenever
     `p % 3 = 1` (since `p ^ e ≡ 1 (mod 3)`) or `e` is even (since `p ^ (2k) ≡ 1 (mod 3)` for
     `p % 3 = 2`). Thus only odd exponents `e ≥ 3` with `p % 3 = 2` can contribute.

This reduces `Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H1` (uniform bound on `n.factorization 3`)
cleanly into three disjoint source bounds:
- `H1`: uniform bound on `(1 + 2 ^ n.factorization 2).factorization 3`;
- `H2`: uniform bound on `∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3`;
- `H3`: uniform bound on `∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter (fun p => 3 ≤ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 2), (1 + p ^ n.factorization p).factorization 3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the `3`-adic valuation of the binary unitary factor `1 + 2 ^ v₂(n)`. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 + 2 ^ n.factorization 2).factorization 3 ≤ B₁

/-- Uniform bound on the total `3`-adic valuation contributed by simple odd primes `p ∥ n`
with `p % 3 = 2`. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
      (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3 ≤ B₂

/-- Uniform bound on the total `3`-adic valuation contributed by odd prime-power components
`p ^ e ∥ n` with `p ≠ 2, 3`, `3 ≤ e` odd, and `p % 3 = 2`. -/
def H3 : Prop :=
  ∃ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
      (fun p => 3 ≤ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 2),
      (1 + p ^ n.factorization p).factorization 3 ≤ B₃

lemma v3_one_add_three_pow_eq_zero {e : ℕ} (he : e ≠ 0) :
    (1 + 3 ^ e).factorization 3 = 0 := by
  have h3dvd : 3 ∣ 3 ^ e := dvd_pow_self 3 he
  have hndvd : ¬ (3 : ℕ) ∣ 1 + 3 ^ e := by
    obtain ⟨k, hk⟩ := h3dvd
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

lemma v3_one_add_two_pow_zero : (1 + 2 ^ 0).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 1 + 2 ^ 0)

lemma v3_one_add_eq_zero_of_mod3_ne_two {p : ℕ} (hp : p % 3 ≠ 2) :
    (1 + p).factorization 3 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma v3_one_add_pow_eq_zero_of_mod3_eq_one {p e : ℕ} (hp : p % 3 = 1) :
    (1 + p ^ e).factorization 3 = 0 := by
  have hpow : p ^ e % 3 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]
    rfl
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma v3_one_add_pow_eq_zero_of_even {p e : ℕ} (hp : p % 3 = 2) (he : e % 2 = 0) :
    (1 + p ^ e).factorization 3 = 0 := by
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, hp]
  have he' : e = 2 * (e / 2) := by omega
  have hpow : p ^ e % 3 = 1 := by
    rw [he', pow_mul, Nat.pow_mod, hsq, one_pow]
    rfl
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma sum_erase_three (n : ℕ) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3 := by
  by_cases h3 : 3 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h3]
    have he : n.factorization 3 ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact h3)
    rw [v3_one_add_three_pow_eq_zero he, zero_add]
  · rw [Finset.erase_eq_of_notMem h3]

lemma sum_split_two (n : ℕ) :
    ∑ p ∈ n.primeFactors.erase 3, (1 + p ^ n.factorization p).factorization 3 =
      (1 + 2 ^ n.factorization 2).factorization 3 +
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have h2' : 2 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h2⟩
    rw [← Finset.add_sum_erase _ _ h2', Finset.erase_right_comm]
  · have h2' : 2 ∉ n.primeFactors.erase 3 := fun h => h2 (Finset.mem_of_mem_erase h)
    have hf2 : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact h2)
    rw [hf2, v3_one_add_two_pow_zero, zero_add, Finset.erase_right_comm,
      Finset.erase_eq_of_notMem h2']

lemma sum_odd_split_three (n : ℕ) :
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 =
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => 3 ≤ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 2),
        (1 + p ^ n.factorization p).factorization 3 := by
  set S := (n.primeFactors.erase 2).erase 3
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => n.factorization p = 1)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => n.factorization p = 1)) (fun p => p % 3 = 2)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => n.factorization p = 1)).filter (fun p => ¬ p % 3 = 2),
          (1 + p ^ n.factorization p).factorization 3 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hmod⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hp1
      rw [he1, pow_one]
      exact v3_one_add_eq_zero_of_mod3_ne_two hmod
    rw [hzero, add_zero]
    have hfilt : (S.filter (fun p => n.factorization p = 1)).filter (fun p => p % 3 = 2) =
        S.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2) := by
      ext p
      simp [and_assoc]
    rw [hfilt]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, he1, _⟩ := Finset.mem_filter.mp hp
    rw [he1, pow_one]
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => ¬ n.factorization p = 1))
      (fun p => n.factorization p % 2 = 1 ∧ p % 3 = 2)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => ¬ n.factorization p = 1)).filter
          (fun p => ¬ (n.factorization p % 2 = 1 ∧ p % 3 = 2)),
          (1 + p ^ n.factorization p).factorization 3 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hneg⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp1
      have hp3 : p ≠ 3 := (Finset.mem_erase.mp hpS).1
      have hpm : p ∈ n.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
      have hmod0 : p % 3 ≠ 0 := by
        intro h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
          (Nat.dvd_of_mod_eq_zero h0)).symm
      by_cases hmod1 : p % 3 = 1
      · exact v3_one_add_pow_eq_zero_of_mod3_eq_one hmod1
      · have hmod2 : p % 3 = 2 := by omega
        have heven : n.factorization p % 2 = 0 := by omega
        exact v3_one_add_pow_eq_zero_of_even hmod2 heven
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, hne1⟩, hodd, hmod2⟩
      have hpm : p ∈ n.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      have hne0 : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm)
      exact ⟨hpS, by omega, hodd, hmod2⟩
    · rintro ⟨hpS, hge3, hodd, hmod2⟩
      exact ⟨⟨hpS, by omega⟩, hodd, hmod2⟩

lemma three_adic_valuation_decomp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 3 =
      (1 + 2 ^ n.factorization 2).factorization 3 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => n.factorization p = 1 ∧ p % 3 = 2), (1 + p).factorization 3 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
        (fun p => 3 ≤ n.factorization p ∧ n.factorization p % 2 = 1 ∧ p % 3 = 2),
        (1 + p ^ n.factorization p).factorization 3 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 3) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at hfac
  rw [← hfac, sum_erase_three, sum_split_two, sum_odd_split_three, add_assoc]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨B1 + B2 + B3, fun n hn => ?_⟩
  have hdecomp := three_adic_valuation_decomp hn
  have h1 := hB1 n hn
  have h2 := hB2 n hn
  have h3 := hB3 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H1_R1
