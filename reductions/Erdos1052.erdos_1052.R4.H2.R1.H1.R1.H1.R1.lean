import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
# Sharpened Exact 5-Adic Valuation Decomposition of the Unitary Divisor Balance Equation

For any unitary perfect number `n`, taking the `5`-adic valuation of the unitary divisor balance
identity `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`
(`OMA.R_Erdos1052_erdos_1052_R4.balance_eq`) yields the exact decomposition:



Indeed:
1. The factor `2` on the right-hand side contributes `0` to the `5`-adic valuation.
2. If `5 ∣ n`, then `n.factorization 5 ≥ 1`, so `5 ∣ 5 ^ n.factorization 5` and hence the self-term
   satisfies `(1 + 5 ^ n.factorization 5).factorization 5 = 0`.
3. For the binary factor `1 + 2 ^ v₂(n)`, if `2 ∉ n.primeFactors` then `v₂(n) = 0` and
   `(1 + 2 ^ 0).factorization 5 = 0`; moreover `(1 + 2 ^ a).factorization 5 = 0` whenever
   `a % 4 ≠ 2`, so the binary contribution is only nonzero when `n.factorization 2 % 4 = 2`.
4. Among remaining odd primes `p ∈ (n.primeFactors.erase 2).erase 5`:
   - Simple primes (`n.factorization p = 1`) contribute only when `p % 5 = 4`.
   - Higher-power primes (`2 ≤ n.factorization p`) with `p % 5 = 1` satisfy
     `1 + p ^ e ≡ 2 (mod 5)`, so they contribute `0` and are eliminated as well.

This reduces `Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H1` (uniform bound on `n.factorization 5`)
cleanly into three disjoint `5`-adic source bounds:
- `H1`: uniform bound on `(1 + 2 ^ n.factorization 2).factorization 5`
  (nonzero only when `n.factorization 2 % 4 = 2`);
- `H2`: uniform bound on the total `5`-adic valuation from simple odd primes `p ≡ 4 (mod 5)`;
- `H3`: uniform bound on the total `5`-adic valuation from higher-power odd primes
  `p ^ e ∥ n` with `2 ≤ e` and `p % 5 ≠ 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the `5`-adic valuation of the binary unitary factor `1 + 2 ^ v₂(n)`
(which is only nonzero when `v₂(n) % 4 = 2`). -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (1 + 2 ^ n.factorization 2).factorization 5 ≤ B₁

/-- Uniform bound on the total `5`-adic valuation contributed by simple odd primes `p ∥ n`
with `p % 5 = 4`. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
      (fun p => n.factorization p = 1 ∧ p % 5 = 4), (1 + p).factorization 5 ≤ B₂

/-- Uniform bound on the total `5`-adic valuation contributed by higher-power odd prime
components `p ^ e ∥ n` with `p ≠ 2, 5`, `2 ≤ e`, and `p % 5 ≠ 1`. -/
def H3 : Prop :=
  ∃ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
      (fun p => 2 ≤ n.factorization p ∧ p % 5 ≠ 1),
      (1 + p ^ n.factorization p).factorization 5 ≤ B₃

lemma v5_one_add_five_pow_eq_zero {e : ℕ} (he : e ≠ 0) :
    (1 + 5 ^ e).factorization 5 = 0 := by
  have h5dvd : 5 ∣ 5 ^ e := dvd_pow_self 5 he
  have hndvd : ¬ (5 : ℕ) ∣ 1 + 5 ^ e := by
    obtain ⟨k, hk⟩ := h5dvd
    omega
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

lemma v5_one_add_two_pow_eq_zero_of_mod4_ne_two {a : ℕ} (ha : a % 4 ≠ 2) :
    (1 + 2 ^ a).factorization 5 = 0 := by
  have ha' : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have h16 : (2 ^ 4) % 5 = 1 := by decide
  have h4k : (2 ^ (4 * (a / 4))) % 5 = 1 := by
    rw [pow_mul, Nat.pow_mod, h16, one_pow]
    rfl
  have hmod : 2 ^ a % 5 = 2 ^ (a % 4) % 5 := by
    conv_lhs => rw [ha']
    rw [pow_add, Nat.mul_mod, h4k, one_mul, Nat.mod_mod]
  have hr : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hr with hr | hr | hr <;> rw [hr] at hmod <;>
    exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma v5_one_add_two_pow_zero : (1 + 2 ^ 0).factorization 5 = 0 :=
  v5_one_add_two_pow_eq_zero_of_mod4_ne_two (by decide)

lemma v5_one_add_eq_zero_of_mod5_ne_four {p : ℕ} (hp : p % 5 ≠ 4) :
    (1 + p).factorization 5 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma v5_one_add_pow_eq_zero_of_mod5_eq_one {p e : ℕ} (hp : p % 5 = 1) :
    (1 + p ^ e).factorization 5 = 0 := by
  have hpow : p ^ e % 5 = 1 := by
    rw [Nat.pow_mod, hp, one_pow]
    rfl
  exact Nat.factorization_eq_zero_of_not_dvd (by omega)

lemma sum_erase_five (n : ℕ) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 5 =
      ∑ p ∈ n.primeFactors.erase 5, (1 + p ^ n.factorization p).factorization 5 := by
  by_cases h5 : 5 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase _ _ h5]
    have he : n.factorization 5 ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact h5)
    rw [v5_one_add_five_pow_eq_zero he, zero_add]
  · rw [Finset.erase_eq_of_notMem h5]

lemma sum_split_two (n : ℕ) :
    ∑ p ∈ n.primeFactors.erase 5, (1 + p ^ n.factorization p).factorization 5 =
      (1 + 2 ^ n.factorization 2).factorization 5 +
      ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have h2' : 2 ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h2⟩
    rw [← Finset.add_sum_erase _ _ h2', Finset.erase_right_comm]
  · have h2' : 2 ∉ n.primeFactors.erase 5 := fun h => h2 (Finset.mem_of_mem_erase h)
    have hf2 : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.mp (by rw [Nat.support_factorization]; exact h2)
    rw [hf2, v5_one_add_two_pow_zero, zero_add, Finset.erase_right_comm,
      Finset.erase_eq_of_notMem h2']

lemma sum_odd_split_five (n : ℕ) :
    ∑ p ∈ (n.primeFactors.erase 2).erase 5, (1 + p ^ n.factorization p).factorization 5 =
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => n.factorization p = 1 ∧ p % 5 = 4), (1 + p).factorization 5 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => 2 ≤ n.factorization p ∧ p % 5 ≠ 1),
        (1 + p ^ n.factorization p).factorization 5 := by
  set S := (n.primeFactors.erase 2).erase 5
  rw [← Finset.sum_filter_add_sum_filter_not S (fun p => n.factorization p = 1)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => n.factorization p = 1)) (fun p => p % 5 = 4)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => n.factorization p = 1)).filter (fun p => ¬ p % 5 = 4),
          (1 + p ^ n.factorization p).factorization 5 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp1, hmod⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, he1⟩ := Finset.mem_filter.mp hp1
      rw [he1, pow_one]
      exact v5_one_add_eq_zero_of_mod5_ne_four hmod
    rw [hzero, add_zero]
    have hfilt : (S.filter (fun p => n.factorization p = 1)).filter (fun p => p % 5 = 4) =
        S.filter (fun p => n.factorization p = 1 ∧ p % 5 = 4) := by
      ext p
      simp [and_assoc]
    rw [hfilt]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨_, he1, _⟩ := Finset.mem_filter.mp hp
    rw [he1, pow_one]
  · rw [← Finset.sum_filter_add_sum_filter_not
      (S.filter (fun p => ¬ n.factorization p = 1)) (fun p => p % 5 ≠ 1)]
    have hzero :
        ∑ p ∈ (S.filter (fun p => ¬ n.factorization p = 1)).filter (fun p => ¬ p % 5 ≠ 1),
          (1 + p ^ n.factorization p).factorization 5 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨_, hmod⟩ := Finset.mem_filter.mp hp
      exact v5_one_add_pow_eq_zero_of_mod5_eq_one (by omega)
    rw [hzero, add_zero]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpS, hne1⟩, hmod⟩
      have hpm : p ∈ n.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      have hne0 : n.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hpm)
      exact ⟨hpS, by omega, hmod⟩
    · rintro ⟨hpS, hge2, hmod⟩
      exact ⟨⟨hpS, by omega⟩, hmod⟩

lemma five_adic_valuation_decomp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.factorization 5 =
      (1 + 2 ^ n.factorization 2).factorization 5 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => n.factorization p = 1 ∧ p % 5 = 4), (1 + p).factorization 5 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 5).filter
        (fun p => 2 ≤ n.factorization p ∧ p % 5 ≠ 1),
        (1 + p ^ n.factorization p).factorization 5 := by
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 5) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add] at hfac
  rw [← hfac, sum_erase_five, sum_split_two, sum_odd_split_five, add_assoc]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩ ⟨B3, hB3⟩
  refine ⟨B1 + B2 + B3, fun n hn => ?_⟩
  have hdecomp := five_adic_valuation_decomp hn
  have h1 := hB1 n hn
  have h2 := hB2 n hn
  have h3 := hB3 n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H1_R1
