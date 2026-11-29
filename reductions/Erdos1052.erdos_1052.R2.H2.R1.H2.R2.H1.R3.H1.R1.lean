import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R3.H1
-- Credit: @usjpin

/-!
# Mersenne primes of a unitary perfect number: who supplies them

The step bounds the number of Mersenne primes `p = 2^k - 1` in `S` uniformly in `a`.
Every `p ∈ S` divides the right side `2 b ∏ S`, so it divides
`u * ∏_{s ∈ S} (1 + s)` with `u = ∏_{q ∈ b.primeFactors} (1 + q^(v_q b))`. Hence `p` divides
`1 + 2^a`, or `1 + q^(v_q c)` for a prime `q` of the core `c`, or `1 + s` for some `s ∈ S`.

`main` proves unconditionally:
* (order argument) a Mersenne prime `p = 2^k - 1` with `k ≥ 3` never divides `1 + 2^a`:
  modulo `p`, `2^a ≡ 2^(a mod k)` and `0 < 1 + 2^(a mod k) ≤ 1 + 2^(k-1) < p`;
* the Mersenne primes supplied by the core are prime factors of the fixed numbers
  `1 + q^(v_q c)`, so there are at most a bound depending only on `c`;
* the Mersenne primes supplied internally are counted by double counting over the
  suppliers `s ∈ S`.

What remains is the internal supply, split by double counting:
* `H1`: the number of suppliers `s ∈ S` (with `p ∣ 1 + s` for a Mersenne prime `7 ≤ p` in `S`)
  is bounded uniformly in `a`;
* `H2`: each single `s ∈ S` supplies a uniformly bounded number of Mersenne primes `7 ≤ p ∈ S`.

Both are implied by the step (each supplier supplies a Mersenne prime of `S`, which is
supplied only once since `v_p (2 b ∏ S) = 1`; `H2` counts a subset of the Mersenne primes).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H1_R1

open Finset

/-- Internal suppliers of large Mersenne primes are uniformly bounded in number. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (S.filter (fun s => ∃ p ∈ S, 1 + p = 2 ^ (1 + p).factorization 2 ∧ 7 ≤ p ∧
        p ∣ 1 + s)).card ≤ M

/-- Each `s ∈ S` supplies a uniformly bounded number of large Mersenne primes of `S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    c.primeFactors.card = 1 → c ≠ 9 →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ s ∈ S, (S.filter (fun p => 1 + p = 2 ^ (1 + p).factorization 2 ∧ 7 ≤ p ∧
        p ∣ 1 + s)).card ≤ M

/-- Order argument: `2^k - 1` never divides `2^a + 1` when `k ≥ 3`. -/
theorem mersenne_not_dvd (k a : ℕ) (hk : 3 ≤ k) : ¬ (2 ^ k - 1) ∣ 1 + 2 ^ a := by
  intro h
  have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hmod : 2 ^ k ≡ 1 [MOD 2 ^ k - 1] := by
    exact ((Nat.modEq_iff_dvd' hk1).mpr dvd_rfl).symm
  have hpow : 2 ^ a ≡ 2 ^ (a % k) [MOD 2 ^ k - 1] := by
    have e : 2 ^ a = (2 ^ k) ^ (a / k) * 2 ^ (a % k) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e]
    have := (hmod.pow (a / k)).mul_right (2 ^ (a % k))
    simpa using this
  have h2 : (2 ^ k - 1) ∣ 1 + 2 ^ (a % k) := by
    have hm : 1 + 2 ^ a ≡ 1 + 2 ^ (a % k) [MOD 2 ^ k - 1] := hpow.add_left 1
    exact (Nat.ModEq.dvd_iff hm dvd_rfl).mp h
  have hlt : a % k < k := Nat.mod_lt _ (by omega)
  have hle : 2 ^ (a % k) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 4 ≤ 2 ^ (k - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos : 0 < 1 + 2 ^ (a % k) := by positivity
  have := Nat.le_of_dvd hpos h2
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3.H1 := by
  classical
  intro hH1 hH2 c hc hpow hcard hc9
  obtain ⟨M1, hM1⟩ := hH1 c hc hpow hcard hc9
  obtain ⟨M2, hM2⟩ := hH2 c hc hpow hcard hc9
  let T : Finset ℕ := c.primeFactors.biUnion (fun q => (1 + q ^ c.factorization q).primeFactors)
  refine ⟨7 + T.card + M1 * M2, ?_⟩
  intro a S b u ha hS4 hSsub hSp hEq
  have h1 := hM1 a S ha hS4 hSsub hSp hEq
  have h2 := hM2 a S ha hS4 hSsub hSp hEq
  -- the internal suppliers
  let Sup := S.filter (fun s => ∃ p ∈ S, 1 + p = 2 ^ (1 + p).factorization 2 ∧ 7 ≤ p ∧
        p ∣ 1 + s)
  let F := fun s => S.filter (fun p => 1 + p = 2 ^ (1 + p).factorization 2 ∧ 7 ≤ p ∧
        p ∣ 1 + s)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hb0 : b ≠ 0 := by positivity
  have hsub : S.filter (fun p => 1 + p = 2 ^ (1 + p).factorization 2) ⊆
      (Finset.range 7 ∪ T) ∪ Sup.biUnion F := by
    intro p hp
    obtain ⟨hpS, hpM⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpb⟩ := hSp p hpS
    by_cases h7 : p < 7
    · simp [h7]
    push Not at h7
    -- p divides u * ∏ (1 + s)
    have hdvdR : p ∣ (2 * b) * ∏ s ∈ S, s := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpS) _
    rw [← hEq] at hdvdR
    rcases (Nat.Prime.dvd_mul hpp).mp hdvdR with hu | hS
    · -- p ∣ u
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hu
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
      by_cases hq2 : q = 2
      · subst hq2
        exfalso
        have hbf : b.factorization 2 = a := by
          simp only [b]
          rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
            Nat.factorization_pow]
          have : c.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (by
              intro h; exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr h))
          simp [this, Nat.prime_two.factorization]
        rw [hbf] at hpq
        have hk : 3 ≤ (1 + p).factorization 2 := by
          by_contra hlt
          push Not at hlt
          have : 2 ^ (1 + p).factorization 2 ≤ 2 ^ 2 :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hpe : p = 2 ^ (1 + p).factorization 2 - 1 := by omega
        rw [hpe] at hpq
        exact mersenne_not_dvd _ a hk hpq
      · -- q is an odd prime of c
        have hqc : q ∈ c.primeFactors := by
          have hqdvd : q ∣ 2 ^ a * c := Nat.dvd_of_mem_primeFactors hq
          rcases (Nat.Prime.dvd_mul hqp).mp hqdvd with h | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp
              (hqp.dvd_of_dvd_pow h)) hq2
          · exact Nat.mem_primeFactors.mpr ⟨hqp, h, hc0⟩
        have hbf : b.factorization q = c.factorization q := by
          simp only [b]
          rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
            Nat.factorization_pow]
          simp [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, Ne.symm hq2]
        rw [hbf] at hpq
        have : p ∈ T := Finset.mem_biUnion.mpr
          ⟨q, hqc, Nat.mem_primeFactors.mpr ⟨hpp, hpq, by positivity⟩⟩
        simp [this]
    · obtain ⟨s, hs, hps⟩ := (Prime.dvd_finset_prod_iff hpp.prime _).mp hS
      have hsSup : s ∈ Sup := Finset.mem_filter.mpr ⟨hs, p, hpS, hpM, h7, hps⟩
      exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨s, hsSup, Finset.mem_filter.mpr ⟨hpS, hpM, h7, hps⟩⟩)
  calc (S.filter (fun p => 1 + p = 2 ^ (1 + p).factorization 2)).card
      ≤ ((Finset.range 7 ∪ T) ∪ Sup.biUnion F).card := Finset.card_le_card hsub
    _ ≤ (Finset.range 7 ∪ T).card + (Sup.biUnion F).card := Finset.card_union_le _ _
    _ ≤ (7 + T.card) + M1 * M2 := by
        gcongr
        · calc (Finset.range 7 ∪ T).card ≤ (Finset.range 7).card + T.card :=
                Finset.card_union_le _ _
            _ = 7 + T.card := by simp
        · calc (Sup.biUnion F).card ≤ ∑ s ∈ Sup, (F s).card := Finset.card_biUnion_le
            _ ≤ ∑ _s ∈ Sup, M2 := Finset.sum_le_sum (fun s hs =>
                h2 s (Finset.mem_filter.mp hs).1)
            _ = Sup.card * M2 := by simp
            _ ≤ M1 * M2 := Nat.mul_le_mul_right _ h1
    _ = 7 + T.card + M1 * M2 := rfl

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R3_H1_R1
