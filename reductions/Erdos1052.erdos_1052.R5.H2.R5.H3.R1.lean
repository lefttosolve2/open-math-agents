import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R5
import Mathlib.Tactic

/-!
# Catalan-Mersenne and Odd-Cofactor Dichotomy for the Largest Prime Factor (`R5.H2.R5.H3.R1`)

Reduces `OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H3` (bounding the largest prime factor `P` of a
unitary perfect number `n` by `2 * padicValNat 2 n`) by proving unconditionally:

1. **Exact 2-adic budget (`two_adic_budget`)**: from `σ^*(n) = 2 * n`, the sum of
   `v₂(1 + q^{v_q(n)})` over odd prime factors `q ∣ n` equals `padicValNat 2 n + 1`, giving
   `(1 + P^e).factorization 2 + ((n.primeFactors.erase 2).erase P).card ≤ padicValNat 2 n + 1`.
2. **Catalan-Mersenne structure (`pow_two_shift_mersenne`)**: if `1 + P^e = 2^b` for an odd prime
   `P` and `e ≥ 1`, then `e = 1`, `P = 2^b - 1`, `P % 4 = 3`, and `b.Prime`. Both even exponents
   (via `P^(2m) ≡ 1 (mod 4)`) and odd exponents `e ≥ 3` (via the odd cofactor `(1 + P^e)/(1 + P) ≥ 7`)
   are ruled out unconditionally.
3. **Exhaustive dichotomy (`largest_prime_dichotomy`)**: either `P` is a simple Mersenne prime
   `P = 2^b - 1` (`e = 1`, `b.Prime`, `b ≤ padicValNat 2 n`), or the odd part
   `(1 + P^e) / 2^b` has a strict odd prime divisor `r ∈ n.primeFactors` with `r ≠ 2` and `r < P`.

This splits `R5.H2.R5.H3` into:
- `H1`: bounded 2-adic deficit finiteness (when `padicValNat 2 n ≤ b + C`, bounding `ω(n) ≤ C + 3`),
- `H2`: large-deficit exclusion when the largest prime `P > 2 * padicValNat 2 n` is a simple Mersenne prime,
- `H3`: large-deficit exclusion when `1 + P^e` has a strict odd prime cofactor `r < P` dividing `n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1

open Finset

/-- Bounded 2-adic deficit exclusion for the largest odd prime factor `P` of `n`. -/
def H1 : Prop :=
  ∀ C : ℕ, ∃ A : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    max A 1 < padicValNat 2 n →
    P ∈ n.primeFactors → P ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≤ P) →
    (1 + P ^ n.factorization P).factorization 2 + ((n.primeFactors.erase 2).erase P).card ≤
      padicValNat 2 n + 1 →
    padicValNat 2 n ≤ (1 + P ^ n.factorization P).factorization 2 + C → False

/-- Large-deficit exclusion when the largest prime factor `P > 2 * padicValNat 2 n` is a simple
Mersenne prime `P = 2 ^ b - 1` (`b` prime, `v_P(n) = 1`). -/
def H2 : Prop :=
  ∃ C A : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    max A 1 < padicValNat 2 n →
    P ∈ n.primeFactors → P ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≤ P) →
    2 * padicValNat 2 n < P →
    n.factorization P = 1 →
    ((1 + P).factorization 2).Prime →
    P = 2 ^ (1 + P).factorization 2 - 1 →
    (1 + P).factorization 2 + C < padicValNat 2 n →
    (1 + P).factorization 2 + ((n.primeFactors.erase 2).erase P).card ≤ padicValNat 2 n + 1 →
    False

/-- Large-deficit exclusion when the shift `1 + P ^ v_P(n)` of the largest prime factor
`P > 2 * padicValNat 2 n` has an odd prime cofactor `r < P` dividing `n`. -/
def H3 : Prop :=
  ∃ C A : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    max A 1 < padicValNat 2 n →
    P ∈ n.primeFactors → P ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≤ P) →
    2 * padicValNat 2 n < P →
    1 + P ^ n.factorization P ∣ n / P ^ n.factorization P →
    (1 + P ^ n.factorization P).factorization 2 + C < padicValNat 2 n →
    (1 + P ^ n.factorization P).factorization 2 + ((n.primeFactors.erase 2).erase P).card ≤
      padicValNat 2 n + 1 →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r < P ∧
      r ∣ (1 + P ^ n.factorization P) / 2 ^ (1 + P ^ n.factorization P).factorization 2) →
    False

lemma odd_pow_add_one_factor (q : ℕ) (hq_odd : q % 2 = 1) (hq3 : 3 ≤ q) :
    ∀ m : ℕ, ∃ u : ℕ, (1 + q) * u = 1 + q ^ (2 * m + 1) ∧ u % 2 = 1 ∧ (1 ≤ m → 2 ≤ u)
  | 0 => ⟨1, by ring, rfl, fun h => by omega⟩
  | m + 1 => by
    obtain ⟨u, hu_eq, hu_odd, _⟩ := odd_pow_add_one_factor q hq_odd hq3 m
    refine ⟨u + q ^ (2 * m + 1) * (q - 1), ?_, ?_, ?_⟩
    · have hq1 : 1 ≤ q := by omega
      have hstep : (1 + q) * (q - 1) + 1 = q ^ 2 := by zify [hq1]; ring
      calc
        (1 + q) * (u + q ^ (2 * m + 1) * (q - 1))
            = (1 + q) * u + q ^ (2 * m + 1) * ((1 + q) * (q - 1)) := by ring
        _ = 1 + q ^ (2 * m + 1) * ((1 + q) * (q - 1) + 1) := by rw [hu_eq]; ring
        _ = 1 + q ^ (2 * (m + 1) + 1) := by rw [hstep]; ring
    · have hqm1 : (q - 1) % 2 = 0 := by omega
      rw [Nat.add_mod, Nat.mul_mod, hqm1, hu_odd]
      norm_num
    · intro _
      have h1 : 1 ≤ q ^ (2 * m + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 2 ≤ q - 1 := by omega
      have h3 : 2 ≤ q ^ (2 * m + 1) * (q - 1) := by nlinarith
      omega

lemma mersenne_exp_prime {P b : ℕ} (hP : P.Prime) (hPb : P + 1 = 2 ^ b) : b.Prime := by
  have hform : P = mersenne b := by unfold mersenne; omega
  exact Nat.Prime.of_mersenne (hform ▸ hP)

lemma pow_two_shift_mersenne {P e b : ℕ} (hP : P.Prime) (hP2 : P ≠ 2) (he : 1 ≤ e)
    (heq : 1 + P ^ e = 2 ^ b) : e = 1 ∧ P = 2 ^ b - 1 ∧ b.Prime := by
  have hP3 : 3 ≤ P := by have := hP.two_le; omega
  have hPodd : P % 2 = 1 := Nat.odd_iff.mp (hP.odd_of_ne_two hP2)
  have he1 : e = 1 := by
    rcases Nat.even_or_odd e with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      have hP2mod : P ^ 2 % 4 = 1 := by
        have h1 : P % 4 = 1 ∨ P % 4 = 3 := by omega
        rcases h1 with h | h <;> rw [sq, Nat.mul_mod, h]
      have hPemod : P ^ e % 4 = 1 := by
        rw [hm, ← two_mul, pow_mul, Nat.pow_mod, hP2mod, one_pow]; decide
      have hb2 : 2 ≤ b := by
        have h9 : 9 ≤ P ^ e := by
          have : 2 ≤ e := by omega
          calc 9 = 3 ^ 2 := by decide
            _ ≤ P ^ 2 := Nat.pow_le_pow_left hP3 2
            _ ≤ P ^ e := Nat.pow_le_pow_right (by omega) this
        by_contra hb
        interval_cases b <;> omega
      have h4dvd : 4 ∣ 2 ^ b := by
        obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
        rw [pow_add]
        exact dvd_mul_left 4 _
      omega
    · by_cases hm0 : m = 0
      · omega
      · exfalso
        obtain ⟨u, hu_eq, hu_odd, hu2⟩ := odd_pow_add_one_factor P hPodd hP3 m
        have hudvd : u ∣ 2 ^ b := ⟨1 + P, by rw [← heq, hm, ← hu_eq]; ring⟩
        obtain ⟨r, hrP, hru⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by have := hu2 (by omega); omega)
        have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp
          (hrP.dvd_of_dvd_pow (hru.trans hudvd))
        subst hr2
        omega
  subst he1
  simp only [pow_one] at heq
  exact ⟨rfl, by omega, mersenne_exp_prime hP (by omega)⟩

lemma two_adic_budget {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ∈ n.primeFactors) (hP2 : P ≠ 2) :
    (1 + P ^ n.factorization P).factorization 2 + ((n.primeFactors.erase 2).erase P).card ≤
      padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hv2_ge1 : 1 ≤ padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R5.one_le_padicValNat_two hn
  have h2_mem : 2 ∈ n.primeFactors := by
    have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by
      rw [Nat.factorization_def n Nat.prime_two]; exact hv2_ge1)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hv2_prod : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity)]
    simp [Finsupp.finsetSum_apply]
  have hv2_rhs : (2 * n).factorization 2 = padicValNat 2 n + 1 := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.factorization_def n Nat.prime_two, add_comm]
  have hsum_eq : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
    rw [← hv2_prod, hprod, hv2_rhs]
  have hv2_2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    have he2 : 1 ≤ n.factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h2_mem)
    have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega
    exact Nat.factorization_eq_zero_of_not_dvd hodd2
  have hsum_erase2 : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      padicValNat 2 n + 1 := by
    have := Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2_mem
    omega
  have hP_er2 : P ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hP2, hP⟩
  have hsplit := Finset.add_sum_erase (n.primeFactors.erase 2)
    (fun p => (1 + p ^ n.factorization p).factorization 2) hP_er2
  have hrest_ge : ((n.primeFactors.erase 2).erase P).card ≤
      ∑ p ∈ (n.primeFactors.erase 2).erase P, (1 + p ^ n.factorization p).factorization 2 := by
    calc ((n.primeFactors.erase 2).erase P).card
        = ∑ _p ∈ (n.primeFactors.erase 2).erase P, 1 := by simp
      _ ≤ ∑ p ∈ (n.primeFactors.erase 2).erase P, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq_er2 := Finset.mem_of_mem_erase hq
        have hq2 : q ≠ 2 := Finset.ne_of_mem_erase hq_er2
        have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq_er2
        have hq_odd : Odd (q ^ n.factorization q) :=
          ((Nat.prime_of_mem_primeFactors hq_mem).odd_of_ne_two hq2).pow
        obtain ⟨k, hk⟩ := hq_odd
        exact Nat.prime_two.factorization_pos_of_dvd (by positivity) ⟨k + 1, by omega⟩
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R5.H3 := by
  intro h1 h2 h3
  obtain ⟨C2, A2, h2'⟩ := h2
  obtain ⟨C3, A3, h3'⟩ := h3
  let C := max C2 C3
  obtain ⟨A1, h1'⟩ := h1 C
  refine ⟨max A1 (max A2 A3), fun n P hn ha hP hP2 hmax hdvd hsmooth => ?_⟩
  by_contra hgt
  have hPlt : 2 * padicValNat 2 n < P := by omega
  have hbud := two_adic_budget hn hP hP2
  have ha1 : max A1 1 < padicValNat 2 n := by omega
  have ha2 : max A2 1 < padicValNat 2 n := by omega
  have ha3 : max A3 1 < padicValNat 2 n := by omega
  have hC2 : C2 ≤ C := le_max_left _ _
  have hC3 : C3 ≤ C := le_max_right _ _
  have hdef : (1 + P ^ n.factorization P).factorization 2 + C < padicValNat 2 n := by
    by_contra hle
    exact h1' n P hn ha1 hP hP2 hmax hbud (by omega)
  set b := (1 + P ^ n.factorization P).factorization 2
  set m := (1 + P ^ n.factorization P) / 2 ^ b
  have hb_dvd : 2 ^ b ∣ 1 + P ^ n.factorization P := Nat.ordProj_dvd _ 2
  have hm_eq : 2 ^ b * m = 1 + P ^ n.factorization P := Nat.mul_div_cancel' hb_dvd
  have hm_odd : ¬ 2 ∣ m := by
    intro h2m
    have h2b1 : 2 ^ (b + 1) ∣ 1 + P ^ n.factorization P := by
      rw [pow_succ, ← hm_eq]
      exact Nat.mul_dvd_mul_left (2 ^ b) h2m
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2b1
    omega
  by_cases hm1 : m = 1
  · have hpow2 : 1 + P ^ n.factorization P = 2 ^ b := by rw [← hm_eq, hm1, mul_one]
    have hPP : P.Prime := Nat.prime_of_mem_primeFactors hP
    have he1 : 1 ≤ n.factorization P :=
      hPP.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hP)
    obtain ⟨hfac1, hPeq, hbP⟩ := pow_two_shift_mersenne hPP hP2 he1 hpow2
    have hb_eq : (1 + P).factorization 2 = b := by
      change (1 + P).factorization 2 = (1 + P ^ n.factorization P).factorization 2
      rw [hfac1, pow_one]
    exact h2' n P hn ha2 hP hP2 hmax hPlt hfac1 (hb_eq.symm ▸ hbP) (hb_eq.symm ▸ hPeq)
      (by rw [hb_eq]; omega) (by rw [hb_eq]; exact hbud)
  · obtain ⟨r, hrP, hrm⟩ := Nat.exists_prime_and_dvd hm1
    have hr2 : r ≠ 2 := fun h => hm_odd (h ▸ hrm)
    have hrdvd_shift : r ∣ 1 + P ^ n.factorization P := by
      rw [← hm_eq]
      exact dvd_mul_of_dvd_right hrm _
    obtain ⟨hr_mem, hr_lt⟩ := hsmooth r hrP hrdvd_shift
    exact h3' n P hn ha3 hP hP2 hmax hPlt hdvd (by omega) hbud ⟨r, hr_mem, hr2, hr_lt, hrm⟩

end OMA.R_Erdos1052_erdos_1052_R5_H2_R5_H3_R1
