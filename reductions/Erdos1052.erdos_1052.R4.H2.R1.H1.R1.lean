import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1

/-!
# Mod-4 exponent tower splitting, `1 + q^2` algebraic lifting, and biquadratic mod-5 obstruction

Reduction `Erdos1052.erdos_1052.R4.H2.R1.H1.R1` of `Erdos1052.erdos_1052.R4.H2.R1.H1`
(uniform upper bound on the number of even-exponent repeated odd prime factors `q ^ e ∥ n`
of a unitary perfect number `n`).

Extending the parity dichotomy of `R4.H2.R1` one level up the 2-adic tower (`e % 4 = 2`
versus `4 ∣ e`), we prove unconditionally:
1. **Twice-odd exponent lifting (`one_add_sq_dvd_of_mod_four_eq_two`):**
   Whenever `Odd q` and `e % 4 = 2`, writing `e = 2 * (2 * m + 1)` gives an odd cofactor `t`
   with `1 + q ^ e = (1 + q ^ 2) * t`, so `1 + q ^ 2 ∣ 1 + q ^ e`.
2. **Biquadratic mod-5 obstruction (`not_five_dvd_one_add_pow_four_dvd`):**
   Whenever `4 ∣ e` (`4 ≤ e`), `q ^ e = (q ^ (e / 4)) ^ 4 ≡ 0, 1 (mod 5)` by Fermat's
   fourth-power congruence mod `5`, so `(1 + q ^ e) % 5 ∈ {1, 2}` and `¬ 5 ∣ 1 + q ^ e`
   (together with `¬ 3 ∣ 1 + q ^ e` and `(1 + q ^ e).factorization 2 = 1`).
3. **Global 2-adic prime-count cap (`odd_prime_card_le_two_val_succ`):**
   Every odd prime factor of a unitary perfect number `n` contributes at least one factor
   of `2` to `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`, proving
   `(n.primeFactors.erase 2).card ≤ n.factorization 2 + 1`.

This splits `R4.H2.R1.H1` cleanly into:
- `H1`: uniform bound on twice-odd-exponent repeated odd primes (`n.factorization q % 4 = 2`,
  carrying `1 + q ^ 2 ∣ 1 + q ^ n.factorization q`), and
- `H2`: uniform bound on biquadratic-or-higher repeated odd primes (`4 ≤ n.factorization q`
  and `4 ∣ n.factorization q`, carrying `¬ 5 ∣ 1 + q ^ n.factorization q`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1

open scoped BigOperators

lemma one_add_sq_dvd_of_mod_four_eq_two {q e : ℕ} (hq : Odd q) (he : e % 4 = 2) :
    (1 + q ^ 2) ∣ 1 + q ^ e := by
  have hexp : e = 2 * (2 * (e / 4) + 1) := by omega
  have hpow : q ^ e = (q ^ 2) ^ (2 * (e / 4) + 1) := by
    conv_lhs => rw [hexp, pow_mul]
  rw [hpow]
  obtain ⟨t, _, ht⟩ := OMA.R_Erdos1052_erdos_1052_R4_H2_R1.one_add_pow_odd_eq_mul_odd
    hq.pow ⟨e / 4, rfl⟩
  exact ⟨t, ht⟩

lemma not_five_dvd_one_add_pow_four_dvd (q : ℕ) {e : ℕ} (h4 : 4 ∣ e) :
    ¬ 5 ∣ 1 + q ^ e := by
  obtain ⟨m, rfl⟩ := h4
  have hpow : q ^ (4 * m) = (q ^ m) ^ 4 := by
    rw [mul_comm, pow_mul]
  rw [hpow]
  intro hd
  have h0 : (1 + (q ^ m) ^ 4) % 5 = 0 := Nat.mod_eq_zero_of_dvd hd
  have hmod4 : (q ^ m) ^ 4 % 5 = ((q ^ m % 5) ^ 4) % 5 := Nat.pow_mod (q ^ m) 4 5
  rw [Nat.add_mod, hmod4] at h0
  have hr : q ^ m % 5 = 0 ∨ q ^ m % 5 = 1 ∨ q ^ m % 5 = 2 ∨ q ^ m % 5 = 3 ∨ q ^ m % 5 = 4 := by
    omega
  rcases hr with h | h | h | h | h <;> rw [h] at h0 <;> omega

lemma odd_prime_card_le_two_val_succ {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  let T := n.primeFactors.erase 2
  have hsub : T ⊆ n.primeFactors := Finset.erase_subset 2 n.primeFactors
  have hdvd_T : 2 ^ T.card ∣ ∏ p ∈ T, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hp2, hp_pf⟩ := Finset.mem_erase.mp hp
    have hodd : Odd (p ^ n.factorization p) :=
      ((Nat.prime_of_mem_primeFactors hp_pf).odd_of_ne_two hp2).pow
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k + 1, by omega⟩
  have hdvd_2n : 2 ^ T.card ∣ 2 * n := by
    rw [← hbal]
    exact hdvd_T.trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization
    (Nat.mul_ne_zero (by decide) hpos.ne')).mp hdvd_2n
  rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hle
  dsimp only [T] at hle
  omega

/-- Uniform bound on twice-odd-exponent repeated odd prime factors (`v_q(n) % 4 = 2`),
carrying the algebraic divisor `1 + q ^ 2 ∣ 1 + q ^ v_q(n)` and 2-adic prime-count cap. -/
def H1 : Prop :=
  ∃ C₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ n.factorization q % 4 = 2 ∧
        (1 + q ^ 2) ∣ 1 + q ^ n.factorization q ∧
        (1 + q ^ n.factorization q).factorization 2 = 1 ∧
        ¬ 3 ∣ 1 + q ^ n.factorization q)).card ≤ C₁

/-- Uniform bound on biquadratic-or-higher repeated odd prime factors (`4 ≤ v_q(n)` and
`4 ∣ v_q(n)`), carrying both `¬ 3 ∣ 1 + q ^ v_q(n)` and `¬ 5 ∣ 1 + q ^ v_q(n)`. -/
def H2 : Prop :=
  ∃ C₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 4 ≤ n.factorization q ∧ 4 ∣ n.factorization q ∧
        (1 + q ^ n.factorization q).factorization 2 = 1 ∧
        ¬ 3 ∣ 1 + q ^ n.factorization q ∧
        ¬ 5 ∣ 1 + q ^ n.factorization q)).card ≤ C₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  refine ⟨C₁ + C₂, fun n hn => ?_⟩
  have hcap := odd_prime_card_le_two_val_succ hn
  let E₁ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ n.factorization q % 4 = 2 ∧
      (1 + q ^ 2) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      ¬ 3 ∣ 1 + q ^ n.factorization q)
  let E₂ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 4 ≤ n.factorization q ∧ 4 ∣ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      ¬ 3 ∣ 1 + q ^ n.factorization q ∧
      ¬ 5 ∣ 1 + q ^ n.factorization q)
  have hsub : n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
        (1 + q ^ n.factorization q).factorization 2 = 1 ∧
        ¬ 3 ∣ 1 + q ^ n.factorization q) ⊆ E₁ ∪ E₂ := by
    intro q hq
    obtain ⟨hq_pf, hq2, hge2, hev, hv2, hnot3⟩ := Finset.mem_filter.mp hq
    obtain ⟨m, hm⟩ := hev
    have hmod4 : n.factorization q % 4 = 2 ∨ 4 ∣ n.factorization q := by omega
    rcases hmod4 with hm2 | hd4
    · have hodd_q : Odd q := (Nat.prime_of_mem_primeFactors hq_pf).odd_of_ne_two hq2
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hq_pf, hq2, hge2, hm2, one_add_sq_dvd_of_mod_four_eq_two hodd_q hm2, hv2, hnot3⟩)
    · have hge4 : 4 ≤ n.factorization q := by omega
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hq_pf, hq2, hge4, hd4, hv2, hnot3, not_five_dvd_one_add_pow_four_dvd q hd4⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le E₁ E₂)
  exact hcard.trans (Nat.add_le_add (hC₁ n hn hcap) (hC₂ n hn hcap))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1
