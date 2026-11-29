import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1

Credit: @cipherianable

Splits `H3.R3.H1` (odd `padicValNat 2 n`, `3 ∣ 2^a + 1`, `3 ∣ n`, `|S| ≥ 2` non-admissible)
by whether `3 ∈ S` and the parity of `n.factorization 3`:

1. `H1` (`3 ∉ S`, i.e., `n.factorization 3 = 1`): since `3 ∣ 2^a + 1` consumes the unique factor
   of `3` in `2 * n`, we prove `¬ 3 ∣ padicValNat 2 n` (else `9 ∣ 2^a + 1 ∣ 2 * n`), every
   `p ∈ n.primeFactors` with `p ≠ 2` and `p % 3 = 2` satisfies `p ∈ S ∧ Even (n.factorization p)`,
   and every simple prime `p > 3` of `n` satisfies `p % 3 = 1`.
2. `H2` (`3 ∈ S ∧ Even (n.factorization 3)`): proves `2 ≤ n.factorization 3` and the exact 2-adic
   contribution `(1 + 3 ^ n.factorization 3).factorization 2 = 1` (since `1 + 3^(2k) ≡ 2 mod 4`).
3. `H3` (`3 ∈ S ∧ Odd (n.factorization 3)`): proves `3 ≤ n.factorization 3` and the exact 2-adic
   contribution `(1 + 3 ^ n.factorization 3).factorization 2 = 2` (since `1 + 3^(2k+1) ≡ 4 mod 8`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect
  one_add_pow_dvd_of_odd_mul)

private theorem fac2_one_add_three_pow_even {e : ℕ} (he : Even e) :
    (1 + 3 ^ e).factorization 2 = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hne : 1 + 3 ^ (k + k) ≠ 0 := by positivity
  have hmod : (1 + 3 ^ (k + k)) % 4 = 2 := by
    rw [← two_mul, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have hge1 : 1 ≤ (1 + 3 ^ (k + k)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by omega)
  have hlt2 : ¬ 2 ≤ (1 + 3 ^ (k + k)).factorization 2 := fun h2 => by
    have hd4 : 4 ∣ 1 + 3 ^ (k + k) := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h2
    omega
  omega

private theorem fac2_one_add_three_pow_odd {e : ℕ} (he : Odd e) :
    (1 + 3 ^ e).factorization 2 = 2 := by
  obtain ⟨k, rfl⟩ := he
  have hne : 1 + 3 ^ (2 * k + 1) ≠ 0 := by positivity
  have hmod : (1 + 3 ^ (2 * k + 1)) % 8 = 4 := by
    rw [pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hge2 : 2 ≤ (1 + 3 ^ (2 * k + 1)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp (by omega)
  have hlt3 : ¬ 3 ≤ (1 + 3 ^ (2 * k + 1)).factorization 2 := fun h3 => by
    have hd8 : 8 ∣ 1 + 3 ^ (2 * k + 1) := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h3
    omega
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    n.factorization 3 = 1 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 → p ∈ S ∧ Even (n.factorization p)) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∈ S → 2 ≤ n.factorization 3 → Even (n.factorization 3) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∈ S → 3 ≤ n.factorization 3 → Odd (n.factorization 3) →
    (1 + 3 ^ n.factorization 3).factorization 2 = 2 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hcard hna ha1 haodd hsum h3seed h3n h5seed
  have hn0 : n ≠ 0 := hn.2.ne'
  by_cases h3S : 3 ∈ S
  · have h3ge2 : 2 ≤ n.factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp ((hS 3).mp h3S).2.2
    rcases Nat.even_or_odd (n.factorization 3) with he3 | ho3
    · exact (hA2 n hn S hS hcard hna ha1 haodd hsum h3seed h5seed h3S h3ge2 he3
        (fac2_one_add_three_pow_even he3)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h3ge3 : 3 ≤ n.factorization 3 := by
        obtain ⟨k, hk⟩ := ho3
        omega
      exact (hA3 n hn S hS hcard hna ha1 haodd hsum h3seed h5seed h3S h3ge3 ho3
        (fac2_one_add_three_pow_odd ho3)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have h3fac1 : n.factorization 3 = 1 := by
      have hpos := Nat.prime_three.factorization_pos_of_dvd hn0 h3n
      have hlt2 : ¬ 2 ≤ n.factorization 3 := fun h2 =>
        h3S ((hS 3).mpr ⟨Nat.prime_three, by decide,
          (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
      omega
    have hprod := prod_eq_two_mul hn
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
    have h9not : ¬ 9 ∣ 2 * n := by
      intro h9
      have hcop : Nat.Coprime 9 2 := by decide
      have h9n : 3 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h9
      exact h3S ((hS 3).mpr ⟨Nat.prime_three, by decide, h9n⟩)
    have hnot3a : ¬ 3 ∣ padicValNat 2 n := by
      intro h3a
      obtain ⟨k, hk⟩ := h3a
      have hkodd : Odd k := (Nat.odd_mul.mp (hk ▸ haodd)).2
      obtain ⟨t, rfl⟩ := hkodd
      have hmod6 : padicValNat 2 n % (2 * 3) = 3 := by omega
      have h9seed : 9 ∣ 1 + 2 ^ padicValNat 2 n :=
        (by decide : 9 ∣ 1 + 2 ^ 3).trans (one_add_pow_dvd_of_odd_mul hmod6)
      rw [← Nat.factorization_def n Nat.prime_two] at h9seed
      have hd2n : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
        rw [← hprod]
        exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
      exact h9not (h9seed.trans hd2n)
    have hmod2 : ∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 → p ∈ S ∧ Even (n.factorization p) := by
      intro p hp hp2 hp3
      have heven : Even (n.factorization p) := by
        by_contra hnot
        have hop : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hnot
        have h3p : 3 ∣ 1 + p ^ n.factorization p := by
          have hd : p + 1 ∣ p ^ n.factorization p + 1 := by
            simpa using hop.nat_add_dvd_pow_add_pow p 1
          exact (by omega : 3 ∣ p + 1).trans (by simpa [add_comm] using hd)
        have hpair : ({2, p} : Finset ℕ) ⊆ n.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hmul : (1 + 2 ^ n.factorization 2) * (1 + p ^ n.factorization p) ∣ 2 * n := by
          rw [← hprod, ← Finset.prod_pair (f := fun q => 1 + q ^ n.factorization q) hp2.symm]
          exact Finset.prod_dvd_prod_of_subset _ _ _ hpair
        have h3a' : 3 ∣ 1 + 2 ^ n.factorization 2 := by
          rw [Nat.factorization_def n Nat.prime_two, add_comm]
          exact h3seed
        exact h9not ((mul_dvd_mul h3a' h3p).trans hmul)
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
      have hge2 : 2 ≤ n.factorization p := by
        obtain ⟨k, hk⟩ := heven
        omega
      exact ⟨(hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr hge2⟩, heven⟩
    have hsimp1 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1 := by
      intro p hp hp2 hp3 hpS
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hnd3 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h).symm
      by_contra hne1
      have hpmod2 : p % 3 = 2 := by omega
      exact hpS (hmod2 p hp hp2 hpmod2).1
    exact (hA1 n hn S hS hcard hna ha1 haodd hsum h3seed h5seed h3fac1 hnot3a hmod2 hsimp1).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1
