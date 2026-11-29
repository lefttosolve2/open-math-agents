import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R2.H1
-- Credit: @proxical

-- The admissibility bound fixes the kernel in the 13-divisible case.
-- Multipliers 23 and 43 yield extra repeated primes from the Fermat factors.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2 (dvd_odd_mul_64 dvd_pow_add_one_zmod
  prime_274177 prime_67280421310721 prime_dvd_pow_eq zmod_ne_one)

private lemma kernel_card_of_3329 {S : Finset ℕ} (h3329 : 3329 ∈ S)
    (hsize : ∀ z ∈ S, S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 3 := by
  have hcast : ∀ z ∈ S, (S.card : ℚ) + 3 ≤ z := fun z hz => by
    exact_mod_cast hsize z hz
  have hpos : ∀ z ∈ S, 0 < (z : ℚ) - 2 - (S.card : ℚ) := fun z hz => by
    linarith [hcast z hz]
  have hfactor : ∀ z ∈ S, (1 : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) :=
    fun z hz => by
      rw [le_div_iff₀ (hpos z hz)]
      linarith [hcast z hz]
  have hsingle := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun z : ℕ => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))
    (Finset.singleton_subset_iff.mpr h3329)
    (fun z hz => by
      rw [Finset.mem_singleton] at hz
      subst z
      exact le_trans zero_le_one (hfactor 3329 h3329))
    (fun z hz _ => hfactor z hz)
  rw [Finset.prod_singleton] at hsingle
  have hterm := hsingle.trans hprod
  rw [div_le_iff₀ (hpos 3329 h3329)] at hterm
  by_contra hlarge
  have hfour : (4 : ℚ) ≤ (S.card : ℚ) := by
    exact_mod_cast (show 4 ≤ S.card by omega)
  linarith

private lemma repeated_of_seed {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 2100 ≤ z)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpseed : p ∣ 2 ^ padicValNat 2 n + 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2100) (hqabsent : ¬ q ∣ n)
    (hqsucc : q ∣ p + 1) : p ∈ S := by
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, -, -, -, -, -, -⟩ := facts hP hK E
  by_contra hpS
  have hpP := S5 p hp hp2 hpS hpseed
  have hqP := S1 q hq hq2 (big_notMem hmin hqlt) p hpP hqsucc
  exact hqabsent ((hmem q).mp hqP).2.2.1

private lemma prime_264961 : Nat.Prime 264961 := by
  apply lucas_primality 264961 (39 : ZMod 264961)
  · reduce_mod_char
  · intro q hq hqd
    have hfac : 264961 - 1 = 2 ^ 8 * 3 ^ 2 * 5 * 23 := by norm_num
    rw [hfac] at hqd
    rcases hq.dvd_mul.mp hqd with hrest | h23
    · rcases hq.dvd_mul.mp hrest with hpowers | h5
      · rcases hq.dvd_mul.mp hpowers with h2 | h3
        · have hq2 : q = 2 := prime_dvd_pow_eq hq (by norm_num) h2
          subst q
          have hmod : (39 : ZMod 264961) ^ ((264961 - 1) / 2) = 264960 := by
            reduce_mod_char
          rw [hmod]
          exact zmod_ne_one (by norm_num) (by norm_num)
        · have hq3 : q = 3 := prime_dvd_pow_eq hq (by norm_num) h3
          subst q
          have hmod : (39 : ZMod 264961) ^ ((264961 - 1) / 3) = 74060 := by
            reduce_mod_char
          rw [hmod]
          exact zmod_ne_one (by norm_num) (by norm_num)
      · have hq5 : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h5
        subst q
        have hmod : (39 : ZMod 264961) ^ ((264961 - 1) / 5) = 191040 := by
          reduce_mod_char
        rw [hmod]
        exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq23 : q = 23 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h23
      subst q
      have hmod : (39 : ZMod 264961) ^ ((264961 - 1) / 23) = 162537 := by
        reduce_mod_char
      rw [hmod]
      exact zmod_ne_one (by norm_num) (by norm_num)

private lemma prime_176129 : Nat.Prime 176129 := by
  apply lucas_primality 176129 (3 : ZMod 176129)
  · reduce_mod_char
  · intro q hq hqd
    have hfac : 176129 - 1 = 2 ^ 12 * 43 := by norm_num
    rw [hfac] at hqd
    rcases hq.dvd_mul.mp hqd with h2 | h43
    · have hq2 : q = 2 := prime_dvd_pow_eq hq (by norm_num) h2
      subst q
      have hmod : (3 : ZMod 176129) ^ ((176129 - 1) / 2) = 176128 := by
        reduce_mod_char
      rw [hmod]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have hq43 : q = 43 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h43
      subst q
      have hmod : (3 : ZMod 176129) ^ ((176129 - 1) / 43) = 96147 := by
        reduce_mod_char
      rw [hmod]
      exact zmod_ne_one (by norm_num) (by norm_num)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    13 ∣ padicValNat 2 n → S = {3329, 274177, 67280421310721} →
    Even (n.factorization 3329) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    ¬ 13 ∣ padicValNat 2 n → 23 ∣ padicValNat 2 n → 11777 ∈ S → 264961 ∈ S →
    Even (n.factorization 11777) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    ¬ 13 ∣ padicValNat 2 n → ¬ 23 ∣ padicValNat 2 n → 43 ∣ padicValNat 2 n →
    176129 ∈ S → Even (n.factorization 176129) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ^ 2 ∣ n → Even (n.factorization 67280421310721) → 3 ≤ S.card →
    ¬ 3 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 286721 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (7 ∣ padicValNat 2 n → 1489153 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    (13 ∣ padicValNat 2 n → 3329 ^ 2 ∣ n) →
    (17 ∣ padicValNat 2 n → 544001 ^ 2 ∣ n ∧ 4 ≤ S.card) →
    ¬ 13 ∣ padicValNat 2 n → ¬ 23 ∣ padicValNat 2 n → ¬ 43 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
    h223 h991 h1783 h48 hthick hc2 h128 h274 hF6 hF6e hc3 hnot3 h5a h7a h13a h17a
  have hSprime : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hEven : ∀ z ∈ S, z % 3 = 2 → Even (n.factorization z) :=
    (hres S subset_rfl hSprime hadm2).2
  have hmin := adm_ge_2100 hSprime hadm2
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h13abs : ¬ 13 ∣ n := by
    intro hdiv
    have hchoice := hl 13 (by norm_num) hdiv (by norm_num)
    norm_num at hchoice
  have h17abs : ¬ 17 ∣ n := by
    intro hdiv
    have hchoice := hl 17 (by norm_num) hdiv (by norm_num)
    norm_num at hchoice
  have h103abs : ¬ 103 ∣ n := by
    intro hdiv
    have hchoice := hl 103 (by norm_num) hdiv (by norm_num)
    norm_num at hchoice
  by_cases h13 : 13 ∣ padicValNat 2 n
  · have h3329S : 3329 ∈ S := (hS 3329).mpr ⟨by norm_num, by decide, h13a h13⟩
    have h274S : 274177 ∈ S := (hS 274177).mpr ⟨prime_274177, by decide, h274⟩
    have hF6S : 67280421310721 ∈ S := (hS 67280421310721).mpr
      ⟨prime_67280421310721, by decide, hF6⟩
    have hsub : ({3329, 274177, 67280421310721} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard := kernel_card_of_3329 h3329S (fun z hz => (hadm1 z hz).2) hadm2
    have htriple : ({3329, 274177, 67280421310721} : Finset ℕ).card = 3 := by decide
    have hshape : S = {3329, 274177, 67280421310721} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [htriple]; exact hcard)).symm
    exact (hA n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hthick hc2 h128 h274 hF6 hF6e hc3 hnot3 h5a h7a h13a h17a
      h13 hshape (hEven 3329 h3329S (by decide))).trans
        ((le_max_left A B).trans (le_max_left _ _))
  by_cases h23 : 23 ∣ padicValNat 2 n
  · have h11777d : 11777 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 23) h128 (by decide) h23
        (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h264961d : 264961 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 23) h128 (by decide) h23
        (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h11777S := repeated_of_seed h h2 hS hmin (by norm_num) (by decide) h11777d
      (by norm_num) (by decide) (by decide) h13abs (by decide)
    have h264961S := repeated_of_seed h h2 hS hmin prime_264961 (by decide) h264961d
      (by norm_num) (by decide) (by decide) h17abs (by decide)
    exact (hB n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hthick hc2 h128 h274 hF6 hF6e hc3 hnot3 h5a h7a h13a h17a
      h13 h23 h11777S h264961S (hEven 11777 h11777S (by decide))).trans
        ((le_max_right A B).trans (le_max_left _ _))
  by_cases h43 : 43 ∣ padicValNat 2 n
  · have h176129d : 176129 ∣ 2 ^ padicValNat 2 n + 1 :=
      dvd_odd_mul_64 (q := 43) h128 (by decide) h43
        (dvd_pow_add_one_zmod (by reduce_mod_char))
    have h176129S := repeated_of_seed h h2 hS hmin prime_176129 (by decide) h176129d
      (by norm_num) (by decide) (by decide) h103abs (by decide)
    exact (hC n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hthick hc2 h128 h274 hF6 hF6e hc3 hnot3 h5a h7a h13a h17a
      h13 h23 h43 h176129S (hEven 176129 h176129S (by decide))).trans
        ((le_max_left C D).trans (le_max_right _ _))
  exact (hD n h hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hl
      h223 h991 h1783 h48 hthick hc2 h128 h274 hF6 hF6e hc3 hnot3 h5a h7a h13a h17a
    h13 h23 h43).trans ((le_max_right C D).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R2_H1_R1
