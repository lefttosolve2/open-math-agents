import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R1

Credit: @cipherianable

Splits the 53 obstruction indices of `H1` into three structurally sharpened subcases using
`table3`, `kernel_balance`, and `one_add_pow_dvd_of_odd_mul`:

1. `H1` (the 6 even indices `[66, 110, 154, 286, 374, 418]`): every index is an odd multiple of `22`
   and of `2`, so `n.factorization 3 % 44 = 22`, `n.factorization 3 % 4 = 2`, `5 ∣ n`
   (from `5 ∣ 1 + 3^2 ∣ 1 + 3^e`), `∃ x ∈ ({7, 13, 3067, 5501, 570461} : Finset ℕ), x ∈ S`,
   and `k = 110 → 5 ∈ S`.
2. `H2` (the 30 odd indices divisible by `3`): every index is an odd multiple of `3`, so
   `n.factorization 3 % 6 = 3`, `7 ∣ n` (from `7 ∣ 1 + 3^3 ∣ 1 + 3^e`),
   `k ∈ [63, 105, 273, 483, 609, 777] → 7 ∈ S`, and `k = 105 → 4 ≤ S.card`
   (from the three pairwise disjoint forced rows `15`, `21`, `35`).
3. `H3` (the 17 remaining odd indices not divisible by `3`): proves `Odd (n.factorization 3)` and
   `k ∈ [175, 425, 595, 775, 805, 925, 1015, 1085, 1295] → 61 ∣ n`
   (from `61 ∣ 1 + 3^5 ∣ 1 + 3^e`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (kernel_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_dvd_of_isUnitaryPerfect
  one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1 (table3)

private theorem mod_of_odd_mul {e k d : ℕ} (he : e % (2 * k) = k)
    (hd : 2 * d ∣ 2 * k) (hdk : k % (2 * d) = d) : e % (2 * d) = d := by
  rw [← Nat.mod_mod_of_dvd e hd, he, hdk]

private theorem prime_dvd_n_of_dvd_one_add_three_pow {n q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3S : 3 ∈ S) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + 3 ^ n.factorization 3) : q ∣ n := by
  by_cases hqS : q ∈ S
  · exact (dvd_pow_self q (by decide : 2 ≠ 0)).trans ((hS q).mp hqS).2.2
  · have hn0 : n ≠ 0 := h.2.ne'
    have h2 : 2 ∣ n := two_dvd_of_isUnitaryPerfect h
    have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
      intro r hr hr2 hrS
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
      have hlt2 : ¬ 2 ≤ n.factorization r := fun hge =>
        hrS ((hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr hge⟩)
      omega
    have E := kernel_balance h h2 hs
    have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ S), p.Prime ∧ p ≠ 2 := by
      intro p hp
      have hm := Finset.mem_erase.mp (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors hm.2, hm.1⟩
    have hK : ∀ c : ℕ, c.Prime →
        c ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S), z ^ n.factorization z →
        c ∈ S := by
      intro c hc hcd
      obtain ⟨z, hz, hcz⟩ := (hc.prime.dvd_finsetProd_iff _).mp hcd
      have hzm := Finset.mem_filter.mp hz
      have hzp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hzm.1)
      have hcz' := hc.dvd_of_dvd_pow hcz
      rw [(Nat.prime_dvd_prime_iff_eq hc hzp).mp hcz']
      exact hzm.2
    have h3mem : 3 ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ?_⟩, h3S⟩
      exact ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hS 3).mp h3S).2.2, hn0⟩
    have hqK' : q ∣ ∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ S),
        (1 + z ^ n.factorization z) :=
      hd.trans (Finset.dvd_prod_of_mem (fun z => 1 + z ^ n.factorization z) h3mem)
    have hqP := (facts hP hK E).2.2.2.2.2.2.1 q hq hq2 hqS hqK'
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hqP).1)

private theorem four_le_card_of_105 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3S : 3 ∈ S) (h105 : n.factorization 3 % 210 = 105) : 4 ≤ S.card := by
  have ht := table3 h hS h3S
  have h15 : n.factorization 3 % 30 = 15 :=
    mod_of_odd_mul (k := 105) (d := 15) h105 (by decide) (by decide)
  have h21 : n.factorization 3 % 42 = 21 :=
    mod_of_odd_mul (k := 105) (d := 21) h105 (by decide) (by decide)
  have h35 : n.factorization 3 % 70 = 35 :=
    mod_of_odd_mul (k := 105) (d := 35) h105 (by decide) (by decide)
  obtain ⟨x, hxL, hxS⟩ := ht (15, [61, 31]) (by simp) h15
  obtain ⟨y, hyL, hyS⟩ := ht (21, [7]) (by simp) h21
  obtain ⟨z, hzL, hzS⟩ := ht (35, [547, 137, 374857981681, 2851, 23]) (by simp) h35
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL hyL hzL
  subst hyL
  have hsub : ({3, 7, x, z} : Finset ℕ) ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({3, 7, x, z} : Finset ℕ).card = 4 := by
    rcases hxL with rfl | rfl <;>
    rcases hzL with rfl | rfl | rfl | rfl | rfl <;> decide
  exact hcard ▸ Finset.card_le_card hsub

def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([66, 110, 154, 286, 374, 418] : List ℕ), n.factorization 3 % (2 * k) = k) →
    n.factorization 3 % 44 = 22 →
    n.factorization 3 % 4 = 2 →
    5 ∣ n →
    (∃ x ∈ ({7, 13, 3067, 5501, 570461} : Finset ℕ), x ∈ S) →
    (n.factorization 3 % 220 = 110 → 5 ∈ S) →
    n.primeFactors.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([
      45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333,
      345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221,
      1443] : List ℕ), n.factorization 3 % (2 * k) = k) →
    n.factorization 3 % 6 = 3 →
    7 ∣ n →
    ((∃ k ∈ ([63, 105, 273, 483, 609, 777] : List ℕ), n.factorization 3 % (2 * k) = k) → 7 ∈ S) →
    (n.factorization 3 % 210 = 105 → 4 ≤ S.card) →
    n.primeFactors.card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    3 ∈ S → 3 ≤ S.card →
    (∃ k ∈ ([
      175, 391, 425, 493, 595, 629, 713, 775, 805, 851, 899, 925, 1015, 1073,
      1085, 1147, 1295] : List ℕ), n.factorization 3 % (2 * k) = k) →
    Odd (n.factorization 3) →
    ((∃ k ∈ ([175, 425, 595, 775, 805, 925, 1015, 1085, 1295] : List ℕ),
      n.factorization 3 % (2 * k) = k) → 61 ∣ n) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩ ⟨K3, hK3⟩
  refine ⟨max K1 (max K2 K3), ?_⟩
  intro n hn S hS h3S hcard ⟨k, hk, he⟩
  have hpart : k ∈ ([66, 110, 154, 286, 374, 418] : List ℕ) ∨
      k ∈ ([
        45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333,
        345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221,
        1443] : List ℕ) ∨
      k ∈ ([
        175, 391, 425, 493, 595, 629, 713, 775, 805, 851, 899, 925, 1015, 1073,
        1085, 1147, 1295] : List ℕ) :=
    (by decide : ∀ k ∈ ([
      45, 63, 66, 75, 99, 105, 110, 117, 153, 154, 165, 175, 195, 207, 255, 261,
      273, 279, 286, 333, 345, 374, 391, 418, 425, 429, 435, 465, 483, 493, 555,
      595, 609, 629, 663, 713, 759, 775, 777, 805, 851, 899, 925, 957, 1015,
      1073, 1085, 1131, 1147, 1209, 1221, 1295, 1443] : List ℕ),
      k ∈ ([66, 110, 154, 286, 374, 418] : List ℕ) ∨
      k ∈ ([
        45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333,
        345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221,
        1443] : List ℕ) ∨
      k ∈ ([
        175, 391, 425, 493, 595, 629, 713, 775, 805, 851, 899, 925, 1015, 1073,
        1085, 1147, 1295] : List ℕ)) k hk
  rcases hpart with h1 | h2 | h3
  · have h22div : 2 * 22 ∣ 2 * k ∧ k % (2 * 22) = 22 :=
      (by decide : ∀ k ∈ ([66, 110, 154, 286, 374, 418] : List ℕ),
        2 * 22 ∣ 2 * k ∧ k % (2 * 22) = 22) k h1
    have hm22 : n.factorization 3 % 44 = 22 := mod_of_odd_mul he h22div.1 h22div.2
    have hm2 : n.factorization 3 % 4 = 2 :=
      mod_of_odd_mul (k := 22) (d := 2) hm22 (by decide) (by decide)
    have h5n : 5 ∣ n := prime_dvd_n_of_dvd_one_add_three_pow hn hS h3S (by norm_num) (by decide)
      ((by decide : 5 ∣ 1 + 3 ^ 2).trans (one_add_pow_dvd_of_odd_mul hm2))
    have hx22 : ∃ x ∈ ({7, 13, 3067, 5501, 570461} : Finset ℕ), x ∈ S := by
      obtain ⟨x, hxL, hxS⟩ := table3 hn hS h3S (22, [5501, 570461, 3067, 13, 7]) (by simp) hm22
      refine ⟨x, ?_, hxS⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hxL with rfl | rfl | rfl | rfl | rfl <;> omega
    have h110 : n.factorization 3 % 220 = 110 → 5 ∈ S := by
      intro he110
      have hm10 : n.factorization 3 % 20 = 10 :=
        mod_of_odd_mul (k := 110) (d := 10) he110 (by decide) (by decide)
      obtain ⟨x, hxL, hxS⟩ := table3 hn hS h3S (10, [5]) (by simp) hm10
      simp only [List.mem_singleton] at hxL
      exact hxL ▸ hxS
    exact (hK1 n hn S hS h3S hcard ⟨k, h1, he⟩ hm22 hm2 h5n hx22 h110).trans (le_max_left _ _)
  · have h3div : 2 * 3 ∣ 2 * k ∧ k % (2 * 3) = 3 :=
      (by decide : ∀ k ∈ ([
        45, 63, 75, 99, 105, 117, 153, 165, 195, 207, 255, 261, 273, 279, 333,
        345, 429, 435, 465, 483, 555, 609, 663, 759, 777, 957, 1131, 1209, 1221,
        1443] : List ℕ), 2 * 3 ∣ 2 * k ∧ k % (2 * 3) = 3) k h2
    have hm3 : n.factorization 3 % 6 = 3 := mod_of_odd_mul he h3div.1 h3div.2
    have h7n : 7 ∣ n := prime_dvd_n_of_dvd_one_add_three_pow hn hS h3S (by norm_num) (by decide)
      ((by decide : 7 ∣ 1 + 3 ^ 3).trans (one_add_pow_dvd_of_odd_mul hm3))
    have h7S : (∃ j ∈ ([63, 105, 273, 483, 609, 777] : List ℕ),
        n.factorization 3 % (2 * j) = j) → 7 ∈ S := by
      rintro ⟨j, hj, hej⟩
      have h21div : 2 * 21 ∣ 2 * j ∧ j % (2 * 21) = 21 :=
        (by decide : ∀ j ∈ ([63, 105, 273, 483, 609, 777] : List ℕ),
          2 * 21 ∣ 2 * j ∧ j % (2 * 21) = 21) j hj
      have hm21 : n.factorization 3 % 42 = 21 := mod_of_odd_mul hej h21div.1 h21div.2
      obtain ⟨x, hxL, hxS⟩ := table3 hn hS h3S (21, [7]) (by simp) hm21
      simp only [List.mem_singleton] at hxL
      exact hxL ▸ hxS
    have h105 : n.factorization 3 % 210 = 105 → 4 ≤ S.card := four_le_card_of_105 hn hS h3S
    exact (hK2 n hn S hS h3S hcard ⟨k, h2, he⟩ hm3 h7n h7S h105).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have h1div : 2 * 1 ∣ 2 * k ∧ k % (2 * 1) = 1 :=
      (by decide : ∀ k ∈ ([
        175, 391, 425, 493, 595, 629, 713, 775, 805, 851, 899, 925, 1015, 1073,
        1085, 1147, 1295] : List ℕ), 2 * 1 ∣ 2 * k ∧ k % (2 * 1) = 1) k h3
    have hm1 : n.factorization 3 % 2 = 1 := mod_of_odd_mul he h1div.1 h1div.2
    have hodd : Odd (n.factorization 3) := Nat.odd_iff.mpr hm1
    have h61 : (∃ j ∈ ([175, 425, 595, 775, 805, 925, 1015, 1085, 1295] : List ℕ),
        n.factorization 3 % (2 * j) = j) → 61 ∣ n := by
      rintro ⟨j, hj, hej⟩
      have h5div : 2 * 5 ∣ 2 * j ∧ j % (2 * 5) = 5 :=
        (by decide : ∀ j ∈ ([175, 425, 595, 775, 805, 925, 1015, 1085, 1295] : List ℕ),
          2 * 5 ∣ 2 * j ∧ j % (2 * 5) = 5) j hj
      have hm5 : n.factorization 3 % 10 = 5 := mod_of_odd_mul hej h5div.1 h5div.2
      exact prime_dvd_n_of_dvd_one_add_three_pow hn hS h3S (by norm_num) (by decide)
        ((by decide : 61 ∣ 1 + 3 ^ 5).trans (one_add_pow_dvd_of_odd_mul hm5))
    exact (hK3 n hn S hS h3S hcard ⟨k, h3, he⟩ hodd h61).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
