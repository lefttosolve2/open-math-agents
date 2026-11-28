import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R3
-- Substantive depth-5 reduction of H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- (unique repeated odd prime 5 with v5(n) = 4, a = padicValNat 2 n = 2 mod 4, 128 <= a,
--  no prime 7..420 divides a, and 15, 25, 27 do not divide a).
--
-- Proved unconditionally in main:
-- 1. 5 | a is completely eliminated: 2^10 + 1 = 25 * 41 forces the closed set {3, 7, 41, 79, 157, 313}
--    and consumes 3 of the 4 factors of 5, giving total weight <= 1.9255 < 2.
-- 2. 9 | a (with a >= 128) is completely eliminated (proving Wall's a = 18 is unique among all 9 | a):
--    2^18 + 1 = 5 * 13 * 37 * 109 forces Wall's closed 10-prime set W and exhausts all 4 factors of 5,
--    yielding total weight <= 1.9999996 < 2.
-- 3. In the 3 | a branch (a % 36 in {6, 30}), forces {3, 7, 13, 79, 157, 313} | n and (11 | n or 19 | n).
-- 4. In the not (3 | a) branch (with not (5 | a) already proved), forces {3, 7, 79, 157, 313} | n
--    unconditionally and proves at least two of {11, 13, 19} divide n (killing each missing pair via
--    sharpened parent trees and the 5-leaf budget: <= 1.9364, <= 1.9157, <= 1.9611 < 2).
-- Splits cleanly into 4 disjoint subcases H1..H4.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound fiber_bound
  two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup kill_v5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- H1: 3 | a (a % 36 in {6, 30}, 5 | a and 9 | a eliminated), {3, 7, 13, 79, 157, 313} | n, 11 | n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    (padicValNat 2 n % 36 = 6 ∨ padicValNat 2 n % 36 = 30) → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ p ∈ ({3, 7, 13, 79, 157, 313} : Finset ℕ), p ∣ n) →
    11 ∣ n →
    padicValNat 2 n ≤ A

-- H2: 3 | a (a % 36 in {6, 30}), {3, 7, 13, 79, 157, 313} | n, not (11 | n), 19 | n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    (padicValNat 2 n % 36 = 6 ∨ padicValNat 2 n % 36 = 30) → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 5 ∣ padicValNat 2 n →
    (∀ p ∈ ({3, 7, 13, 79, 157, 313} : Finset ℕ), p ∣ n) →
    ¬ 11 ∣ n → 19 ∣ n →
    padicValNat 2 n ≤ A

-- H3: not (3 | a), not (5 | a), a % 4 = 2, {3, 7, 79, 157, 313} | n, 19 | n, (11 | n or 13 | n).
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∣ n) →
    19 ∣ n → (11 ∣ n ∨ 13 ∣ n) →
    padicValNat 2 n ≤ A

-- H4: not (3 | a), not (5 | a), a % 4 = 2, {3, 7, 11, 13, 79, 157, 313} | n, not (19 | n).
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 420 → ¬ q ∣ padicValNat 2 n) →
    ¬ 3 ∣ padicValNat 2 n → ¬ 5 ∣ padicValNat 2 n →
    (∀ p ∈ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ), p ∣ n) →
    ¬ 19 ∣ n →
    padicValNat 2 n ≤ A

/-- Membership in `P` equals divisibility for odd primes other than `5`. -/
theorem mem_P_iff_dvd {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) ↔ q ∣ n := by
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨-, -, hd, -⟩, -⟩; exact hd
  · intro hd; exact ⟨⟨hq2, hq, hd, hn⟩, hq5⟩

/-- Stripping a subset `F ⊆ P` from the `z = 5, e = 4` balance equation. -/
theorem strip_subset {m : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    (2 ^ m + 1) * ((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (5 ^ 4 * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

/-- Prime divisors of `5 ^ 4 * ∏ p ∈ F, p` lie in `insert 5 F` when `F` consists of primes. -/
theorem hK_strip {F : Finset ℕ} (hFp : ∀ p ∈ F, p.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ 5 ^ 4 * ∏ p ∈ F, p → c ∈ insert 5 F := by
  intro c hc hd
  rcases (hc.dvd_mul).mp hd with h5 | hF
  · have heq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow h5)
    subst heq
    exact Finset.mem_insert_self 5 F
  · obtain ⟨p, hpF, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hF
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hFp p hpF)).mp hcp
    subst heq
    exact Finset.mem_insert_of_mem hpF

/-- Bounding `(1 + 1 / c) * wp` from a lower bound `N ≤ p`. -/
theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc := by
  exact (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

/-- Numeric close for `128 ≤ m` (using `1 / 2^m ≤ 1 / 2^30`). -/
theorem close_128 {m : ℕ} {KK R : ℚ} (hm : 128 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 30) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 30 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 30) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

/-- Forced chain from `1 + 5 ^ 4 = 2 * 313`: `{79, 157, 313} ⊆ P`, all closed in `P \ {79, 157, 313}`. -/
theorem forced_e4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p) :
    313 ∈ P ∧ 157 ∈ P ∧ 79 ∈ P ∧
      (∀ p ∈ P, ¬ 313 ∣ p + 1) ∧
      (∀ p ∈ P, 157 ∣ p + 1 → p = 313) ∧
      (∀ p ∈ P, 79 ∣ p + 1 → p = 157) := by
  obtain ⟨F1, -, F3, -, -, -, F7, F8⟩ := facts hP (hK5 4) E
  have h313 : 313 ∈ P := F7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h313cl : ∀ p ∈ P, ¬ 313 ∣ p + 1 := F8 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 : 157 ∈ P := F1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h157u : ∀ p ∈ P, 157 ∣ p + 1 → p = 313 := fun p hp hd =>
    F3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
  have h79 : 79 ∈ P := F1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have h79u : ∀ p ∈ P, 79 ∣ p + 1 → p = 157 := fun p hp hd =>
    F3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
  exact ⟨h313, h157, h79, h313cl, h157u, h79u⟩

/-- Case 1: `5 ∣ a` (with `a % 4 = 2`, `128 ≤ a`) is impossible.
`2^10 + 1 = 25 * 41` forces closed `{3, 7, 41, 79, 157, 313}` and uses 3 of 4 factors of 5. -/
theorem kill_five_dvd_a {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 128 ≤ m) (h5m : 5 ∣ m) : False := by
  classical
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP (hK5 4) E
  obtain ⟨h313, h157, h79, h313cl, h157u, h79u⟩ := forced_e4 hP E
  have h10 : 2 ^ 10 + 1 ∣ 2 ^ m + 1 := tpd (mod_of_dvd_two_mod_four h5m (by norm_num) h4)
  have h25 : 25 ∣ 2 ^ m + 1 := (by norm_num : 25 ∣ 2 ^ 10 + 1).trans h10
  have h41d : 41 ∣ 2 ^ m + 1 := (by norm_num : 41 ∣ 2 ^ 10 + 1).trans h10
  have h41 : 41 ∈ P := F2 41 (by norm_num) (by norm_num) (by decide) h41d
  have h41cl : ∀ p ∈ P, ¬ 41 ∣ p + 1 := F4 41 (by norm_num) (by norm_num) (by decide) h41d
  have h3 : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by decide) 41 h41 (by norm_num)
  have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 41 := fun p hp hd =>
    F3 3 Nat.prime_three (by norm_num) (by decide) p hp 41 h41 hd (by norm_num)
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 41 h41 (by norm_num)
  have h7u : ∀ p ∈ P, 7 ∣ p + 1 → p = 41 := fun p hp hd =>
    F3 7 (by norm_num) (by norm_num) (by decide) p hp 41 h41 hd (by norm_num)
  set F : Finset ℕ := {3, 7, 41, 79, 157, 313}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hK0 : 0 < 5 ^ 4 * ∏ p ∈ F, p := by decide
  let β : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip hFp) hK0 hE' β
    (fun p hp => ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩)
    (fun _ _ _ _ _ _ hne => absurd rfl hne)
  have hleaf5 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := by
    intro q hq c hc h2 hd
    have hqPF := hLP' hq
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hqPF
    have hmem := hLleaf q hq c hc h2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem hqF
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (h3u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd (h7u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd hd (h41cl q hqP)
    · exact absurd (h79u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd (h157u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd hd (h313cl q hqP)
  have h3not : 3 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
  have h7not : 7 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
  have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤ (16 / 15 * (64 / 63)) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 7 then 1 else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxPF := hLP' (Finset.mem_filter.mp hx).1
      have hne : ¬ (x = 3 ∨ x = 7) := by rintro (rfl | rfl) <;> contradiction
      simp [β', hne]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, h5⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => h5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxPF := hLP' (Finset.mem_filter.mp hx).1
        have hne : ¬ (x = 3 ∨ x = 7) := by rintro (rfl | rfl) <;> contradiction
        simp only [β', if_neg hne]
        exact ⟨by
          have h2 : (2 : ℚ) ≤ x := by exact_mod_cast (hP' x hxPF).1.two_le
          exact div_pos (by linarith) (by linarith), le_refl _⟩)
      (by simp [β', β]; norm_num)
    simpa [β', β, show ((31 : ℚ) + 1) / (31 - 1) = 16 / 15 by norm_num,
      show ((127 : ℚ) + 1) / (127 - 1) = 64 / 63 by norm_num] using h
  -- At most one 5-leaf in L, and any 5-leaf is at least 19.
  have hcard : (L.filter (fun x => 5 ∣ x + 1)).card ≤ 1 := by
    by_contra hgt
    obtain ⟨q1, hq1, q2, hq2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.filter (fun x => 5 ∣ x + 1)).card)
    obtain ⟨hq1L, h51⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hq2L, h52⟩ := Finset.mem_filter.mp hq2
    have hq1P : q1 ∈ P := (Finset.mem_sdiff.mp (hLP' hq1L)).1
    have hq2P : q2 ∈ P := (Finset.mem_sdiff.mp (hLP' hq2L)).1
    have hq1_79 : q1 ≠ 79 := fun he => (Finset.mem_sdiff.mp (hLP' hq1L)).2 (by simp [F, he])
    have hq2_79 : q2 ≠ 79 := fun he => (Finset.mem_sdiff.mp (hLP' hq2L)).2 (by simp [F, he])
    refine kill_v5 hP h5P E h25 (F := {79, q1, q2}) ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · rw [Finset.prod_insert (by simp [hq1_79.symm, hq2_79.symm]),
          Finset.prod_insert (by simp [hne]), Finset.prod_singleton]
      have h5_79 : 5 ∣ 79 + 1 := by norm_num
      have hprod : 5 ^ 5 ∣ 25 * (1 + 5 ^ 4) * ((79 + 1) * ((q1 + 1) * (q2 + 1))) := by
        have h1 : 5 ^ 3 ∣ (79 + 1) * ((q1 + 1) * (q2 + 1)) := by
          rw [show (5 : ℕ) ^ 3 = 5 * (5 * 5) by norm_num]
          exact mul_dvd_mul h5_79 (mul_dvd_mul h51 h52)
        have h2 : 5 ^ 2 * 5 ^ 3 ∣ (25 * (1 + 5 ^ 4)) * ((79 + 1) * ((q1 + 1) * (q2 + 1))) :=
          mul_dvd_mul (dvd_mul_of_dvd_left (by norm_num) _) h1
        simpa [show (5 : ℕ) ^ 2 * 5 ^ 3 = 5 ^ 5 by norm_num] using h2
      exact hprod
  have hZ : ∏ x ∈ L.filter (fun x => 5 ∣ x + 1), β x ≤ 10 / 9 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty]; norm_num
    · obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hc1
      have hqm : q ∈ L.filter (fun x => 5 ∣ x + 1) := by rw [hqeq]; exact Finset.mem_singleton_self q
      obtain ⟨hqL, h5q⟩ := Finset.mem_filter.mp hqm
      have hqp := (hP' q (hLP' hqL)).1
      have hq2 := (hP' q (hLP' hqL)).2
      have hq19 : 19 ≤ q := by
        by_contra hlt
        obtain ⟨k, hk⟩ := h5q
        have hklt : k < 4 := by omega
        obtain rfl : q = 5 * k - 1 := by omega
        interval_cases k <;> norm_num at hqp
      rw [hqeq, Finset.prod_singleton]
      exact (B_anti (by norm_num) hq19).trans (by norm_num)
  have hX : ∏ x ∈ L, β x ≤ ((16 / 15 * (64 / 63)) * (2048 / 2047)) * (10 / 9) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => B_nonneg (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1.one_lt.le)
      (by norm_num)
  have hKK_val : ((((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((5 ^ 4 * ∏ p ∈ F, p : ℕ) : ℚ)) =
      626 * (4 * 8 * 42 * 80 * 158 * 314) / (625 * (3 * 7 * 41 * 79 * 157 * 313)) := by
    have hnum : (1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) = 626 * (4 * 8 * 42 * 80 * 158 * 314) := by decide
    have hden : 5 ^ 4 * ∏ p ∈ F, p = 625 * (3 * 7 * 41 * 79 * 157 * 313) := by decide
    rw [hnum, hden]; norm_num
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  exact close_128 hm hmain' (by positivity) (by norm_num) (by rw [hKK_val]; norm_num)

/-- Kept parents of `524287` with `3` closed: `1048573` or at least `4194292`. -/
theorem nx524287 {p : ℕ} (hp : p.Prime) (hd : 524287 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 1048573 ∨ 4194292 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 8 := by omega
  obtain rfl : p = 524287 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp) | (exact h3 (by decide))

/-- Kept parents of `1048573` with `3` closed: at least `8388583`. -/
theorem nx1048573 {p : ℕ} (hp : p.Prime) (hd : 1048573 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    8388583 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 8 := by omega
  obtain rfl : p = 1048573 * k - 1 := by omega
  interval_cases k <;>
    first | omega | (norm_num at hp) | (exact h3 (by decide))

/-- Case 2: `9 ∣ a` (with `a % 4 = 2`, `128 ≤ a`) is impossible.
`2^18 + 1 = 5 * 13 * 37 * 109` forces Wall's 10-prime set and exhausts all 4 factors of 5. -/
theorem kill_nine_dvd_a {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 128 ≤ m) (h9m : 9 ∣ m) : False := by
  classical
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP (hK5 4) E
  obtain ⟨h313, h157, h79, h313cl, h157u, h79u⟩ := forced_e4 hP E
  have h18 : 2 ^ 18 + 1 ∣ 2 ^ m + 1 := tpd (mod_of_dvd_two_mod_four h9m (by norm_num) h4)
  have h5d : 5 ∣ 2 ^ m + 1 := (by norm_num : 5 ∣ 2 ^ 18 + 1).trans h18
  have h13d : 13 ∣ 2 ^ m + 1 := (by norm_num : 13 ∣ 2 ^ 18 + 1).trans h18
  have h37d : 37 ∣ 2 ^ m + 1 := (by norm_num : 37 ∣ 2 ^ 18 + 1).trans h18
  have h109d : 109 ∣ 2 ^ m + 1 := (by norm_num : 109 ∣ 2 ^ 18 + 1).trans h18
  have h13 : 13 ∈ P := F2 13 (by norm_num) (by norm_num) (by decide) h13d
  have h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1 := F4 13 (by norm_num) (by norm_num) (by decide) h13d
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
  have h7u : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := fun p hp hd =>
    F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
  have h37 : 37 ∈ P := F2 37 (by norm_num) (by norm_num) (by decide) h37d
  have h37cl : ∀ p ∈ P, ¬ 37 ∣ p + 1 := F4 37 (by norm_num) (by norm_num) (by decide) h37d
  have h19 : 19 ∈ P := F1 19 (by norm_num) (by norm_num) (by decide) 37 h37 (by norm_num)
  have h19u : ∀ p ∈ P, 19 ∣ p + 1 → p = 37 := fun p hp hd =>
    F3 19 (by norm_num) (by norm_num) (by decide) p hp 37 h37 hd (by norm_num)
  have h109 : 109 ∈ P := F2 109 (by norm_num) (by norm_num) (by decide) h109d
  have h109cl : ∀ p ∈ P, ¬ 109 ∣ p + 1 := F4 109 (by norm_num) (by norm_num) (by decide) h109d
  have h11 : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 109 h109 (by norm_num)
  have h11u : ∀ p ∈ P, 11 ∣ p + 1 → p = 109 := fun p hp hd =>
    F3 11 (by norm_num) (by norm_num) (by decide) p hp 109 h109 hd (by norm_num)
  have h3 : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) (by decide) 11 h11 (by norm_num)
  have h3u : ∀ p ∈ P, 3 ∣ p + 1 → p = 11 := fun p hp hd =>
    F3 3 Nat.prime_three (by norm_num) (by decide) p hp 11 h11 hd (by norm_num)
  set F : Finset ℕ := {3, 7, 11, 13, 19, 37, 79, 109, 157, 313}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hK0 : 0 < 5 ^ 4 * ∏ p ∈ F, p := by decide
  -- Exact Wall base ratio: 524288 / 262145.
  have hWall : ((((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((5 ^ 4 * ∏ p ∈ F, p : ℕ) : ℚ)) =
      524288 / 262145 := by
    have hnum : (1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) =
        626 * (4 * 8 * 12 * 14 * 20 * 38 * 80 * 110 * 158 * 314) := by decide
    have hden : 5 ^ 4 * ∏ p ∈ F, p =
        625 * (3 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313) := by decide
    rw [hnum, hden]; norm_num
  -- No prime in P \ F has 5 | p + 1 (all 4 factors of 5 are used!).
  have hno5 : ∀ p ∈ P \ F, ¬ 5 ∣ p + 1 := by
    intro p hp h5p
    obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
    have hne79 : p ≠ 79 := fun he => hpF (by simp [F, he])
    have hne19 : p ≠ 19 := fun he => hpF (by simp [F, he])
    have hne109 : p ≠ 109 := fun he => hpF (by simp [F, he])
    refine kill_v5 hP h5P E h5d (F := {79, 19, 109, p}) ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [Finset.prod_insert (by simp [hne79.symm]), Finset.prod_insert (by simp [hne19.symm]),
          Finset.prod_insert (by simp [hne109.symm]), Finset.prod_singleton]
      have h1 : 5 ^ 4 ∣ (79 + 1) * ((19 + 1) * ((109 + 1) * (p + 1))) := by
        rw [show (5 : ℕ) ^ 4 = 5 * (5 * (5 * 5)) by norm_num]
        exact mul_dvd_mul (by norm_num) (mul_dvd_mul (by norm_num) (mul_dvd_mul (by norm_num) h5p))
      have h2 : 5 * 5 ^ 4 ∣ (5 * (1 + 5 ^ 4)) * ((79 + 1) * ((19 + 1) * ((109 + 1) * (p + 1)))) :=
        mul_dvd_mul (dvd_mul_right 5 _) h1
      simpa [show (5 : ℕ) * 5 ^ 4 = 5 ^ 5 by norm_num] using h2
  -- Every prime in P \ F is at least 262145 (by lower bound against Wall's product).
  have hge : ∀ p ∈ P \ F, 262145 ≤ p := by
    intro p hp
    by_contra hlt
    have hpos : ∀ q ∈ P \ F, (0 : ℚ) < q := fun q hq => by exact_mod_cast (hP' q hq).1.pos
    have hbal : (1 + 1 / (2 : ℚ) ^ m) * (524288 / 262145) * ∏ q ∈ P \ F, (1 + 1 / (q : ℚ)) = 2 := by
      rw [← hWall]
      have hY : (0 : ℚ) < ∏ q ∈ P \ F, (q : ℚ) := Finset.prod_pos hpos
      set A_F : ℕ := (1 + 5 ^ 4) * ∏ q ∈ F, (q + 1)
      set B_F : ℕ := 5 ^ 4 * ∏ q ∈ F, q
      have hcast : ((2 : ℚ) ^ m + 1) * (A_F : ℚ) * ∏ q ∈ P \ F, ((q : ℚ) + 1) =
          (2 : ℚ) ^ (m + 1) * (B_F : ℚ) * ∏ q ∈ P \ F, (q : ℚ) := by
        have h := congrArg (Nat.cast : ℕ → ℚ) hE'
        simpa only [A_F, B_F, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
          Nat.cast_ofNat, Nat.cast_prod] using h
      have eprod : ∏ q ∈ P \ F, (1 + 1 / (q : ℚ)) =
          (∏ q ∈ P \ F, ((q : ℚ) + 1)) / ∏ q ∈ P \ F, (q : ℚ) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun q hq => ?_
        have := hpos q hq; field_simp
      have hK0q : (0 : ℚ) < (B_F : ℚ) := by exact_mod_cast hK0
      have h2m : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      change (1 + 1 / (2 : ℚ) ^ m) * ((A_F : ℚ) / (B_F : ℚ)) * ∏ q ∈ P \ F, (1 + 1 / (q : ℚ)) = 2
      rw [eprod]; field_simp; rw [pow_succ] at hcast; linarith
    have hle : 1 + 1 / (p : ℚ) ≤ ∏ q ∈ P \ F, (1 + 1 / (q : ℚ)) := by
      rw [← Finset.mul_prod_erase (P \ F) (fun q => 1 + 1 / (q : ℚ)) hp]
      have hge1 : (1 : ℚ) ≤ ∏ q ∈ (P \ F).erase p, (1 + 1 / (q : ℚ)) :=
        Finset.one_le_prod fun q _ => by
          have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
          linarith
      have h1p : (0 : ℚ) ≤ 1 + 1 / (p : ℚ) := by positivity
      nlinarith
    have hpq : (p : ℚ) ≤ 262144 := by exact_mod_cast (by omega : p ≤ 262144)
    have hp0 : (0 : ℚ) < p := hpos p hp
    have hstep : (262145 / 262144 : ℚ) ≤ 1 + 1 / (p : ℚ) := by
      have : (1 : ℚ) / 262144 ≤ 1 / (p : ℚ) := one_div_le_one_div_of_le hp0 hpq
      linarith
    have h2m_pos : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
    have hprod_ge : (262145 / 262144 : ℚ) ≤ ∏ q ∈ P \ F, (1 + 1 / (q : ℚ)) := hstep.trans hle
    have hgt2 : (2 : ℚ) < (1 + 1 / (2 : ℚ) ^ m) * (524288 / 262145) * ∏ q ∈ P \ F, (1 + 1 / (q : ℚ)) := by
      have h1 : (524288 / 262145 : ℚ) < (1 + 1 / (2 : ℚ) ^ m) * (524288 / 262145) := by nlinarith
      nlinarith
    linarith
  -- Custom β sharpening 524287 <- 1048573 <- (>= 8388583).
  let b1048 : ℚ := 1048574 / 1048573 * (8388584 / 8388582)
  let b524 : ℚ := 524288 / 524287 * b1048
  let β : ℕ → ℚ := fun x =>
    if x = 524287 then b524 else if x = 1048573 then b1048 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = 524287; · subst e1; simp only [β, if_pos rfl, b524, b1048]; norm_num
    by_cases e2 : p = 1048573; · subst e2; simp only [β, if_neg e1, if_pos rfl, b1048]; norm_num
    simp only [β, if_neg e1, if_neg e2]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 5 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have hpp := (hP' p hp).1
    have hwp := (hBd p hp).2
    have h3p : ¬ 3 ∣ p + 1 := fun h3d => by
      obtain ⟨hpP, hpF⟩ := Finset.mem_sdiff.mp hp
      exact hpF (by simp [F, h3u p hpP h3d])
    have hc_cases : c = 524287 ∨ c = 1048573 := by
      by_contra hcon; push Not at hcon
      exact hne (by simp [β, hcon.1, hcon.2])
    rcases hc_cases with rfl | rfl
    · simp only [β, if_pos rfl]
      rcases nx524287 hpp hd h3p with rfl | hfar
      · simp only [if_neg (by norm_num : (1048573 : ℕ) ≠ 524287), if_pos rfl, b524, b1048]; norm_num
      · exact far_step (c := 524287) (N := 4194292) (by norm_num) hfar hwp (by norm_num [b524, b1048])
    · simp only [β, if_neg (by norm_num : (1048573 : ℕ) ≠ 524287), if_pos rfl]
      exact far_step (c := 1048573) (N := 8388583) (by norm_num) (nx1048573 hpp hd h3p) hwp
        (le_of_eq (by norm_num [b1048]))
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip hFp) hK0 hE' β hBd h4β
  -- Every leaf q ∈ L is a Mersenne prime q + 1 = 2^k with k >= 19.
  have hMers : ∀ q ∈ L, ∃ k, 19 ≤ k ∧ q + 1 = 2 ^ k := by
    intro q hq
    have hqPF := hLP' hq
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp hqPF
    have hno_odd : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q + 1 := by
      intro c hc h2 hd
      have hmem := hLleaf q hq c hc h2 hd
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem hqF
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hno5 q hqPF hd
      · exact hqF (by simp [h3u q hqP hd])
      · exact hqF (by simp [h7u q hqP hd])
      · exact hqF (by simp [h11u q hqP hd])
      · exact h13cl q hqP hd
      · exact hqF (by simp [h19u q hqP hd])
      · exact h37cl q hqP hd
      · exact hqF (by simp [h79u q hqP hd])
      · exact h109cl q hqP hd
      · exact hqF (by simp [h157u q hqP hd])
      · exact h313cl q hqP hd
    obtain ⟨k, hk⟩ := two_pow_of_no_odd_prime hno_odd
    have hqbig := hge q hqPF
    have hk19 : 19 ≤ k := by
      by_contra hlt
      have hpow : 2 ^ k ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hpow; omega
    exact ⟨k, hk19, hk⟩
  -- Pull 524287 out of L and bound the rest by fiber_bound (u := 2^22).
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
  set S524 := L.filter (fun x => x = 524287)
  have h1 : ∏ x ∈ S524, β x ≤ b524 := by
    by_cases hm5 : 524287 ∈ L
    · have heq : S524 = {524287} := by
        ext x; simp only [S524, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hm5, h⟩⟩
      rw [heq, Finset.prod_singleton]; simp [β]
    · have heq : S524 = ∅ := by
        ext x; simp only [S524, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hx, rfl⟩; exact hm5 hx
      rw [heq, Finset.prod_empty]; norm_num [b524, b1048]
  have h2 : ∏ x ∈ L.filter (fun x => ¬ x = 524287), β x ≤ ((2 ^ 22 : ℕ) : ℚ) / (((2 ^ 22 : ℕ) : ℚ) - 2) := by
    refine (Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hBd x (hLP' (Finset.mem_filter.mp hx).1)).2)).trans ?_
    refine fiber_bound (u := 2 ^ 22) (by norm_num) _ (fun x hx => ?_)
    obtain ⟨hxL, hxne⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, hk19, hxk⟩ := hMers x hxL
    have hxp := (hP' x (hLP' hxL)).1
    have hk23 : 23 ≤ k := by
      by_contra hlt
      have hx' : x = 2 ^ k - 1 := by omega
      rw [hx'] at hxp hxne
      interval_cases k <;> first | (norm_num at hxne; done) | (norm_num at hxp; done)
    refine ⟨k - 22, by omega, ?_⟩
    rw [hxk, ← pow_add]; congr 1; omega
  have hX : ∏ x ∈ L, β x ≤ b524 * (((2 ^ 22 : ℕ) : ℚ) / (((2 ^ 22 : ℕ) : ℚ) - 2)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => x = 524287) β]
    exact mul_le_mul h1 h2
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) (by norm_num [b524, b1048])
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  rw [hWall] at hmain'
  exact close_128 hm hmain' (by norm_num) (by norm_num [b524, b1048]) (by norm_num [b524, b1048])

-- Kept-parent lemmas for Case 3 (3 | a, 9 nmid a).

theorem nx3_c3 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (h11 : p ≠ 11) (hd : 3 ∣ p + 1) :
    p = 17 ∨ 23 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 8 := by omega
  obtain rfl : p = 3 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx17_c3 {p : ℕ} (hp : p.Prime) (hd : 17 ∣ p + 1) : 67 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 4 := by omega
  obtain rfl : p = 17 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx31_c3 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1) : p = 61 ∨ 101 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 4 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

theorem nx61_c3 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hklt : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

/-- Case 3 (`3 ∣ a`, `128 ≤ a`, `a % 4 = 2`): forces `{3, 7, 13, 79, 157, 313} ⊆ P` and `11 ∈ P ∨ 19 ∈ P`. -/
theorem case_three_dvd_a {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (h4 : m % 4 = 2) (hm : 128 ≤ m) (h3m : 3 ∣ m) :
    (∀ p ∈ ({3, 7, 13, 79, 157, 313} : Finset ℕ), p ∈ P) ∧ (11 ∈ P ∨ 19 ∈ P) := by
  classical
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP (hK5 4) E
  obtain ⟨h313, h157, h79, h313cl, h157u, h79u⟩ := forced_e4 hP E
  have h6 : 2 ^ 6 + 1 ∣ 2 ^ m + 1 := tpd (mod_of_dvd_two_mod_four h3m (by norm_num) h4)
  have h5d : 5 ∣ 2 ^ m + 1 := (by norm_num : 5 ∣ 2 ^ 6 + 1).trans h6
  have h13d : 13 ∣ 2 ^ m + 1 := (by norm_num : 13 ∣ 2 ^ 6 + 1).trans h6
  have h13 : 13 ∈ P := F2 13 (by norm_num) (by norm_num) (by decide) h13d
  have h13cl : ∀ p ∈ P, ¬ 13 ∣ p + 1 := F4 13 (by norm_num) (by norm_num) (by decide) h13d
  have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
  have h7u : ∀ p ∈ P, 7 ∣ p + 1 → p = 13 := fun p hp hd =>
    F3 7 (by norm_num) (by norm_num) (by decide) p hp 13 h13 hd (by norm_num)
  set F : Finset ℕ := {7, 13, 79, 157, 313}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hE' := strip_subset hFP E
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hFp : ∀ p ∈ F, p.Prime := by
    intro p hp; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hK0 : 0 < 5 ^ 4 * ∏ p ∈ F, p := by decide
  have hKK_val : ((((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((5 ^ 4 * ∏ p ∈ F, p : ℕ) : ℚ)) =
      626 * (8 * 14 * 80 * 158 * 314) / (625 * (7 * 13 * 79 * 157 * 313)) := by
    have hnum : (1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) = 626 * (8 * 14 * 80 * 158 * 314) := by decide
    have hden : 5 ^ 4 * ∏ p ∈ F, p = 625 * (7 * 13 * 79 * 157 * 313) := by decide
    rw [hnum, hden]; norm_num
  have hleaf5_of : ∀ {L : Finset ℕ}, L ⊆ P \ F →
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ insert 5 F) →
      ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := by
    intro L hLP' hLleaf q hq c hc h2 hd
    obtain ⟨hqP, hqF⟩ := Finset.mem_sdiff.mp (hLP' hq)
    have hmem := hLleaf q hq c hc h2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem hqF
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd (h7u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd hd (h13cl q hqP)
    · exact absurd (h79u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd (h157u q hqP hd) (fun he => hqF (by simp [he]))
    · exact absurd hd (h313cl q hqP)
  -- At most 2 factors of 5 remain for P \ F (sum of v5(q+1) <= 2 -> card <= 2 and no 125 | q+1).
  have hcard2 : ∀ S : Finset ℕ, S ⊆ P \ F → (∀ q ∈ S, 5 ∣ q + 1) → S.card ≤ 2 := by
    intro S hSP h5S
    by_contra hgt
    obtain ⟨q1, hq1, q2, hq2, q3, hq3, h12, h13', h23⟩ :
        ∃ q1 ∈ S, ∃ q2 ∈ S, ∃ q3 ∈ S, q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 := by
      have hpos : 2 < S.card := by omega
      obtain ⟨q1, hq1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hc1 : 1 < (S.erase q1).card := by rw [Finset.card_erase_of_mem hq1]; omega
      obtain ⟨q2, hq2e, q3, hq3e, h23⟩ := Finset.one_lt_card.mp hc1
      exact ⟨q1, hq1, q2, (Finset.mem_erase.mp hq2e).2, q3, (Finset.mem_erase.mp hq3e).2,
        (Finset.mem_erase.mp hq2e).1.symm, (Finset.mem_erase.mp hq3e).1.symm, h23⟩
    have hne79 : ∀ q ∈ S, q ≠ 79 := fun q hq he => (Finset.mem_sdiff.mp (hSP hq)).2 (by simp [F, he])
    refine kill_v5 hP h5P E h5d (F := {79, q1, q2, q3}) ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h79
      · exact (Finset.mem_sdiff.mp (hSP hq1)).1
      · exact (Finset.mem_sdiff.mp (hSP hq2)).1
      · exact (Finset.mem_sdiff.mp (hSP hq3)).1
    · rw [Finset.prod_insert (by simp [(hne79 q1 hq1).symm, (hne79 q2 hq2).symm, (hne79 q3 hq3).symm]),
          Finset.prod_insert (by simp [h12, h13']), Finset.prod_insert (by simp [h23]),
          Finset.prod_singleton]
      have h1 : 5 ^ 4 ∣ (79 + 1) * ((q1 + 1) * ((q2 + 1) * (q3 + 1))) := by
        rw [show (5 : ℕ) ^ 4 = 5 * (5 * (5 * 5)) by norm_num]
        exact mul_dvd_mul (by norm_num) (mul_dvd_mul (h5S q1 hq1) (mul_dvd_mul (h5S q2 hq2) (h5S q3 hq3)))
      have h2 : 5 * 5 ^ 4 ∣ (5 * (1 + 5 ^ 4)) * ((79 + 1) * ((q1 + 1) * ((q2 + 1) * (q3 + 1)))) :=
        mul_dvd_mul (dvd_mul_right 5 _) h1
      simpa [show (5 : ℕ) * 5 ^ 4 = 5 ^ 5 by norm_num] using h2
  have hno25_two : ∀ q1 ∈ P \ F, ∀ q2 ∈ P \ F, q1 ≠ q2 → 25 ∣ q1 + 1 → 5 ∣ q2 + 1 → False := by
    intro q1 hq1 q2 hq2 hne h25 h52
    have hne79_1 : q1 ≠ 79 := fun he => (Finset.mem_sdiff.mp hq1).2 (by simp [F, he])
    have hne79_2 : q2 ≠ 79 := fun he => (Finset.mem_sdiff.mp hq2).2 (by simp [F, he])
    refine kill_v5 hP h5P E h5d (F := {79, q1, q2}) ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h79
      · exact (Finset.mem_sdiff.mp hq1).1
      · exact (Finset.mem_sdiff.mp hq2).1
    · rw [Finset.prod_insert (by simp [hne79_1.symm, hne79_2.symm]),
          Finset.prod_insert (by simp [hne]), Finset.prod_singleton]
      have h1 : 5 ^ 4 ∣ (79 + 1) * ((q1 + 1) * (q2 + 1)) := by
        rw [show (5 : ℕ) ^ 4 = 5 * (25 * 5) by norm_num]
        exact mul_dvd_mul (by norm_num) (mul_dvd_mul h25 h52)
      have h2 : 5 * 5 ^ 4 ∣ (5 * (1 + 5 ^ 4)) * ((79 + 1) * ((q1 + 1) * (q2 + 1))) :=
        mul_dvd_mul (dvd_mul_right 5 _) h1
      simpa [show (5 : ℕ) * 5 ^ 4 = 5 ^ 5 by norm_num] using h2
  have hno125 : ∀ q ∈ P \ F, ¬ 125 ∣ q + 1 := by
    intro q hq h125
    have hne79 : q ≠ 79 := fun he => (Finset.mem_sdiff.mp hq).2 (by simp [F, he])
    refine kill_v5 hP h5P E h5d (F := {79, q}) ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h79
      · exact (Finset.mem_sdiff.mp hq).1
    · rw [Finset.prod_insert (by simp [hne79.symm]), Finset.prod_singleton]
      have h1 : 5 ^ 4 ∣ (79 + 1) * (q + 1) := by
        rw [show (5 : ℕ) ^ 4 = 5 * 125 by norm_num]
        exact mul_dvd_mul (by norm_num) h125
      have h2 : 5 * 5 ^ 4 ∣ (5 * (1 + 5 ^ 4)) * ((79 + 1) * (q + 1)) :=
        mul_dvd_mul (dvd_mul_right 5 _) h1
      simpa [show (5 : ℕ) * 5 ^ 4 = 5 ^ 5 by norm_num] using h2
  -- First prove 3 ∈ P.
  have h3P : 3 ∈ P := by
    by_contra h3n
    let β : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
    obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip hFp) hK0 hE' β
      (fun p hp => ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩)
      (fun _ _ _ _ _ _ hne => absurd rfl hne)
    have hleaf5 := hleaf5_of hLP' hLleaf
    have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤ (16 / 15 * (64 / 63)) * (2048 / 2047) := by
      let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 7 then 1 else β x
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxPF := hLP' (Finset.mem_filter.mp hx).1
        have hne : ¬ (x = 3 ∨ x = 7) := by
          rintro (rfl | rfl)
          · exact h3n (Finset.mem_sdiff.mp hxPF).1
          · exact (Finset.mem_sdiff.mp hxPF).2 (by simp [F])
        simp [β', hne]
      rw [hEq]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
        (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, h5⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => h5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          have hxPF := hLP' (Finset.mem_filter.mp hx).1
          have hne : ¬ (x = 3 ∨ x = 7) := by
            rintro (rfl | rfl)
            · exact h3n (Finset.mem_sdiff.mp hxPF).1
            · exact (Finset.mem_sdiff.mp hxPF).2 (by simp [F])
          simp only [β', if_neg hne]
          exact ⟨by
            have h2 : (2 : ℚ) ≤ x := by exact_mod_cast (hP' x hxPF).1.two_le
            exact div_pos (by linarith) (by linarith), le_refl _⟩)
        (by simp [β', β]; norm_num)
      simpa [β', β, show ((31 : ℚ) + 1) / (31 - 1) = 16 / 15 by norm_num,
        show ((127 : ℚ) + 1) / (127 - 1) = 64 / 63 by norm_num] using h
    have hZ : ∏ x ∈ L.filter (fun x => 5 ∣ x + 1), β x ≤ (10 / 9 : ℚ) ^ 2 := by
      have hc := hcard2 (L.filter (fun x => 5 ∣ x + 1)) ((Finset.filter_subset _ _).trans hLP')
        (fun q hq => (Finset.mem_filter.mp hq).2)
      have hle : ∏ x ∈ L.filter (fun x => 5 ∣ x + 1), β x ≤
          ∏ _ ∈ L.filter (fun x => 5 ∣ x + 1), (10 / 9 : ℚ) := by
        refine Finset.prod_le_prod
          (fun x hx => B_nonneg (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1.one_lt.le)
          (fun x hx => ?_)
        obtain ⟨hxL, h5x⟩ := Finset.mem_filter.mp hx
        have hxp := (hP' x (hLP' hxL)).1
        have hx19 : 19 ≤ x := by
          by_contra hlt
          obtain ⟨k, hk⟩ := h5x
          have hklt : k < 4 := by omega
          obtain rfl : x = 5 * k - 1 := by omega
          interval_cases k <;> norm_num at hxp
        exact (B_anti (by norm_num) hx19).trans (by norm_num)
      rw [Finset.prod_const] at hle
      exact hle.trans (pow_le_pow_right₀ (by norm_num) hc)
    have hX : ∏ x ∈ L, β x ≤ ((16 / 15 * (64 / 63)) * (2048 / 2047)) * (10 / 9) ^ 2 := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ
        (Finset.prod_nonneg fun x hx => B_nonneg (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1.one_lt.le)
        (by norm_num)
    have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    exact close_128 hm hmain' (by positivity) (by norm_num) (by rw [hKK_val]; norm_num)
  refine ⟨fun p hp => ?_, ?_⟩
  · fin_cases hp <;> assumption
  -- Now prove 11 ∈ P ∨ 19 ∈ P.
  by_contra hnor
  push Not at hnor
  obtain ⟨h11n, h19n⟩ := hnor
  let β : ℕ → ℚ := fun x =>
    if x = 3 then 16 / 11
    else if x = 17 then 18 / 17 * (68 / 66)
    else if x = 31 then 32 / 31 * (62 / 61 * (488 / 486))
    else if x = 61 then 62 / 61 * (488 / 486)
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; simp only [β, if_pos rfl]; norm_num
    by_cases e17 : p = 17; · subst e17; simp only [β, if_neg e3]; norm_num
    by_cases e31 : p = 31; · subst e31; simp only [β, if_neg e3, if_neg e17]; norm_num
    by_cases e61 : p = 61; · subst e61; simp only [β, if_neg e3, if_neg e17, if_neg e31]; norm_num
    simp only [β, if_neg e3, if_neg e17, if_neg e31, if_neg e61]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 5 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd _ hne
    have hpp := (hP' p hp).1
    have hp2 := (hP' p hp).2
    have hwp := (hBd p hp).2
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have hc_cases : c = 3 ∨ c = 17 ∨ c = 31 ∨ c = 61 := by
      by_contra hcon; push Not at hcon
      exact hne (by simp [β, hcon.1, hcon.2.1, hcon.2.2.1, hcon.2.2.2])
    rcases hc_cases with rfl | rfl | rfl | rfl
    · simp only [β, if_pos rfl]
      rcases nx3_c3 hpp hp2 (fun he => h5P (he ▸ hpP)) (fun he => h11n (he ▸ hpP)) hd with rfl | hfar
      · simp only [if_neg (by norm_num : (17 : ℕ) ≠ 3)]; norm_num
      · exact far_step (c := 3) (N := 23) (by norm_num) hfar hwp (by norm_num)
    · simp only [β, if_neg (by norm_num : (17 : ℕ) ≠ 3)]
      exact far_step (c := 17) (N := 67) (by norm_num) (nx17_c3 hpp hd) hwp (le_of_eq (by norm_num))
    · simp only [β, if_neg (by norm_num : (31 : ℕ) ≠ 3), if_neg (by norm_num : (31 : ℕ) ≠ 17)]
      rcases nx31_c3 hpp hd with rfl | hfar
      · simp only [if_neg (by norm_num : (61 : ℕ) ≠ 3), if_neg (by norm_num : (61 : ℕ) ≠ 17),
          if_neg (by norm_num : (61 : ℕ) ≠ 31)]; norm_num
      · exact far_step (c := 31) (N := 101) (by norm_num) hfar hwp (by norm_num)
    · simp only [β, if_neg (by norm_num : (61 : ℕ) ≠ 3), if_neg (by norm_num : (61 : ℕ) ≠ 17),
        if_neg (by norm_num : (61 : ℕ) ≠ 31)]
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_c3 hpp hd) hwp (le_of_eq (by norm_num))
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip hFp) hK0 hE' β hBd h4β
  have hleaf5 := hleaf5_of hLP' hLleaf
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤
      (16 / 11 * (32 / 31 * (62 / 61 * (488 / 486))) * (64 / 63)) * (2048 / 2047) := by
    let β' : ℕ → ℚ := fun x => if x = 7 then 1 else β x
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' (Finset.mem_filter.mp hx).1)).2 (by simp [F, he])
      simp [β', hx7]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, h5⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => h5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1
        have hx7 : x ≠ 7 := fun he => (Finset.mem_sdiff.mp (hLP' hxL)).2 (by simp [F, he])
        simp only [β', if_neg hx7]
        exact ⟨hpos x hxL, (hBd x (hLP' hxL)).2⟩)
      (by simp [β', β]; norm_num)
    simpa [β', β, show ((127 : ℚ) + 1) / (127 - 1) = 64 / 63 by norm_num] using h
  -- Bound the 5-leaves in L when 19 ∉ P and 79 ∈ F: product <= 100 / 99 (= B(199)).
  have hZ : ∏ x ∈ L.filter (fun x => 5 ∣ x + 1), β x ≤ 100 / 99 := by
    set S := L.filter (fun x => 5 ∣ x + 1)
    have hSP : S ⊆ P \ F := (Finset.filter_subset _ _).trans hLP'
    have hS5 : ∀ q ∈ S, 5 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
    have hleB : ∏ x ∈ S, β x ≤ ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
      Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
        (fun x hx => (hBd x (hLP' (Finset.mem_filter.mp hx).1)).2)
    refine hleB.trans ?_
    have hq_form : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ (j = 1 ∨ j = 2) ∧ q + 1 = 2 ^ k * 5 ^ j := by
      intro q hq
      have hqL := (Finset.mem_filter.mp hq).1
      have hqPF := hLP' hqL
      obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
        (hleaf5 q hqL)
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hodd : Odd q := (hP' q hqPF).1.odd_of_ne_two (hP' q hqPF).2
        have h5o : Odd (5 ^ j) := Odd.pow (by decide)
        rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
        rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0, pow_zero, mul_one] at hkj
        have h5d' := hS5 q hq; rw [hkj] at h5d'
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
          (Nat.prime_five.dvd_of_dvd_pow h5d')
        omega
      have hj2 : j ≤ 2 := by
        by_contra hgt
        apply hno125 q hqPF
        rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega : 3 ≤ j)) _
      exact ⟨k, j, hk1, by omega, hkj⟩
    by_cases hex25 : ∃ q ∈ S, 25 ∣ q + 1
    · obtain ⟨q, hqS, h25⟩ := hex25
      have hSeq : S = {q} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hxS; by_contra hne
          exact hno25_two q (hSP hqS) x (hSP hxS) (Ne.symm hne) h25 (hS5 x hxS)
        · rintro rfl; exact hqS
      rw [hSeq, Finset.prod_singleton]
      obtain ⟨k, j, hk1, hj, hkj⟩ := hq_form q hqS
      have hj2 : j = 2 := by
        rcases hj with rfl | rfl
        · rw [pow_one] at hkj; rw [hkj] at h25
          have h5_2k : 5 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 5) h25
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow h5_2k)
          omega
        · rfl
      subst hj2
      have hqp := (hP' q (hSP hqS)).1
      have hq199 : 199 ≤ q := by
        by_contra hlt
        have hk3 : k < 3 := by
          by_contra hge
          have hpow : 8 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ k))
          nlinarith
        have hq' : q = 2 ^ k * 25 - 1 := by omega
        rw [hq'] at hqp
        interval_cases k <;> norm_num at hqp
      exact (B_anti (by norm_num) hq199).trans (by norm_num)
    · push Not at hex25
      have hbig : ∀ q ∈ S, 1279 ≤ q := by
        intro q hqS
        obtain ⟨k, j, hk1, hj, hkj⟩ := hq_form q hqS
        have hj1 : j = 1 := by
          rcases hj with rfl | rfl
          · rfl
          · exfalso; exact hex25 q hqS (hkj ▸ dvd_mul_left 25 _)
        subst hj1; rw [pow_one] at hkj
        have hqp := (hP' q (hSP hqS)).1
        have hq19 : q ≠ 19 := fun he => h19n (he ▸ (Finset.mem_sdiff.mp (hSP hqS)).1)
        have hq79 : q ≠ 79 := fun he => (Finset.mem_sdiff.mp (hSP hqS)).2 (by simp [F, he])
        have hk8 : 8 ≤ k := by
          by_contra hlt
          have hq' : q = 2 ^ k * 5 - 1 := by omega
          rw [hq'] at hqp hq19 hq79
          interval_cases k <;>
            first | (norm_num at hqp; done) | (norm_num at hq19; done) | (norm_num at hq79; done)
        have hpow : 256 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk8)
        omega
      have hc := hcard2 S hSP hS5
      have hle : ∏ x ∈ S, (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ∏ _ ∈ S, (1280 / 1278 : ℚ) :=
        Finset.prod_le_prod (fun x hx => B_nonneg (hP' x (hSP hx)).1.one_lt.le)
          (fun x hx => (B_anti (by norm_num) (hbig x hx)).trans (by norm_num))
      rw [Finset.prod_const] at hle
      exact hle.trans ((pow_le_pow_right₀ (by norm_num) hc).trans (by norm_num))
  have hX : ∏ x ∈ L, β x ≤
      ((16 / 11 * (32 / 31 * (62 / 61 * (488 / 486))) * (64 / 63)) * (2048 / 2047)) * (100 / 99) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) (by norm_num)
  have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
  exact close_128 hm hmain' (by positivity) (by norm_num) (by rw [hKK_val]; norm_num)



-- Section 5. Forced primes for z = 5, e = 4, a % 4 = 2, a >= 128 (without assuming 3 | a).

theorem nx3_n5 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (h3 : 3 ∣ p + 1) (h9 : ¬ 9 ∣ p + 1) : p = 11 ∨ 23 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h3; have hk8 : k < 8 := by omega
  have hp' : p = 3 * k - 1 := by omega
  rw [hp'] at hp hp2 hp5 hne h9; interval_cases k <;>
    first | (norm_num at hp; done) | (norm_num at hp2; done) | (norm_num at hp5; done) |
            (norm_num at hne; done) | (exact h9 (by decide))

theorem nx3_n5_n11 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11)
    (h3 : 3 ∣ p + 1) (h9 : ¬ 9 ∣ p + 1) : p = 23 ∨ p = 29 ∨ 41 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne1, hne2, hlt⟩ := h
  obtain ⟨k, hk⟩ := h3; have hk14 : k < 14 := by omega
  have hp' : p = 3 * k - 1 := by omega
  rw [hp'] at hp hp2 hp5 hp11 hne1 hne2 h9; interval_cases k <;>
    first | (norm_num at hp; done) | (norm_num at hp2; done) | (norm_num at hp5; done) |
            (norm_num at hp11; done) | (norm_num at hne1; done) | (norm_num at hne2; done) |
            (exact h9 (by decide))

theorem nx11_n37 {p : ℕ} (hp : p.Prime) (h11 : 11 ∣ p + 1) : p = 43 ∨ 109 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h11; have hk10 : k < 10 := by omega
  have hp' : p = 11 * k - 1 := by omega
  rw [hp'] at hp hne; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done)

theorem nx43_n37 {p : ℕ} (hp : p.Prime) (h43 : 43 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 859 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h43; have hk20 : k < 20 := by omega
  have hp' : p = 43 * k - 1 := by omega
  rw [hp'] at hp h3 h7; interval_cases k <;>
    first | (norm_num at hp; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx23_n37 {p : ℕ} (hp : p.Prime) (h23 : 23 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : 229 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h23; have hk10 : k < 10 := by omega
  have hp' : p = 23 * k - 1 := by omega
  rw [hp'] at hp h3; interval_cases k <;> first | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx29_n37 {p : ℕ} (hp : p.Prime) (h29 : 29 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : 463 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h29; have hk16 : k < 16 := by omega
  have hp' : p = 29 * k - 1 := by omega
  rw [hp'] at hp h3; interval_cases k <;> first | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx7_n3 {p : ℕ} (hp : p.Prime) (h7 : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h49 : ¬ 49 ∣ p + 1) : p = 13 ∨ 139 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h7; have hk20 : k < 20 := by omega
  have hp' : p = 7 * k - 1 := by omega
  rw [hp'] at hp hne h3 h49; interval_cases k <;>
    first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h3 (by decide)) | (exact h49 (by decide))

theorem nx13_n37 {p : ℕ} (hp : p.Prime) (h13 : 13 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) : p = 103 ∨ 337 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h13; have hk26 : k < 26 := by omega
  have hp' : p = 13 * k - 1 := by omega
  rw [hp'] at hp hne h3 h7 h11; interval_cases k <;>
    first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h3 (by decide)) |
            (exact h7 (by decide)) | (exact h11 (by decide))

theorem nx103_n3 {p : ℕ} (hp : p.Prime) (h103 : 103 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : 823 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h103; have hk8 : k < 8 := by omega
  have hp' : p = 103 * k - 1 := by omega
  rw [hp'] at hp h3; interval_cases k <;> first | (norm_num at hp; done) | (exact h3 (by decide))

theorem nx31_n37 {p : ℕ} (hp : p.Prime) (h31 : 31 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : p = 61 ∨ 619 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h31; have hk20 : k < 20 := by omega
  have hp' : p = 31 * k - 1 := by omega
  rw [hp'] at hp hne h3 h7; interval_cases k <;>
    first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h3 (by decide)) | (exact h7 (by decide))

theorem nx61_n37 {p : ℕ} (hp : p.Prime) (h61 : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h61; have hk8 : k < 8 := by omega
  have hp' : p = 61 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx19_n37 {p : ℕ} (hp : p.Prime) (h19 : 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : p = 37 ∨ 151 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h19; have hk8 : k < 8 := by omega
  have hp' : p = 19 * k - 1 := by omega
  rw [hp'] at hp hne h3; interval_cases k <;>
    first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h3 (by decide))

theorem nx37_n37 {p : ℕ} (hp : p.Prime) (h37 : 37 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) : p = 73 ∨ 739 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h37; have hk20 : k < 20 := by omega
  have hp' : p = 37 * k - 1 := by omega
  rw [hp'] at hp hne h3; interval_cases k <;>
    first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h3 (by decide))

theorem nx73_n37 {p : ℕ} (hp : p.Prime) (h73 : 73 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 1459 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h73; have hk20 : k < 20 := by omega
  have hp' : p = 73 * k - 1 := by omega
  rw [hp'] at hp h7; interval_cases k <;> first | (norm_num at hp; done) | (exact h7 (by decide))

theorem case_general_e4 {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5P : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 128 ≤ m) :
    (∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∈ P) ∧
    ((11 ∈ P ∧ 13 ∈ P) ∨ (11 ∈ P ∧ 19 ∈ P) ∨ (13 ∈ P ∧ 19 ∈ P)) := by
  obtain ⟨h313, h157, h79, -, -, -⟩ := forced_e4 hP E
  obtain ⟨-, -, S3, -, -, S6, -, S8⟩ := facts hP (hK5 4) E
  have h5d : 5 ∣ 2 ^ m + 1 :=
    (by norm_num : 5 ∣ 2 ^ 2 + 1).trans (tpd (by omega : m % (2 * 2) = 2))
  set F : Finset ℕ := {79, 157, 313}
  have hFP : F ⊆ P := by
    intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hE' := strip_subset hFP E
  have hK0 : 0 < 5 ^ 4 * ∏ p ∈ F, p := by simp [F]
  have hKK_val : (((1 + 5 ^ 4) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((5 ^ 4 * ∏ p ∈ F, p : ℕ) : ℚ) = 128 / 125 := by
    simp [F]; norm_num
  have h9cl : ∀ p ∈ P, ¬ 9 ∣ p + 1 := S6 3 Nat.prime_three (by norm_num) (by decide)
  have h49cl : ∀ p ∈ P, ¬ 49 ∣ p + 1 := S6 7 (by norm_num) (by norm_num) (by decide)
  have hleaf5_of : ∀ {L : Finset ℕ}, L ⊆ P \ F →
      (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ insert 5 F) →
      ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := by
    intro L hLP' hLleaf q hq c hc h2 hd
    have hqPF := hLP' hq
    have hqP : q ∈ P := (Finset.mem_sdiff.mp hqPF).1
    have hqF : q ∉ F := (Finset.mem_sdiff.mp hqPF).2
    have hcm := hLleaf q hq c hc h2 hd
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hcm
    rcases hcm with rfl | rfl | rfl | rfl
    · rfl
    · exfalso; exact hqF (by
        have := S3 79 (by norm_num) (by norm_num) (by decide) q hqP 157 h157 hd (by norm_num)
        simp [F, this])
    · exfalso; exact hqF (by
        have := S3 157 (by norm_num) (by norm_num) (by decide) q hqP 313 h313 hd (by norm_num)
        simp [F, this])
    · exfalso; exact S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd
  have hcard2 : ∀ S : Finset ℕ, S ⊆ P \ F → (∀ q ∈ S, 5 ∣ q + 1) → S.card ≤ 2 := by
    intro S hSP hS5; by_contra hgt
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ S.card by omega)
    have h79T : 79 ∉ T := fun h => (Finset.mem_sdiff.mp (hSP (hTS h))).2 (by simp [F])
    have hTP : insert 79 T ⊆ P := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxT
      · exact h79
      · exact (Finset.mem_sdiff.mp (hSP (hTS hxT))).1
    refine kill_v5 hP h5P E h5d (F := insert 79 T) hTP ?_
    rw [Finset.prod_insert h79T]
    have hT5 : 5 ^ 3 ∣ ∏ p ∈ T, (p + 1) := by
      rw [← hTcard, ← Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => hS5 q (hTS hq)
    have h1 : 5 ^ 4 ∣ (79 + 1) * ∏ p ∈ T, (p + 1) := by
      rw [show (5 : ℕ) ^ 4 = 5 * 5 ^ 3 by norm_num]
      exact mul_dvd_mul (by norm_num) hT5
    have h2 : 5 * 5 ^ 4 ∣ (5 * (1 + 5 ^ 4)) * ((79 + 1) * ∏ p ∈ T, (p + 1)) :=
      mul_dvd_mul (dvd_mul_right 5 _) h1
    simpa [show (5 : ℕ) * 5 ^ 4 = 5 ^ 5 by norm_num] using h2
  have hno25_two : ∀ q1 ∈ P \ F, ∀ q2 ∈ P \ F, q1 ≠ q2 → 25 ∣ q1 + 1 → 5 ∣ q2 + 1 → False := by
    intro q1 hq1 q2 hq2 hne h25 h52
    have hne79_1 : q1 ≠ 79 := fun he => (Finset.mem_sdiff.mp hq1).2 (by simp [F, he])
    have hne79_2 : q2 ≠ 79 := fun he => (Finset.mem_sdiff.mp hq2).2 (by simp [F, he])
    refine kill_v5 hP h5P E h5d (F := {79, q1, q2}) ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact h79
      · exact (Finset.mem_sdiff.mp hq1).1
      · exact (Finset.mem_sdiff.mp hq2).1
    · rw [Finset.prod_insert (by simp [hne79_1.symm, hne79_2.symm]),
          Finset.prod_insert (by simp [hne]), Finset.prod_singleton]
      have h1 : 5 ^ 4 ∣ (79 + 1) * ((q1 + 1) * (q2 + 1)) := by
        rw [show (5 : ℕ) ^ 4 = 5 * (25 * 5) by norm_num]
        exact mul_dvd_mul (by norm_num) (mul_dvd_mul h25 h52)
      have h2 : 5 * 5 ^ 4 ∣ (5 * (1 + 5 ^ 4)) * ((79 + 1) * ((q1 + 1) * (q2 + 1))) :=
        mul_dvd_mul (dvd_mul_right 5 _) h1
      simpa [show (5 : ℕ) * 5 ^ 4 = 5 ^ 5 by norm_num] using h2
  have hno125 : ∀ q ∈ P \ F, ¬ 125 ∣ q + 1 := by
    intro q hq h125
    have hne79 : q ≠ 79 := fun he => (Finset.mem_sdiff.mp hq).2 (by simp [F, he])
    refine kill_v5 hP h5P E h5d (F := {79, q}) ?_ ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h79
      · exact (Finset.mem_sdiff.mp hq).1
    · rw [Finset.prod_insert (by simp [hne79.symm]), Finset.prod_singleton]
      have h1 : 5 ^ 4 ∣ (79 + 1) * (q + 1) := by
        rw [show (5 : ℕ) ^ 4 = 5 * 125 by norm_num]
        exact mul_dvd_mul (by norm_num) h125
      have h2 : 5 * 5 ^ 4 ∣ (5 * (1 + 5 ^ 4)) * ((79 + 1) * (q + 1)) :=
        mul_dvd_mul (dvd_mul_right 5 _) h1
      simpa [show (5 : ℕ) * 5 ^ 4 = 5 ^ 5 by norm_num] using h2
  classical
  have run_kill : ∀ (no3 no7 no11 no13 no19 : Prop),
      (no3 → 3 ∉ P) → (no7 → 7 ∉ P) → (no11 → 11 ∉ P) → (no13 → 13 ∉ P) → (no19 → 19 ∉ P) →
      ∀ (w3 w7 wz5 : ℚ),
      w3 = (if no3 then 1 else if no11 then (4 / 3) * ((24 / 23) * (230 / 228))
            else (4 / 3) * ((12 / 11) * ((44 / 43) * (860 / 858)))) →
      w7 = (if no7 then 1 else if no13 then (8 / 7) * (140 / 138)
            else (8 / 7) * ((14 / 13) * ((104 / 103) * (824 / 822)))) →
      wz5 = (if no19 then 100 / 99
             else ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) * (1280 / 1278)) →
      (1 + 1 / (2 : ℚ) ^ 30) * (128 / 125) *
        (((w3 * w7 * ((32 / 31) * ((62 / 61) * (488 / 486))) * (64 / 63)) * (2048 / 2047)) * wz5) < 2 →
      False := by
    intro no3 no7 no11 no13 no19 hno3 hno7 hno11 hno13 hno19 w3 w7 wz5 hw3 hw7 hwz5 hnum
    let b23 : ℚ := (24 / 23) * (230 / 228)
    let b29 : ℚ := (30 / 29) * (464 / 462)
    let b43 : ℚ := (44 / 43) * (860 / 858)
    let b11 : ℚ := (12 / 11) * b43
    let b3 : ℚ := if no11 then (4 / 3) * b23 else (4 / 3) * b11
    let b103 : ℚ := (104 / 103) * (824 / 822)
    let b13 : ℚ := (14 / 13) * b103
    let b7 : ℚ := if no13 then (8 / 7) * (140 / 138) else (8 / 7) * b13
    let b61 : ℚ := (62 / 61) * (488 / 486)
    let b31 : ℚ := (32 / 31) * b61
    let b73 : ℚ := (74 / 73) * (1460 / 1458)
    let b37 : ℚ := (38 / 37) * b73
    let b19 : ℚ := (20 / 19) * b37
    let β : ℕ → ℚ := fun x =>
      if x = 3 then b3
      else if x = 11 then b11
      else if x = 43 then b43
      else if x = 23 then b23
      else if x = 29 then b29
      else if x = 7 then b7
      else if x = 13 then b13
      else if x = 103 then b103
      else if x = 31 then b31
      else if x = 61 then b61
      else if x = 19 then b19
      else if x = 37 then b37
      else if x = 73 then b73
      else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
      intro p hp
      by_cases e3 : p = 3
      · subst e3; rw [show β 3 = b3 by simp [β]]
        by_cases h11c : no11 <;> simp only [b3, if_pos, if_neg, h11c] <;> norm_num [b23, b11, b43]
      by_cases e11 : p = 11; · subst e11; rw [show β 11 = b11 by simp [β]]; norm_num [b11, b43]
      by_cases e43 : p = 43; · subst e43; rw [show β 43 = b43 by simp [β]]; norm_num [b43]
      by_cases e23 : p = 23; · subst e23; rw [show β 23 = b23 by simp [β]]; norm_num [b23]
      by_cases e29 : p = 29; · subst e29; rw [show β 29 = b29 by simp [β]]; norm_num [b29]
      by_cases e7 : p = 7
      · subst e7; rw [show β 7 = b7 by simp [β]]
        by_cases h13c : no13 <;> simp only [b7, if_pos, if_neg, h13c] <;> norm_num [b13, b103]
      by_cases e13 : p = 13; · subst e13; rw [show β 13 = b13 by simp [β]]; norm_num [b13, b103]
      by_cases e103 : p = 103; · subst e103; rw [show β 103 = b103 by simp [β]]; norm_num [b103]
      by_cases e31 : p = 31; · subst e31; rw [show β 31 = b31 by simp [β]]; norm_num [b31, b61]
      by_cases e61 : p = 61; · subst e61; rw [show β 61 = b61 by simp [β]]; norm_num [b61]
      by_cases e19 : p = 19; · subst e19; rw [show β 19 = b19 by simp [β]]; norm_num [b19, b37, b73]
      by_cases e37 : p = 37; · subst e37; rw [show β 37 = b37 by simp [β]]; norm_num [b37, b73]
      by_cases e73 : p = 73; · subst e73; rw [show β 73 = b73 by simp [β]]; norm_num [b73]
      simp only [β, if_neg e3, if_neg e11, if_neg e43, if_neg e23, if_neg e29, if_neg e7,
        if_neg e13, if_neg e103, if_neg e31, if_neg e61, if_neg e19, if_neg e37, if_neg e73]
      exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
    have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 5 F → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
      intro p hp c hc hd hmin hne
      have hpp := (hP' p hp).1; have hp2 := (hP' p hp).2; have hwp := (hBd p hp).2
      have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
      have hcases : c = 3 ∨ c = 11 ∨ c = 43 ∨ c = 23 ∨ c = 29 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨
          c = 31 ∨ c = 61 ∨ c = 19 ∨ c = 37 ∨ c = 73 := by
        by_contra hcon; push Not at hcon
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hcon
        exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5,
          if_neg c6, if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13])
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show β 3 = b3 by simp [β]]
        have hp5 : p ≠ 5 := fun he => h5P (he ▸ hpP)
        by_cases h11c : no11
        · simp only [b3, if_pos h11c]
          have hp11 : p ≠ 11 := fun he => hno11 h11c (he ▸ hpP)
          rcases nx3_n5_n11 hpp hp2 hp5 hp11 hd (h9cl p hpP) with rfl | rfl | hfar
          · rw [show β 23 = b23 by simp [β]]; norm_num [b23]
          · rw [show β 29 = b29 by simp [β]]; norm_num [b23, b29]
          · exact far_step (c := 3) (N := 41) (by norm_num) hfar hwp (by norm_num [b23])
        · simp only [b3, if_neg h11c]
          rcases nx3_n5 hpp hp2 hp5 hd (h9cl p hpP) with rfl | hfar
          · rw [show β 11 = b11 by simp [β]]; norm_num [b11, b43]
          · exact far_step (c := 3) (N := 23) (by norm_num) hfar hwp (by norm_num [b11, b43])
      · rw [show β 11 = b11 by simp [β]]
        rcases nx11_n37 hpp hd with rfl | hfar
        · rw [show β 43 = b43 by simp [β]]; norm_num [b11, b43]
        · exact far_step (c := 11) (N := 109) (by norm_num) hfar hwp (by norm_num [b11, b43])
      · rw [show β 43 = b43 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        exact far_step (c := 43) (N := 859) (by norm_num) (nx43_n37 hpp hd h3p h7p) hwp (by norm_num [b43])
      · rw [show β 23 = b23 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        exact far_step (c := 23) (N := 229) (by norm_num) (nx23_n37 hpp hd h3p) hwp (by norm_num [b23])
      · rw [show β 29 = b29 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        exact far_step (c := 29) (N := 463) (by norm_num) (nx29_n37 hpp hd h3p) hwp (by norm_num [b29])
      · rw [show β 7 = b7 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        by_cases h13c : no13
        · simp only [b7, if_pos h13c]
          have hp13 : p ≠ 13 := fun he => hno13 h13c (he ▸ hpP)
          exact far_step (c := 7) (N := 139) (by norm_num) ((nx7_n3 hpp hd h3p (h49cl p hpP)).resolve_left hp13) hwp (by norm_num)
        · simp only [b7, if_neg h13c]
          rcases nx7_n3 hpp hd h3p (h49cl p hpP) with rfl | hfar
          · rw [show β 13 = b13 by simp [β]]; norm_num [b13, b103]
          · exact far_step (c := 7) (N := 139) (by norm_num) hfar hwp (by norm_num [b13, b103])
      · rw [show β 13 = b13 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        have h11p : ¬ 11 ∣ p + 1 := fun h11d => by have := hmin 11 (by norm_num) (by norm_num) (by decide) h11d; omega
        rcases nx13_n37 hpp hd h3p h7p h11p with rfl | hfar
        · rw [show β 103 = b103 by simp [β]]; norm_num [b13, b103]
        · exact far_step (c := 13) (N := 337) (by norm_num) hfar hwp (by norm_num [b13, b103])
      · rw [show β 103 = b103 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        exact far_step (c := 103) (N := 823) (by norm_num) (nx103_n3 hpp hd h3p) hwp (by norm_num [b103])
      · rw [show β 31 = b31 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        rcases nx31_n37 hpp hd h3p h7p with rfl | hfar
        · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
        · exact far_step (c := 31) (N := 619) (by norm_num) hfar hwp (by norm_num [b31, b61])
      · rw [show β 61 = b61 by simp [β]]
        exact far_step (c := 61) (N := 487) (by norm_num) (nx61_n37 hpp hd) hwp (by norm_num [b61])
      · rw [show β 19 = b19 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        rcases nx19_n37 hpp hd h3p with rfl | hfar
        · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73]
        · exact far_step (c := 19) (N := 151) (by norm_num) hfar hwp (by norm_num [b19, b37, b73])
      · rw [show β 37 = b37 by simp [β]]
        have h3p : ¬ 3 ∣ p + 1 := fun h3d => by have := hmin 3 Nat.prime_three (by norm_num) (by decide) h3d; omega
        rcases nx37_n37 hpp hd h3p with rfl | hfar
        · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73]
        · exact far_step (c := 37) (N := 739) (by norm_num) hfar hwp (by norm_num [b37, b73])
      · rw [show β 73 = b73 by simp [β]]
        have h7p : ¬ 7 ∣ p + 1 := fun h7d => by have := hmin 7 (by norm_num) (by norm_num) (by decide) h7d; omega
        exact far_step (c := 73) (N := 1459) (by norm_num) (nx73_n37 hpp hd h7p) hwp (by norm_num [b73])
    obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip hFp) hK0 hE' β hBd h4β
    have hleaf5 := hleaf5_of hLP' hLleaf
    have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
    have hw3_bd : 1 ≤ w3 ∧ w3 ≤ 4 / 2 := by
      rw [hw3]; by_cases a1 : no3 <;> by_cases a2 : no11 <;> simp only [if_pos, if_neg, a1, a2] <;> norm_num
    have hw7_bd : 1 ≤ w7 ∧ w7 ≤ 8 / 6 := by
      rw [hw7]; by_cases a1 : no7 <;> by_cases a2 : no13 <;> simp only [if_pos, if_neg, a1, a2] <;> norm_num
    let β' : ℕ → ℚ := fun x => if x = 3 then w3 else if x = 7 then w7 else β x
    have hM : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x ≤ (w3 * w7 * b31 * (64 / 63)) * (2048 / 2047) := by
      have hEq : ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β x =
          ∏ x ∈ L.filter (fun x => ¬ 5 ∣ x + 1), β' x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxP := (Finset.mem_sdiff.mp (hLP' (Finset.mem_filter.mp hx).1)).1
        by_cases hx3 : x = 3
        · subst hx3; have hn3 : ¬ no3 := fun h => hno3 h hxP
          have h3eq : w3 = b3 := by rw [hw3]; by_cases a2 : no11 <;> simp [b3, b23, b11, b43, hn3, a2]
          simp [β', β, h3eq]
        by_cases hx7 : x = 7
        · subst hx7; have hn7 : ¬ no7 := fun h => hno7 h hxP
          have h7eq : w7 = b7 := by rw [hw7]; by_cases a2 : no13 <;> simp [b7, b13, b103, hn7, a2]
          simp [β', β, h7eq]
        simp [β', hx3, hx7]
      rw [hEq]
      have h := mersenne_bound β' (L.filter (fun x => ¬ 5 ∣ x + 1))
        (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
        (fun x hx => by
          obtain ⟨hxL, h5⟩ := Finset.mem_filter.mp hx
          exact two_pow_of_no_odd_prime (fun c hc h2 hd => h5 (hleaf5 x hxL c hc h2 hd ▸ hd)))
        (fun x hx => by
          have hxL := (Finset.mem_filter.mp hx).1
          by_cases hx3 : x = 3
          · subst hx3; rw [show β' 3 = w3 by simp [β']]; exact ⟨by linarith, by linarith⟩
          by_cases hx7 : x = 7
          · subst hx7; rw [show β' 7 = w7 by simp [β']]; exact ⟨by linarith, by linarith⟩
          simp only [β', if_neg hx3, if_neg hx7]; exact ⟨hpos x hxL, (hBd x (hLP' hxL)).2⟩)
        (by rw [show β' 3 = w3 by simp [β'], show β' 7 = w7 by simp [β'],
              show β' 31 = b31 by simp [β', β], show β' 127 = 64 / 63 by simp [β', β]; norm_num]
            exact ⟨hw3_bd.1, hw7_bd.1, by norm_num [b31, b61], by norm_num⟩)
      rw [show β' 3 = w3 by simp [β'], show β' 7 = w7 by simp [β'],
        show β' 31 = b31 by simp [β', β], show β' 127 = 64 / 63 by simp [β', β]; norm_num] at h
      linarith
    -- Bound 5-leaves S = L.filter (5 | x + 1) by wz5.
    have hZ : ∏ x ∈ L.filter (fun x => 5 ∣ x + 1), β x ≤ wz5 := by
      set S := L.filter (fun x => 5 ∣ x + 1)
      have hSP : S ⊆ P \ F := (Finset.filter_subset _ _).trans hLP'
      have hS5 : ∀ q ∈ S, 5 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
      have hq_form : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ (j = 1 ∨ j = 2) ∧ q + 1 = 2 ^ k * 5 ^ j := by
        intro q hq; have hqL := (Finset.mem_filter.mp hq).1; have hqPF := hLP' hqL
        obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
          (hleaf5 q hqL)
        have hk1 : 1 ≤ k := by
          by_contra h0; have hk0 : k = 0 := by omega
          have hodd : Odd q := (hP' q hqPF).1.odd_of_ne_two (hP' q hqPF).2
          have h5o : Odd (5 ^ j) := Odd.pow (by decide)
          rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h5o
          rcases hodd with ⟨u, hu⟩; rcases h5o with ⟨v, hv⟩; omega
        have hj1 : 1 ≤ j := by
          by_contra h0; have hj0 : j = 0 := by omega
          rw [hj0, pow_zero, mul_one] at hkj
          have h5d' := hS5 q hq; rw [hkj] at h5d'
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow h5d')
          omega
        have hj2 : j ≤ 2 := by
          by_contra hgt; apply hno125 q hqPF
          rw [hkj]; exact Dvd.dvd.mul_left (pow_dvd_pow 5 (by omega : 3 ≤ j)) _
        exact ⟨k, j, hk1, by omega, hkj⟩
      by_cases hex25 : ∃ q ∈ S, 25 ∣ q + 1
      · obtain ⟨q, hqS, h25⟩ := hex25
        have hSeq : S = {q} := by
          ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hxS; by_contra hne
            exact hno25_two q (hSP hqS) x (hSP hxS) (Ne.symm hne) h25 (hS5 x hxS)
          · rintro rfl; exact hqS
        rw [hSeq, Finset.prod_singleton]
        obtain ⟨k, j, hk1, hj, hkj⟩ := hq_form q hqS
        have hj2 : j = 2 := by
          rcases hj with rfl | rfl
          · rw [pow_one] at hkj; rw [hkj] at h25
            have h5_2k : 5 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by norm_num : 0 < 5) h25
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
              (Nat.prime_five.dvd_of_dvd_pow h5_2k)
            omega
          · rfl
        subst hj2; have hqp := (hP' q (hSP hqS)).1
        have hq199 : 199 ≤ q := by
          by_contra hlt
          have hk3 : k < 3 := by
            by_contra hge
            have hpow : 8 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ k))
            nlinarith
          have hq' : q = 2 ^ k * 25 - 1 := by omega
          rw [hq'] at hqp; interval_cases k <;> norm_num at hqp
        have hqle : β q ≤ 100 / 99 := (hBd q (hSP hqS)).2.trans ((B_anti (by norm_num) hq199).trans (by norm_num))
        have h100le : (100 / 99 : ℚ) ≤ wz5 := by
          rw [hwz5]; by_cases a : no19 <;> simp only [if_pos, if_neg, a] <;> norm_num
        linarith
      · push Not at hex25
        have hbig_ne19 : ∀ q ∈ S, q ≠ 19 → 1279 ≤ q := by
          intro q hqS hq19
          obtain ⟨k, j, hk1, hj, hkj⟩ := hq_form q hqS
          have hj1 : j = 1 := by
            rcases hj with rfl | rfl
            · rfl
            · exfalso; exact hex25 q hqS (hkj ▸ dvd_mul_left 25 _)
          subst hj1; rw [pow_one] at hkj
          have hqp := (hP' q (hSP hqS)).1
          have hq79 : q ≠ 79 := fun he => (Finset.mem_sdiff.mp (hSP hqS)).2 (by simp [F, he])
          have hk8 : 8 ≤ k := by
            by_contra hlt; have hq' : q = 2 ^ k * 5 - 1 := by omega
            rw [hq'] at hqp hq19 hq79
            interval_cases k <;>
              first | (norm_num at hqp; done) | (norm_num at hq19; done) | (norm_num at hq79; done)
          have hpow : 256 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk8)
          omega
        have hc := hcard2 S hSP hS5
        by_cases h19S : 19 ∈ S
        · have hn19 : ¬ no19 := fun h => hno19 h (Finset.mem_sdiff.mp (hSP h19S)).1
          have hwz5_eq : wz5 = b19 * (1280 / 1278) := by rw [hwz5, if_neg hn19]
          rw [hwz5_eq, ← Finset.mul_prod_erase S β h19S, show β 19 = b19 by simp [β]]
          have herase_card : (S.erase 19).card ≤ 1 := by
            have := Finset.card_erase_of_mem h19S; omega
          have herase_le : ∏ x ∈ S.erase 19, β x ≤ 1280 / 1278 := by
            have h1 : ∏ x ∈ S.erase 19, β x ≤ ∏ _ ∈ S.erase 19, (1280 / 1278 : ℚ) := by
              refine Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le) fun x hx => ?_
              have hxS := Finset.mem_of_mem_erase hx
              have hxne := Finset.ne_of_mem_erase hx
              exact (hBd x (hSP hxS)).2.trans ((B_anti (by norm_num) (hbig_ne19 x hxS hxne)).trans (by norm_num))
            rw [Finset.prod_const] at h1
            exact h1.trans ((pow_le_pow_right₀ (by norm_num) herase_card).trans (by norm_num))
          exact mul_le_mul_of_nonneg_left herase_le (by norm_num [b19, b37, b73])
        · have h1 : ∏ x ∈ S, β x ≤ ∏ _ ∈ S, (1280 / 1278 : ℚ) := by
            refine Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) fun x hx => ?_
            have hxne : x ≠ 19 := fun he => h19S (he ▸ hx)
            exact (hBd x (hSP hx)).2.trans ((B_anti (by norm_num) (hbig_ne19 x hx hxne)).trans (by norm_num))
          rw [Finset.prod_const] at h1
          have h2 : (1280 / 1278 : ℚ) ^ S.card ≤ 100 / 99 :=
            (pow_le_pow_right₀ (by norm_num) hc).trans (by norm_num)
          have h100le : (100 / 99 : ℚ) ≤ wz5 := by
            rw [hwz5]; by_cases a : no19 <;> simp only [if_pos, if_neg, a] <;> norm_num
          linarith
    have hM_nn : 0 ≤ (w3 * w7 * b31 * (64 / 63)) * (2048 / 2047) := by
      have hw30 : 0 ≤ w3 := by linarith
      have hw70 : 0 ≤ w7 := by linarith
      have hb310 : 0 ≤ b31 := by norm_num [b31, b61]
      positivity
    have hX : ∏ x ∈ L, β x ≤ ((w3 * w7 * b31 * (64 / 63)) * (2048 / 2047)) * wz5 := by
      rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 5 ∣ x + 1) β, mul_comm]
      exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hM_nn
    have hwz5_nn : 0 ≤ wz5 := by
      rw [hwz5]; by_cases a : no19 <;> simp only [if_pos, if_neg, a] <;> norm_num
    have hmain' := hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))
    exact close_128 hm hmain' (by positivity) (mul_nonneg hM_nn hwz5_nn) (by rw [hKK_val]; exact hnum)
  have h3P : 3 ∈ P := by
    by_contra h3n
    exact run_kill True False False False False (fun _ => h3n) False.elim False.elim False.elim False.elim
      1 ((8 / 7) * ((14 / 13) * ((104 / 103) * (824 / 822))))
      (((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) * (1280 / 1278))
      (by simp) (by simp) (by simp) (by norm_num)
  have h7P : 7 ∈ P := by
    by_contra h7n
    exact run_kill False True False False False False.elim (fun _ => h7n) False.elim False.elim False.elim
      ((4 / 3) * ((12 / 11) * ((44 / 43) * (860 / 858)))) 1
      (((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) * (1280 / 1278))
      (by simp) (by simp) (by simp) (by norm_num)
  have h11_19 : 11 ∈ P ∨ 19 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h11n, h19n⟩ := h
    exact run_kill False False True False True False.elim False.elim (fun _ => h11n) False.elim (fun _ => h19n)
      ((4 / 3) * ((24 / 23) * (230 / 228))) ((8 / 7) * ((14 / 13) * ((104 / 103) * (824 / 822)))) (100 / 99)
      (by simp) (by simp) (by simp) (by norm_num)
  have h13_19 : 13 ∈ P ∨ 19 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h13n, h19n⟩ := h
    exact run_kill False False False True True False.elim False.elim False.elim (fun _ => h13n) (fun _ => h19n)
      ((4 / 3) * ((12 / 11) * ((44 / 43) * (860 / 858)))) ((8 / 7) * (140 / 138)) (100 / 99)
      (by simp) (by simp) (by simp) (by norm_num)
  have h11_13 : 11 ∈ P ∨ 13 ∈ P := by
    by_contra h; push Not at h; obtain ⟨h11n, h13n⟩ := h
    exact run_kill False False True True False False.elim False.elim (fun _ => h11n) (fun _ => h13n) False.elim
      ((4 / 3) * ((24 / 23) * (230 / 228))) ((8 / 7) * (140 / 138))
      (((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))) * (1280 / 1278))
      (by simp) (by simp) (by simp) (by norm_num)
  refine ⟨fun p hp => ?_, ?_⟩
  · fin_cases hp <;> assumption
  · by_cases h11P : 11 ∈ P
    · by_cases h13P : 13 ∈ P
      · exact Or.inl ⟨h11P, h13P⟩
      · exact Or.inr (Or.inl ⟨h11P, h13_19.resolve_left h13P⟩)
    · exact Or.inr (Or.inr ⟨h11_13.resolve_left h11P, h11_19.resolve_left h11P⟩)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hS he hm4 hbig hsv _ _ _ => ?_⟩
  obtain ⟨hP, h5P, E⟩ := setup h hS
  rw [he] at E
  have hnot5 : ¬ 5 ∣ padicValNat 2 n := fun h5m => kill_five_dvd_a hP h5P E hm4 hbig h5m
  have hnot9 : ¬ 9 ∣ padicValNat 2 n := fun h9m => kill_nine_dvd_a hP h5P E hm4 hbig h9m
  by_cases h3m : 3 ∣ padicValNat 2 n
  · have hmod36 : padicValNat 2 n % 36 = 6 ∨ padicValNat 2 n % 36 = 30 := by
      obtain ⟨k, hk⟩ := h3m
      have : ¬ 9 ∣ 3 * k := hk ▸ hnot9
      have hk3 : k % 3 ≠ 0 := fun h0 => this (by obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0; exact ⟨t, by omega⟩)
      omega
    obtain ⟨h6P, hor⟩ := case_three_dvd_a hP h5P E hm4 hbig h3m
    have h6n : ∀ p ∈ ({3, 7, 13, 79, 157, 313} : Finset ℕ), p ∣ n := by
      intro p hp
      have hpP := h6P p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (mem_P_iff_dvd h.2.ne' Nat.prime_three (by norm_num) (by norm_num)).mp hpP
      · exact (mem_P_iff_dvd h.2.ne' (by norm_num) (by norm_num) (by norm_num)).mp hpP
      · exact (mem_P_iff_dvd h.2.ne' (by norm_num) (by norm_num) (by norm_num)).mp hpP
      · exact (mem_P_iff_dvd h.2.ne' (by norm_num) (by norm_num) (by norm_num)).mp hpP
      · exact (mem_P_iff_dvd h.2.ne' (by norm_num) (by norm_num) (by norm_num)).mp hpP
      · exact (mem_P_iff_dvd h.2.ne' (by norm_num) (by norm_num) (by norm_num)).mp hpP
    by_cases h11n : 11 ∣ n
    · exact (h1 n h hS he hmod36 hbig hsv hnot5 h6n h11n).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h11P : 11 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by
        rw [mem_P_iff_dvd h.2.ne' (by norm_num) (by norm_num) (by norm_num)]; exact h11n
      have h19n : 19 ∣ n :=
        (mem_P_iff_dvd h.2.ne' (by norm_num) (by norm_num) (by norm_num)).mp (hor.resolve_left h11P)
      exact (h2 n h hS he hmod36 hbig hsv hnot5 h6n h11n h19n).trans ((le_max_right _ _).trans (le_max_left _ _))
  · obtain ⟨h5fP, hpair⟩ := case_general_e4 hP h5P E hm4 hbig
    have hdvd : ∀ q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)), q ∣ n :=
      fun q hq => Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
    have h5fn : ∀ p ∈ ({3, 7, 79, 157, 313} : Finset ℕ), p ∣ n := fun p hp => hdvd p (h5fP p hp)
    by_cases h19n : 19 ∣ n
    · have h11_13 : 11 ∣ n ∨ 13 ∣ n := by
        rcases hpair with ⟨h11, _⟩ | ⟨h11, _⟩ | ⟨h13, _⟩
        · exact Or.inl (hdvd 11 h11)
        · exact Or.inl (hdvd 11 h11)
        · exact Or.inr (hdvd 13 h13)
      exact (h3 n h hS he hm4 hbig hsv h3m hnot5 h5fn h19n h11_13).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h11_13 : 11 ∣ n ∧ 13 ∣ n := by
        rcases hpair with ⟨h11, h13⟩ | ⟨_, h19⟩ | ⟨_, h19⟩
        · exact ⟨hdvd 11 h11, hdvd 13 h13⟩
        · exact absurd (hdvd 19 h19) h19n
        · exact absurd (hdvd 19 h19) h19n
      have h7fn : ∀ p ∈ ({3, 7, 11, 13, 79, 157, 313} : Finset ℕ), p ∣ n := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h5fn 3 (by decide)
        · exact h5fn 7 (by decide)
        · exact h11_13.1
        · exact h11_13.2
        · exact h5fn 79 (by decide)
        · exact h5fn 157 (by decide)
        · exact h5fn 313 (by decide)
      exact (h4 n h hS he hm4 hbig hsv h3m hnot5 h7fn h19n).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R3
