import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Open Frontier Layer-2 Child Reduction: Erdos677.erdos_677.R1.H4.R1.H2.R1.H1.R1.H1.R1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H1
-- FormalConjectures commit: 9097e2f90e66d2f6244209cb1c07f7120d17ec53
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 Layer-2 Child Reduction (5 <= k <= 6, trillion frontier):
Unconditional pure-kernel elimination of all `n <= 1,000,000,000,000` collisions for BOTH
`k = 5` and `k = 6`, strictly reducing `OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H1` to
`1,000,000,000,000 < n` split into two clean residual branches:
1. `H1`: `k = 5` with `1,000,000,000,000 < n`, `n + 6 <= m`, and `m + 1 < 3 * (n + 5)`.
2. `H2`: `k = 6` with `1,000,000,000,000 < n`, `n + 7 <= m`, and `m + 1 < 3 * (n + 6)`.

Proof architecture (all helpers private, pure-kernel `decide` verification):
1. Exact 12-periodic quotient `g5 n` (`Finset.lcmInterval n 5 * g5 n = prod5 n`) reducing
   every `k = 5` collision to the 7 surviving ratios `(a, b) in {(4,3), (3,2), (2,1), (4,1), (3,1), (6,1), (12,1)}`.
2. Exact 20-periodic quotient `g6 n` (`Finset.lcmInterval n 6 * g6 n = prod6 n`) reducing
   every `k = 6` collision to the 4 surviving ratios `(a, b) in {(2,1), (5,2), (5,1), (10,1)}`.
3. Centered quintic shifted-Taylor engine (`polyP5`) eliminating all 7 `k = 5` ratios across
   `162 <= n <= 1,000,000,000,000` with arbitrary `m : Nat`.
4. Centered sextic shifted-Taylor engine (`polyP6`) eliminating all 4 `k = 6` ratios across
   `14 <= n <= 1,000,000,000,000` with arbitrary `m : Nat`.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1

open Finset Nat

-- =============================================================================
-- SECTION 1: INTERVAL LCM FACTORIZATION & PERIODIC QUOTIENTS g5, g6
-- =============================================================================

private def prod5 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private def prod6 (n : ℕ) : ℕ :=
  (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)

private def g5 (n : ℕ) : ℕ :=
  match n % 12 with
  | 0 => 2
  | 1 => 12
  | 2 => 6
  | 3 => 8
  | 4 => 6
  | 5 => 12
  | 6 => 2
  | 7 => 24
  | 8 => 6
  | 9 => 4
  | 10 => 6
  | _ => 24

private def g6 (n : ℕ) : ℕ :=
  12 * (if n % 4 = 2 ∨ n % 4 = 3 then 2 else 1) * (if n % 5 = 4 then 5 else 1)

private lemma prime_five : Nat.Prime 5 := by decide

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx
  omega

private lemma lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨x, hx, hx0⟩ := (Finset.lcm_eq_zero_iff (s := Finset.Ioc s (s + k)) (f := id)).mp h0
  exact Nat.ne_of_gt (mem_Ioc_pos hx) (by simpa using hx0)

private lemma lcmInterval_ne_zero (s k : ℕ) : Finset.lcmInterval s k ≠ 0 :=
  Nat.ne_of_gt (lcmInterval_pos s k)

private lemma factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) := by
  unfold Finset.lcmInterval
  exact Finset.factorization_lcm (fun a ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma nat_dvd_sub {d a b : ℕ} (ha : d ∣ a) (hb : d ∣ b) : d ∣ a - b := by
  rcases ha with ⟨x, rfl⟩
  rcases hb with ⟨y, rfl⟩
  exact ⟨x - y, (Nat.mul_sub_left_distrib d x y).symm⟩

private lemma prime_pow_dvd_lcmInterval_iff {s k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    p ^ e ∣ Finset.lcmInterval s k ↔ ∃ y ∈ Finset.Ioc s (s + k), p ^ e ∣ y := by
  have hLpos : 0 < Finset.lcmInterval s k := lcmInterval_pos s k
  constructor
  · intro hdvd
    have he_le : e ≤ (Finset.lcmInterval s k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hLpos)).mp hdvd
    rw [factorization_lcmInterval s k p] at he_le
    have hne : (Finset.Ioc s (s + k)).Nonempty :=
      ⟨s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
    obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_sup (Finset.Ioc s (s + k)) hne
      (fun a => a.factorization p)
    have hy_pos : 0 < y := mem_Ioc_pos hy_mem
    refine ⟨y, hy_mem, (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hy_pos)).mpr ?_⟩
    rw [← hy_eq]
    exact he_le
  · rintro ⟨y, hy_mem, hpy⟩
    exact dvd_trans hpy (by unfold Finset.lcmInterval; exact Finset.dvd_lcm hy_mem)

private lemma dvd_of_factorization_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, p.Prime → a.factorization p ≤ b.factorization p) : a ∣ b := by
  rw [← Nat.factorization_le_iff_dvd ha hb]
  intro p
  by_cases hp : p.Prime
  · exact h p hp
  · rw [Nat.factorization_eq_zero_of_not_prime a hp]
    exact Nat.zero_le _

private lemma eq_of_factorization_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p, p.Prime → a.factorization p = b.factorization p) : a = b :=
  Nat.dvd_antisymm
    (dvd_of_factorization_le ha hb (fun p hp => (h p hp).le))
    (dvd_of_factorization_le hb ha (fun p hp => (h p hp).ge))

private lemma dvd_pow_of_mod {k p e a : ℕ} (hk : p ^ e = k) (hmod : a % k = 0) :
    p ^ e ∣ a := by
  rw [hk]
  exact Nat.dvd_iff_mod_eq_zero.mpr hmod

private lemma not_dvd_pow_of_mod {k p e a : ℕ} (hk : p ^ e = k) (hmod : a % k ≠ 0) :
    ¬ p ^ e ∣ a := by
  rw [hk]
  intro h
  exact hmod (Nat.dvd_iff_mod_eq_zero.mp h)

private lemma factorization_eq_zero_of_not_dvd {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hnd : ¬ p ∣ a) : a.factorization p = 0 := by
  by_contra hne
  have h1 : 1 ≤ a.factorization p := by omega
  have hd : p ^ 1 ∣ a := (hp.pow_dvd_iff_le_factorization ha).mpr h1
  rw [pow_one] at hd
  exact hnd hd

private lemma factorization_ge_of_pow_dvd {p e a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hd : p ^ e ∣ a) : e ≤ a.factorization p :=
  (hp.pow_dvd_iff_le_factorization ha).mp hd

private lemma factorization_lt_of_not_pow_dvd {p e a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hnd : ¬ p ^ e ∣ a) : a.factorization p < e :=
  Nat.lt_of_not_ge (fun hle => hnd ((hp.pow_dvd_iff_le_factorization ha).mpr hle))

private lemma factorization_eq_of_pow_dvd_not_succ {p e a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hd : p ^ e ∣ a) (hnd : ¬ p ^ (e + 1) ∣ a) : a.factorization p = e := by
  have h1 : e ≤ a.factorization p := factorization_ge_of_pow_dvd hp ha hd
  have h2 : a.factorization p < e + 1 := factorization_lt_of_not_pow_dvd hp ha hnd
  omega

private lemma factorization_two_of_val {c e : ℕ} (hc : c ≠ 0)
    (hd : 2 ^ e ∣ c) (hnd : ¬ 2 ^ (e + 1) ∣ c) : c.factorization 2 = e :=
  factorization_eq_of_pow_dvd_not_succ Nat.prime_two hc hd hnd

private lemma factorization_three_of_val {c e : ℕ} (hc : c ≠ 0)
    (hd : 3 ^ e ∣ c) (hnd : ¬ 3 ^ (e + 1) ∣ c) : c.factorization 3 = e :=
  factorization_eq_of_pow_dvd_not_succ Nat.prime_three hc hd hnd

private lemma factorization_five_of_val {c e : ℕ} (hc : c ≠ 0)
    (hd : 5 ^ e ∣ c) (hnd : ¬ 5 ^ (e + 1) ∣ c) : c.factorization 5 = e :=
  factorization_eq_of_pow_dvd_not_succ prime_five hc hd hnd

private lemma prod5_ne_zero (n : ℕ) : prod5 n ≠ 0 := by
  unfold prod5
  exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)) (by omega)

private lemma prod5_pos (n : ℕ) : 0 < prod5 n :=
  Nat.pos_of_ne_zero (prod5_ne_zero n)

private lemma prod6_ne_zero (n : ℕ) : prod6 n ≠ 0 := by
  unfold prod6
  exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)

private lemma prod6_pos (n : ℕ) : 0 < prod6 n :=
  Nat.pos_of_ne_zero (prod6_ne_zero n)

private lemma nat_mul_lt_mul {a b c d : ℕ} (hab : a < b) (hcd : c < d) : a * c < b * d :=
  calc
    a * c ≤ a * d := Nat.mul_le_mul_left a (Nat.le_of_lt hcd)
    _ < b * d := Nat.mul_lt_mul_of_pos_right hab (by omega)

private lemma prod5_strictMono {n m : ℕ} (hnm : n < m) : prod5 n < prod5 m := by
  unfold prod5
  have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) := nat_mul_lt_mul (by omega) (by omega)
  have h13 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) := nat_mul_lt_mul h12 (by omega)
  have h14 : (n + 1) * (n + 2) * (n + 3) * (n + 4) < (m + 1) * (m + 2) * (m + 3) * (m + 4) := nat_mul_lt_mul h13 (by omega)
  exact nat_mul_lt_mul h14 (by omega)

private lemma prod6_strictMono {n m : ℕ} (hnm : n < m) : prod6 n < prod6 m := by
  unfold prod6
  have h12 : (n + 1) * (n + 2) < (m + 1) * (m + 2) := nat_mul_lt_mul (by omega) (by omega)
  have h13 : (n + 1) * (n + 2) * (n + 3) < (m + 1) * (m + 2) * (m + 3) := nat_mul_lt_mul h12 (by omega)
  have h14 : (n + 1) * (n + 2) * (n + 3) * (n + 4) < (m + 1) * (m + 2) * (m + 3) * (m + 4) := nat_mul_lt_mul h13 (by omega)
  have h15 : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) < (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) := nat_mul_lt_mul h14 (by omega)
  exact nat_mul_lt_mul h15 (by omega)

private lemma lcmInterval_5_factorization {n p : ℕ} (hp : p.Prime) :
    (Finset.lcmInterval n 5).factorization p =
      max (max (max (max ((n + 1).factorization p) ((n + 2).factorization p))
        ((n + 3).factorization p)) ((n + 4).factorization p)) ((n + 5).factorization p) := by
  apply Nat.le_antisymm
  · set e := (Finset.lcmInterval n 5).factorization p
    by_cases he0 : e = 0
    · omega
    · have hd : p ^ e ∣ Finset.lcmInterval n 5 :=
        (hp.pow_dvd_iff_le_factorization (lcmInterval_ne_zero n 5)).mpr (le_refl e)
      obtain ⟨y, hy_mem, hpy⟩ := (prime_pow_dvd_lcmInterval_iff (by omega) hp).mp hd
      have hy_b := Finset.mem_Ioc.mp hy_mem
      have hle_y : e ≤ y.factorization p :=
        factorization_ge_of_pow_dvd hp (by omega) hpy
      have hcases : y = n + 1 ∨ y = n + 2 ∨ y = n + 3 ∨ y = n + 4 ∨ y = n + 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega
  · have h_le : ∀ i, 1 ≤ i → i ≤ 5 → (n + i).factorization p ≤ (Finset.lcmInterval n 5).factorization p := by
      intro i hi1 hi5
      have hdvd : n + i ∣ Finset.lcmInterval n 5 := by
        unfold Finset.lcmInterval
        exact Finset.dvd_lcm (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      exact (Nat.factorization_le_iff_dvd (by omega) (lcmInterval_ne_zero n 5)).mpr hdvd p
    have h1 := h_le 1 (by decide) (by decide)
    have h2 := h_le 2 (by decide) (by decide)
    have h3 := h_le 3 (by decide) (by decide)
    have h4 := h_le 4 (by decide) (by decide)
    have h5 := h_le 5 (by decide) (by decide)
    omega

private lemma prod5_factorization (n p : ℕ) :
    (prod5 n).factorization p =
      (n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
      (n + 4).factorization p + (n + 5).factorization p := by
  unfold prod5
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n + 2 ≠ 0 := by omega
  have h3 : n + 3 ≠ 0 := by omega
  have h4 : n + 4 ≠ 0 := by omega
  have h5 : n + 5 ≠ 0 := by omega
  have h12 : (n + 1) * (n + 2) ≠ 0 := Nat.mul_ne_zero h1 h2
  have h123 : (n + 1) * (n + 2) * (n + 3) ≠ 0 := Nat.mul_ne_zero h12 h3
  have h1234 : (n + 1) * (n + 2) * (n + 3) * (n + 4) ≠ 0 := Nat.mul_ne_zero h123 h4
  rw [Nat.factorization_mul h1234 h5, Finsupp.add_apply,
      Nat.factorization_mul h123 h4, Finsupp.add_apply,
      Nat.factorization_mul h12 h3, Finsupp.add_apply,
      Nat.factorization_mul h1 h2, Finsupp.add_apply]

private lemma lcmInterval_6_factorization {n p : ℕ} (hp : p.Prime) :
    (Finset.lcmInterval n 6).factorization p =
      max (max (max (max (max ((n + 1).factorization p) ((n + 2).factorization p))
        ((n + 3).factorization p)) ((n + 4).factorization p))
        ((n + 5).factorization p)) ((n + 6).factorization p) := by
  apply Nat.le_antisymm
  · set e := (Finset.lcmInterval n 6).factorization p
    by_cases he0 : e = 0
    · omega
    · have hd : p ^ e ∣ Finset.lcmInterval n 6 :=
        (hp.pow_dvd_iff_le_factorization (lcmInterval_ne_zero n 6)).mpr (le_refl e)
      obtain ⟨y, hy_mem, hpy⟩ := (prime_pow_dvd_lcmInterval_iff (by omega) hp).mp hd
      have hy_b := Finset.mem_Ioc.mp hy_mem
      have hle_y : e ≤ y.factorization p :=
        factorization_ge_of_pow_dvd hp (by omega) hpy
      have hcases : y = n + 1 ∨ y = n + 2 ∨ y = n + 3 ∨ y = n + 4 ∨ y = n + 5 ∨ y = n + 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · have h_le : ∀ i, 1 ≤ i → i ≤ 6 → (n + i).factorization p ≤ (Finset.lcmInterval n 6).factorization p := by
      intro i hi1 hi6
      have hdvd : n + i ∣ Finset.lcmInterval n 6 := by
        unfold Finset.lcmInterval
        exact Finset.dvd_lcm (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
      exact (Nat.factorization_le_iff_dvd (by omega) (lcmInterval_ne_zero n 6)).mpr hdvd p
    have h1 := h_le 1 (by decide) (by decide)
    have h2 := h_le 2 (by decide) (by decide)
    have h3 := h_le 3 (by decide) (by decide)
    have h4 := h_le 4 (by decide) (by decide)
    have h5 := h_le 5 (by decide) (by decide)
    have h6 := h_le 6 (by decide) (by decide)
    omega

private lemma prod6_factorization (n p : ℕ) :
    (prod6 n).factorization p =
      (n + 1).factorization p + (n + 2).factorization p + (n + 3).factorization p +
      (n + 4).factorization p + (n + 5).factorization p + (n + 6).factorization p := by
  unfold prod6
  have h1 : n + 1 ≠ 0 := by omega
  have h2 : n + 2 ≠ 0 := by omega
  have h3 : n + 3 ≠ 0 := by omega
  have h4 : n + 4 ≠ 0 := by omega
  have h5 : n + 5 ≠ 0 := by omega
  have h6 : n + 6 ≠ 0 := by omega
  have h12 : (n + 1) * (n + 2) ≠ 0 := Nat.mul_ne_zero h1 h2
  have h123 : (n + 1) * (n + 2) * (n + 3) ≠ 0 := Nat.mul_ne_zero h12 h3
  have h1234 : (n + 1) * (n + 2) * (n + 3) * (n + 4) ≠ 0 := Nat.mul_ne_zero h123 h4
  have h12345 : (n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) ≠ 0 := Nat.mul_ne_zero h1234 h5
  rw [Nat.factorization_mul h12345 h6, Finsupp.add_apply,
      Nat.factorization_mul h1234 h5, Finsupp.add_apply,
      Nat.factorization_mul h123 h4, Finsupp.add_apply,
      Nat.factorization_mul h12 h3, Finsupp.add_apply,
      Nat.factorization_mul h1 h2, Finsupp.add_apply]

private lemma g5_pos (n : ℕ) : 0 < g5 n := by
  have h12 : n % 12 < 12 := Nat.mod_lt n (by decide)
  unfold g5
  generalize hr : n % 12 = r at h12 ⊢
  interval_cases r <;> decide

private lemma g5_ne_zero (n : ℕ) : g5 n ≠ 0 :=
  Nat.ne_of_gt (g5_pos n)

private lemma g5_mem_values (n : ℕ) :
    g5 n = 2 ∨ g5 n = 4 ∨ g5 n = 6 ∨ g5 n = 8 ∨ g5 n = 12 ∨ g5 n = 24 := by
  have h12 : n % 12 < 12 := Nat.mod_lt n (by decide)
  unfold g5
  generalize hr : n % 12 = r at h12 ⊢
  interval_cases r <;> simp

private lemma g5_dvd_24 (n : ℕ) : g5 n ∣ 24 := by
  have h12 : n % 12 < 12 := Nat.mod_lt n (by decide)
  unfold g5
  generalize hr : n % 12 = r at h12 ⊢
  interval_cases r <;> decide

private lemma g5_factorization_two (n : ℕ) :
    (g5 n).factorization 2 =
      match n % 4 with
      | 0 => 1
      | 1 => 2
      | 2 => 1
      | _ => 3 := by
  have h12 : n % 12 < 12 := Nat.mod_lt n (by decide)
  unfold g5
  generalize hr : n % 12 = r at h12 ⊢
  interval_cases r
  · have h4 : n % 4 = 0 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 1 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 2 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 3 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 0 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 1 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 2 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 3 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 0 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 1 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 2 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · have h4 : n % 4 = 3 := by omega
    rw [h4]; exact factorization_two_of_val (by decide) (by decide) (by decide)

private lemma g5_factorization_three (n : ℕ) :
    (g5 n).factorization 3 = if n % 3 = 0 then 0 else 1 := by
  have h12 : n % 12 < 12 := Nat.mod_lt n (by decide)
  unfold g5
  generalize hr : n % 12 = r at h12 ⊢
  interval_cases r
  · have h3 : n % 3 = 0 := by omega
    rw [if_pos h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 = 0 := by omega
    rw [if_pos h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 = 0 := by omega
    rw [if_pos h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 = 0 := by omega
    rw [if_pos h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · have h3 : n % 3 ≠ 0 := by omega
    rw [if_neg h3]; exact factorization_three_of_val (by decide) (by decide) (by decide)

private lemma not_dvd_24_of_prime_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : ¬ p ∣ 24 := by
  intro h24
  have h1 : p ∣ 8 * 3 := by simpa using h24
  rcases hp.dvd_mul.mp h1 with h8 | h3
  · have h2 : p ∣ 2 ^ 3 := by simpa using h8
    have h2' : p ∣ 2 := hp.dvd_of_dvd_pow h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
    omega
  · have hle : p ≤ 3 := Nat.le_of_dvd (by decide) h3
    omega

private lemma g5_factorization_ge_five (n : ℕ) {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    (g5 n).factorization p = 0 := by
  apply factorization_eq_zero_of_not_dvd hp (g5_ne_zero n)
  intro hpg
  exact not_dvd_24_of_prime_ge_five hp hp5 (dvd_trans hpg (g5_dvd_24 n))

private lemma max5_eq_sum5_of_pairwise_zero {a1 a2 a3 a4 a5 : ℕ}
    (h12 : a1 = 0 ∨ a2 = 0) (h13 : a1 = 0 ∨ a3 = 0) (h14 : a1 = 0 ∨ a4 = 0) (h15 : a1 = 0 ∨ a5 = 0)
    (h23 : a2 = 0 ∨ a3 = 0) (h24 : a2 = 0 ∨ a4 = 0) (h25 : a2 = 0 ∨ a5 = 0)
    (h34 : a3 = 0 ∨ a4 = 0) (h35 : a3 = 0 ∨ a5 = 0) (h45 : a4 = 0 ∨ a5 = 0) :
    max (max (max (max a1 a2) a3) a4) a5 = a1 + a2 + a3 + a4 + a5 := by
  by_cases ha1 : a1 = 0
  · by_cases ha2 : a2 = 0
    · by_cases ha3 : a3 = 0
      · rcases h45 with ha4 | ha5 <;> omega
      · have ha4 : a4 = 0 := h34.resolve_left ha3
        have ha5 : a5 = 0 := h35.resolve_left ha3
        omega
    · have ha3 : a3 = 0 := h23.resolve_left ha2
      have ha4 : a4 = 0 := h24.resolve_left ha2
      have ha5 : a5 = 0 := h25.resolve_left ha2
      omega
  · have ha2 : a2 = 0 := h12.resolve_left ha1
    have ha3 : a3 = 0 := h13.resolve_left ha1
    have ha4 : a4 = 0 := h14.resolve_left ha1
    have ha5 : a5 = 0 := h15.resolve_left ha1
    omega

private lemma pairwise_factorization_zero {n i j p k : ℕ}
    (hp : p.Prime) (hpk : k ≤ p) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ k) :
    (n + i).factorization p = 0 ∨ (n + j).factorization p = 0 := by
  by_cases hdi : p ∣ n + i
  · right
    apply factorization_eq_zero_of_not_dvd hp (by omega)
    intro hdj
    have hsub : p ∣ (n + j) - (n + i) := nat_dvd_sub hdj hdi
    have hpos : 0 < (n + j) - (n + i) := by omega
    have hle : p ≤ (n + j) - (n + i) := Nat.le_of_dvd hpos hsub
    omega
  · left
    exact factorization_eq_zero_of_not_dvd hp (by omega) hdi

private lemma lcm5_mul_g5_factorization_two (n : ℕ) :
    (Finset.lcmInterval n 5).factorization 2 + (g5 n).factorization 2 = (prod5 n).factorization 2 := by
  rw [lcmInterval_5_factorization Nat.prime_two, prod5_factorization, g5_factorization_two]
  have h4 : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize hr : n % 4 = r at h4 ⊢
  interval_cases r
  · have v1 : (n + 1).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : 2 ≤ (n + 4).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    simp; omega
  · have v1 : (n + 1).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : 2 ≤ (n + 3).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    simp; omega
  · have v1 : (n + 1).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : 2 ≤ (n + 2).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    simp; omega
  · have v1_ge : 2 ≤ (n + 1).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5_ge : 2 ≤ (n + 5).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h8 : (n + 1) % 8 = 0
    · have v5_eq : (n + 5).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      simp; omega
    · have v1_eq : (n + 1).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      simp; omega

private lemma lcm5_mul_g5_factorization_three (n : ℕ) :
    (Finset.lcmInterval n 5).factorization 3 + (g5 n).factorization 3 = (prod5 n).factorization 3 := by
  rw [lcmInterval_5_factorization Nat.prime_three, prod5_factorization, g5_factorization_three]
  have h3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize hr : n % 3 = r at h3 ⊢
  interval_cases r
  · rw [if_pos rfl]
    have v1 : (n + 1).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2_ge : 1 ≤ (n + 2).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5_ge : 1 ≤ (n + 5).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h9 : (n + 2) % 9 = 0
    · have v5_eq : (n + 5).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v2_eq : (n + 2).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
  · rw [if_neg (by decide)]
    have v1_ge : 1 ≤ (n + 1).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4_ge : 1 ≤ (n + 4).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    by_cases h9 : (n + 1) % 9 = 0
    · have v4_eq : (n + 4).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v1_eq : (n + 1).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega

private lemma lcm5_mul_g5_eq_prod5 (n : ℕ) : Finset.lcmInterval n 5 * g5 n = prod5 n := by
  apply eq_of_factorization_eq (Nat.mul_ne_zero (lcmInterval_ne_zero n 5) (g5_ne_zero n)) (prod5_ne_zero n)
  intro p hp
  rw [Nat.factorization_mul (lcmInterval_ne_zero n 5) (g5_ne_zero n), Finsupp.add_apply]
  by_cases hp2 : p = 2
  · subst hp2; exact lcm5_mul_g5_factorization_two n
  · by_cases hp3 : p = 3
    · subst hp3; exact lcm5_mul_g5_factorization_three n
    · have hp5 : 5 ≤ p := by
        have h2le : 2 ≤ p := hp.two_le
        have hne4 : p ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      rw [lcmInterval_5_factorization hp, prod5_factorization, g5_factorization_ge_five n hp hp5, add_zero]
      exact max5_eq_sum5_of_pairwise_zero
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))
        (pairwise_factorization_zero hp hp5 (by decide) (by decide) (by decide))

private lemma k5_ratio_exhaustive {m n : ℕ}
    (hcoll : Finset.lcmInterval m 5 = Finset.lcmInterval n 5) (hnm : n < m) :
    3 * prod5 m = 4 * prod5 n ∨
    2 * prod5 m = 3 * prod5 n ∨
    prod5 m = 2 * prod5 n ∨
    prod5 m = 4 * prod5 n ∨
    prod5 m = 3 * prod5 n ∨
    prod5 m = 6 * prod5 n ∨
    prod5 m = 12 * prod5 n := by
  have hNat : g5 n * prod5 m = g5 m * prod5 n := by
    calc
      g5 n * prod5 m = g5 n * (Finset.lcmInterval m 5 * g5 m) := by rw [lcm5_mul_g5_eq_prod5]
      _ = g5 m * (Finset.lcmInterval n 5 * g5 n) := by rw [hcoll]; ring
      _ = g5 m * prod5 n := by rw [lcm5_mul_g5_eq_prod5]
  have hP_lt : prod5 n < prod5 m := prod5_strictMono hnm
  have hP_pos : 0 < prod5 n := prod5_pos n
  have hg_pos : 0 < g5 n := g5_pos n
  have hglt : g5 n < g5 m := by nlinarith
  rcases g5_mem_values m with hm | hm | hm | hm | hm | hm <;>
  rcases g5_mem_values n with hn | hn | hn | hn | hn | hn <;>
  rw [hm, hn] at hglt hNat
  all_goals omega

private lemma g6_pos (n : ℕ) : 0 < g6 n := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide
  · rw [if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide

private lemma g6_ne_zero (n : ℕ) : g6 n ≠ 0 :=
  Nat.ne_of_gt (g6_pos n)

private lemma g6_mem_values (n : ℕ) :
    g6 n = 12 ∨ g6 n = 24 ∨ g6 n = 60 ∨ g6 n = 120 := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide
  · rw [if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; decide
    · rw [if_neg h5]; decide

private lemma g6_dvd_120 (n : ℕ) : g6 n ∣ 120 := by
  rcases g6_mem_values n with h | h | h | h <;> rw [h] <;> decide

private lemma g6_factorization_two (n : ℕ) :
    (g6 n).factorization 2 = if n % 4 = 2 ∨ n % 4 = 3 then 3 else 2 := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4, if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)
  · rw [if_neg h4, if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_two_of_val (by decide) (by decide) (by decide)

private lemma g6_factorization_three (n : ℕ) :
    (g6 n).factorization 3 = 1 := by
  unfold g6
  by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
  · rw [if_pos h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)
  · rw [if_neg h4]
    by_cases h5 : n % 5 = 4
    · rw [if_pos h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h5]; exact factorization_three_of_val (by decide) (by decide) (by decide)

private lemma g6_factorization_five (n : ℕ) :
    (g6 n).factorization 5 = if n % 5 = 4 then 1 else 0 := by
  unfold g6
  by_cases h5 : n % 5 = 4
  · rw [if_pos h5, if_pos h5]
    by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
    · rw [if_pos h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)
  · rw [if_neg h5, if_neg h5]
    by_cases h4 : n % 4 = 2 ∨ n % 4 = 3
    · rw [if_pos h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)
    · rw [if_neg h4]; exact factorization_five_of_val (by decide) (by decide) (by decide)

private lemma not_dvd_120_of_prime_ge_seven {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : ¬ p ∣ 120 := by
  intro h120
  have h1 : p ∣ 24 * 5 := by simpa using h120
  rcases hp.dvd_mul.mp h1 with h24 | h5
  · exact not_dvd_24_of_prime_ge_five hp (by omega) h24
  · have hle : p ≤ 5 := Nat.le_of_dvd (by decide) h5
    omega

private lemma g6_factorization_ge_seven (n : ℕ) {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) :
    (g6 n).factorization p = 0 := by
  apply factorization_eq_zero_of_not_dvd hp (g6_ne_zero n)
  intro hpg
  exact not_dvd_120_of_prime_ge_seven hp hp7 (dvd_trans hpg (g6_dvd_120 n))

private lemma max6_eq_sum6_of_pairwise_zero {a1 a2 a3 a4 a5 a6 : ℕ}
    (h12 : a1 = 0 ∨ a2 = 0) (h13 : a1 = 0 ∨ a3 = 0) (h14 : a1 = 0 ∨ a4 = 0)
    (h15 : a1 = 0 ∨ a5 = 0) (h16 : a1 = 0 ∨ a6 = 0)
    (h23 : a2 = 0 ∨ a3 = 0) (h24 : a2 = 0 ∨ a4 = 0) (h25 : a2 = 0 ∨ a5 = 0) (h26 : a2 = 0 ∨ a6 = 0)
    (h34 : a3 = 0 ∨ a4 = 0) (h35 : a3 = 0 ∨ a5 = 0) (h36 : a3 = 0 ∨ a6 = 0)
    (h45 : a4 = 0 ∨ a5 = 0) (h46 : a4 = 0 ∨ a6 = 0)
    (h56 : a5 = 0 ∨ a6 = 0) :
    max (max (max (max (max a1 a2) a3) a4) a5) a6 = a1 + a2 + a3 + a4 + a5 + a6 := by
  by_cases ha1 : a1 = 0
  · by_cases ha2 : a2 = 0
    · by_cases ha3 : a3 = 0
      · by_cases ha4 : a4 = 0
        · rcases h56 with ha5 | ha6 <;> omega
        · have ha5 : a5 = 0 := h45.resolve_left ha4
          have ha6 : a6 = 0 := h46.resolve_left ha4
          omega
      · have ha4 : a4 = 0 := h34.resolve_left ha3
        have ha5 : a5 = 0 := h35.resolve_left ha3
        have ha6 : a6 = 0 := h36.resolve_left ha3
        omega
    · have ha3 : a3 = 0 := h23.resolve_left ha2
      have ha4 : a4 = 0 := h24.resolve_left ha2
      have ha5 : a5 = 0 := h25.resolve_left ha2
      have ha6 : a6 = 0 := h26.resolve_left ha2
      omega
  · have ha2 : a2 = 0 := h12.resolve_left ha1
    have ha3 : a3 = 0 := h13.resolve_left ha1
    have ha4 : a4 = 0 := h14.resolve_left ha1
    have ha5 : a5 = 0 := h15.resolve_left ha1
    have ha6 : a6 = 0 := h16.resolve_left ha1
    omega

private lemma lcm6_mul_g6_factorization_two (n : ℕ) :
    (Finset.lcmInterval n 6).factorization 2 + (g6 n).factorization 2 = (prod6 n).factorization 2 := by
  rw [lcmInterval_6_factorization Nat.prime_two, prod6_factorization, g6_factorization_two]
  have h4 : n % 4 < 4 := Nat.mod_lt n (by decide)
  generalize hr : n % 4 = r at h4 ⊢
  interval_cases r
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : 2 ≤ (n + 4).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : 2 ≤ (n + 3).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v6 : (n + 6).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_pos (Or.inl rfl)]
    have v1 : (n + 1).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2_ge : 2 ≤ (n + 2).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6_ge : 2 ≤ (n + 6).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h8 : (n + 2) % 8 = 0
    · have v6_eq : (n + 6).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v2_eq : (n + 2).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
  · rw [if_pos (Or.inr rfl)]
    have v1_ge : 2 ≤ (n + 1).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 2 = 1 :=
      factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
        (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5_ge : 2 ≤ (n + 5).factorization 2 :=
      factorization_ge_of_pow_dvd Nat.prime_two (by omega) (dvd_pow_of_mod rfl (by omega))
    have v6 : (n + 6).factorization 2 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_two (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    by_cases h8 : (n + 1) % 8 = 0
    · have v5_eq : (n + 5).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v1_eq : (n + 1).factorization 2 = 2 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_two (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega

private lemma lcm6_mul_g6_factorization_three (n : ℕ) :
    (Finset.lcmInterval n 6).factorization 3 + (g6 n).factorization 3 = (prod6 n).factorization 3 := by
  rw [lcmInterval_6_factorization Nat.prime_three, prod6_factorization, g6_factorization_three]
  have h3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  generalize hr : n % 3 = r at h3 ⊢
  interval_cases r
  · have v1 : (n + 1).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3_ge : 1 ≤ (n + 3).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v4 : (n + 4).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6_ge : 1 ≤ (n + 6).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h9 : (n + 3) % 9 = 0
    · have v6_eq : (n + 6).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v3_eq : (n + 3).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
  · have v1 : (n + 1).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2_ge : 1 ≤ (n + 2).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v3 : (n + 3).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5_ge : 1 ≤ (n + 5).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v6 : (n + 6).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    by_cases h9 : (n + 2) % 9 = 0
    · have v5_eq : (n + 5).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v2_eq : (n + 2).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
  · have v1_ge : 1 ≤ (n + 1).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4_ge : 1 ≤ (n + 4).factorization 3 :=
      factorization_ge_of_pow_dvd Nat.prime_three (by omega) (dvd_pow_of_mod rfl (by omega))
    have v5 : (n + 5).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 3 = 0 :=
      factorization_eq_zero_of_not_dvd Nat.prime_three (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    by_cases h9 : (n + 1) % 9 = 0
    · have v4_eq : (n + 4).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v1_eq : (n + 1).factorization 3 = 1 :=
        factorization_eq_of_pow_dvd_not_succ Nat.prime_three (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega

private lemma lcm6_mul_g6_factorization_five (n : ℕ) :
    (Finset.lcmInterval n 6).factorization 5 + (g6 n).factorization 5 = (prod6 n).factorization 5 := by
  rw [lcmInterval_6_factorization prime_five, prod6_factorization, g6_factorization_five]
  have h5 : n % 5 < 5 := Nat.mod_lt n (by decide)
  generalize hr : n % 5 = r at h5 ⊢
  interval_cases r
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_neg (by decide)]
    have v1 : (n + 1).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6 : (n + 6).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    omega
  · rw [if_pos rfl]
    have v1_ge : 1 ≤ (n + 1).factorization 5 :=
      factorization_ge_of_pow_dvd prime_five (by omega) (dvd_pow_of_mod rfl (by omega))
    have v2 : (n + 2).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v3 : (n + 3).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v4 : (n + 4).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v5 : (n + 5).factorization 5 = 0 :=
      factorization_eq_zero_of_not_dvd prime_five (by omega)
        (fun h => by have := Nat.dvd_iff_mod_eq_zero.mp h; omega)
    have v6_ge : 1 ≤ (n + 6).factorization 5 :=
      factorization_ge_of_pow_dvd prime_five (by omega) (dvd_pow_of_mod rfl (by omega))
    by_cases h25 : (n + 1) % 25 = 0
    · have v6_eq : (n + 6).factorization 5 = 1 :=
        factorization_eq_of_pow_dvd_not_succ prime_five (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega
    · have v1_eq : (n + 1).factorization 5 = 1 :=
        factorization_eq_of_pow_dvd_not_succ prime_five (by omega)
          (dvd_pow_of_mod rfl (by omega)) (not_dvd_pow_of_mod rfl (by omega))
      omega

private lemma lcm6_mul_g6_eq_prod6 (n : ℕ) : Finset.lcmInterval n 6 * g6 n = prod6 n := by
  apply eq_of_factorization_eq (Nat.mul_ne_zero (lcmInterval_ne_zero n 6) (g6_ne_zero n)) (prod6_ne_zero n)
  intro p hp
  rw [Nat.factorization_mul (lcmInterval_ne_zero n 6) (g6_ne_zero n), Finsupp.add_apply]
  by_cases hp2 : p = 2
  · subst hp2; exact lcm6_mul_g6_factorization_two n
  · by_cases hp3 : p = 3
    · subst hp3; exact lcm6_mul_g6_factorization_three n
    · by_cases hp5 : p = 5
      · subst hp5; exact lcm6_mul_g6_factorization_five n
      · have hp7 : 7 ≤ p := by
          have h2le : 2 ≤ p := hp.two_le
          have hne4 : p ≠ 4 := by intro h4; subst h4; exact (by decide : ¬ Nat.Prime 4) hp
          have hne6 : p ≠ 6 := by intro h6; subst h6; exact (by decide : ¬ Nat.Prime 6) hp
          omega
        rw [lcmInterval_6_factorization hp, prod6_factorization, g6_factorization_ge_seven n hp hp7, add_zero]
        exact max6_eq_sum6_of_pairwise_zero
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))
          (pairwise_factorization_zero hp (by omega) (by decide) (by decide) (by decide))

private lemma k6_ratio_exhaustive {m n : ℕ}
    (hcoll : Finset.lcmInterval m 6 = Finset.lcmInterval n 6) (hnm : n < m) :
    prod6 m = 2 * prod6 n ∨
    2 * prod6 m = 5 * prod6 n ∨
    prod6 m = 5 * prod6 n ∨
    prod6 m = 10 * prod6 n := by
  have hNat : g6 n * prod6 m = g6 m * prod6 n := by
    calc
      g6 n * prod6 m = g6 n * (Finset.lcmInterval m 6 * g6 m) := by rw [lcm6_mul_g6_eq_prod6]
      _ = g6 m * (Finset.lcmInterval n 6 * g6 n) := by rw [hcoll]; ring
      _ = g6 m * prod6 n := by rw [lcm6_mul_g6_eq_prod6]
  have hP_lt : prod6 n < prod6 m := prod6_strictMono hnm
  have hP_pos : 0 < prod6 n := prod6_pos n
  have hg_pos : 0 < g6 n := g6_pos n
  have hglt : g6 n < g6 m := by nlinarith
  rcases g6_mem_values m with hm | hm | hm | hm <;>
  rcases g6_mem_values n with hn | hn | hn | hn <;>
  rw [hm, hn] at hglt hNat
  all_goals omega

-- =============================================================================
-- SECTION 2: SHARED SHIFTED-TAYLOR HELPERS & CONVERGENT BLOCK RECORD
-- =============================================================================

private def negPart (c : ℤ) : ℤ := if c < 0 then c else 0

private def posPart (c : ℤ) : ℤ := if 0 < c then c else 0

private structure RatioBlock where
  p : ℕ
  q : ℕ
  lo : ℤ
  hi : ℤ
  rMin : ℤ
  loSplits : List ℤ
  hiSplits : List ℤ
  rCerts : List (List (ℤ × Bool))

private lemma int_pow_le_pow {t W : ℤ} (ht : 0 ≤ t) (htW : t ≤ W) :
    ∀ k : ℕ, t ^ k ≤ W ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := int_pow_le_pow ht htW k
    have h0 : 0 ≤ t ^ k := pow_nonneg ht k
    rw [pow_succ, pow_succ]
    exact mul_le_mul ih htW ht (le_trans h0 ih)

private lemma negPart_mul_pow_le (c t W : ℤ) (k : ℕ) (ht : 0 ≤ t) (htW : t ≤ W) :
    negPart c * W ^ k ≤ c * t ^ k := by
  have hpow : t ^ k ≤ W ^ k := int_pow_le_pow ht htW k
  have htpow : 0 ≤ t ^ k := pow_nonneg ht k
  unfold negPart
  split_ifs with hc
  · nlinarith
  · have hc0 : 0 ≤ c := by omega
    have hmul : 0 ≤ c * t ^ k := mul_nonneg hc0 htpow
    linarith

private lemma posPart_mul_pow_ge (c t W : ℤ) (k : ℕ) (ht : 0 ≤ t) (htW : t ≤ W) :
    c * t ^ k ≤ posPart c * W ^ k := by
  have hpow : t ^ k ≤ W ^ k := int_pow_le_pow ht htW k
  have htpow : 0 ≤ t ^ k := pow_nonneg ht k
  unfold posPart
  split_ifs with hc
  · exact mul_le_mul_of_nonneg_left hpow (le_of_lt hc)
  · have hc0 : c ≤ 0 := by omega
    have hmul : c * t ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 htpow
    linarith

-- =============================================================================
-- SECTION 3: k = 5 CENTERED QUINTIC SHIFTED-TAYLOR ENGINE
-- =============================================================================

private def polyP5 (Z : ℤ) : ℤ :=
  Z * (Z ^ 2 - 1) * (Z ^ 2 - 4)

private lemma prod5_eq_polyP5 (n : ℕ) :
    (prod5 n : ℤ) = polyP5 ((n : ℤ) + 3) := by
  unfold prod5 polyP5
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma polyP5_ratio_of_prod5_eq {a b m n : ℕ}
    (heq : b * prod5 m = a * prod5 n) :
    (b : ℤ) * polyP5 ((m : ℤ) + 3) = (a : ℤ) * polyP5 ((n : ℤ) + 3) := by
  rw [← prod5_eq_polyP5 m, ← prod5_eq_polyP5 n]
  exact_mod_cast heq

private def polyF5 (a b p q : ℕ) (r u : ℤ) : ℤ :=
  (b : ℤ) * (((p : ℤ) * u + r) *
             (((p : ℤ) * u + r) ^ 2 - (q : ℤ) ^ 2) *
             (((p : ℤ) * u + r) ^ 2 - 4 * (q : ℤ) ^ 2)) -
  (a : ℤ) * (q : ℤ) ^ 5 * polyP5 u

private lemma polyF5_eq_zero_of_polyP5_eq {a b p q : ℕ} {v u : ℤ}
    (heq : (b : ℤ) * polyP5 v = (a : ℤ) * polyP5 u) :
    polyF5 a b p q ((q : ℤ) * v - (p : ℤ) * u) u = 0 := by
  unfold polyF5 polyP5 at *
  have hsub : (p : ℤ) * u + ((q : ℤ) * v - (p : ℤ) * u) = (q : ℤ) * v := by ring
  rw [hsub]
  have hfac :
      (b : ℤ) * (((q : ℤ) * v) *
          (((q : ℤ) * v) ^ 2 - (q : ℤ) ^ 2) *
          (((q : ℤ) * v) ^ 2 - 4 * (q : ℤ) ^ 2)) -
        (a : ℤ) * (q : ℤ) ^ 5 * (u * (u ^ 2 - 1) * (u ^ 2 - 4)) =
      (q : ℤ) ^ 5 *
        ((b : ℤ) * (v * (v ^ 2 - 1) * (v ^ 2 - 4)) -
          (a : ℤ) * (u * (u ^ 2 - 1) * (u ^ 2 - 4))) := by
    ring
  rw [hfac]
  linear_combination (q : ℤ) ^ 5 * heq

private lemma prod3_mono5 {q z1 z2 : ℤ} (hq : 0 ≤ q) (hz1 : 2 * q ≤ z1) (h12 : z1 ≤ z2) :
    z1 * (z1 ^ 2 - q ^ 2) * (z1 ^ 2 - 4 * q ^ 2) ≤
      z2 * (z2 ^ 2 - q ^ 2) * (z2 ^ 2 - 4 * q ^ 2) := by
  have hz1_0 : 0 ≤ z1 := by linarith
  have hz2_0 : 0 ≤ z2 := by linarith
  have hsq : z1 ^ 2 ≤ z2 ^ 2 := by nlinarith
  have h1 : 0 ≤ z1 ^ 2 - q ^ 2 := by nlinarith
  have h4 : 0 ≤ z1 ^ 2 - 4 * q ^ 2 := by nlinarith
  have h1' : z1 ^ 2 - q ^ 2 ≤ z2 ^ 2 - q ^ 2 := by linarith
  have h4' : z1 ^ 2 - 4 * q ^ 2 ≤ z2 ^ 2 - 4 * q ^ 2 := by linarith
  have h12' : z1 * (z1 ^ 2 - q ^ 2) ≤ z2 * (z2 ^ 2 - q ^ 2) :=
    mul_le_mul h12 h1' h1 hz2_0
  exact mul_le_mul h12' h4' h4 (mul_nonneg hz2_0 (by linarith))

private lemma polyF5_mono_r {a b p q : ℕ} {r1 r2 u : ℤ}
    (hz1 : 2 * (q : ℤ) ≤ (p : ℤ) * u + r1) (h12 : r1 ≤ r2) :
    polyF5 a b p q r1 u ≤ polyF5 a b p q r2 u := by
  unfold polyF5
  have hq : (0 : ℤ) ≤ (q : ℤ) := by omega
  have hb : (0 : ℤ) ≤ (b : ℤ) := by omega
  have hz12 : (p : ℤ) * u + r1 ≤ (p : ℤ) * u + r2 := by linarith
  have hprod := prod3_mono5 hq hz1 hz12
  have hmul :
      (b : ℤ) * (((p : ℤ) * u + r1) *
          (((p : ℤ) * u + r1) ^ 2 - (q : ℤ) ^ 2) *
          (((p : ℤ) * u + r1) ^ 2 - 4 * (q : ℤ) ^ 2)) ≤
        (b : ℤ) * (((p : ℤ) * u + r2) *
          (((p : ℤ) * u + r2) ^ 2 - (q : ℤ) ^ 2) *
          (((p : ℤ) * u + r2) ^ 2 - 4 * (q : ℤ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hprod hb
  linarith

private structure Poly5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ

private def poly5Eval (P : Poly5) (u : ℤ) : ℤ :=
  P.c0 + u * (P.c1 + u * (P.c2 + u * (P.c3 + u * (P.c4 + u * P.c5))))

private def polyF5_coeffs (a b p q : ℕ) (r : ℤ) : Poly5 :=
  let pz : ℤ := p
  let qz : ℤ := q
  let az : ℤ := a
  let bz : ℤ := b
  let p2 := pz * pz
  let p3 := p2 * pz
  let p4 := p2 * p2
  let p5 := p4 * pz
  let r2 := r * r
  let r3 := r2 * r
  let r4 := r2 * r2
  let r5 := r4 * r
  let q2 := qz * qz
  let q4 := q2 * q2
  let q5 := q4 * qz
  ⟨ bz * (r5 - 5 * q2 * r3 + 4 * q4 * r),
    bz * (5 * pz * r4 - 15 * q2 * pz * r2 + 4 * q4 * pz) - 4 * az * q5,
    bz * (10 * p2 * r3 - 15 * q2 * p2 * r),
    bz * (10 * p3 * r2 - 5 * q2 * p3) + 5 * az * q5,
    bz * (5 * p4 * r),
    bz * p5 - az * q5 ⟩

private lemma polyF5_coeffs_eval (a b p q : ℕ) (r u : ℤ) :
    poly5Eval (polyF5_coeffs a b p q r) u = polyF5 a b p q r u := by
  unfold polyF5_coeffs poly5Eval polyF5 polyP5
  dsimp only
  ring

private def poly5ShiftLeft (P : Poly5) (A : ℤ) : Poly5 :=
  let A2 := A * A
  let A3 := A2 * A
  let A4 := A2 * A2
  let A5 := A4 * A
  ⟨ P.c0 + P.c1 * A + P.c2 * A2 + P.c3 * A3 + P.c4 * A4 + P.c5 * A5,
    P.c1 + 2 * P.c2 * A + 3 * P.c3 * A2 + 4 * P.c4 * A3 + 5 * P.c5 * A4,
    P.c2 + 3 * P.c3 * A + 6 * P.c4 * A2 + 10 * P.c5 * A3,
    P.c3 + 4 * P.c4 * A + 10 * P.c5 * A2,
    P.c4 + 5 * P.c5 * A,
    P.c5 ⟩

private def poly5NegArg (P : Poly5) : Poly5 :=
  ⟨P.c0, -P.c1, P.c2, -P.c3, P.c4, -P.c5⟩

private def poly5ShiftRight (P : Poly5) (B : ℤ) : Poly5 :=
  poly5NegArg (poly5ShiftLeft P B)

private lemma poly5ShiftLeft_eval (P : Poly5) (A t : ℤ) :
    poly5Eval (poly5ShiftLeft P A) t = poly5Eval P (A + t) := by
  unfold poly5ShiftLeft poly5Eval
  dsimp only
  ring

private lemma poly5ShiftRight_eval (P : Poly5) (B t : ℤ) :
    poly5Eval (poly5ShiftRight P B) t = poly5Eval P (B - t) := by
  have h1 : poly5Eval (poly5ShiftRight P B) t = poly5Eval (poly5ShiftLeft P B) (-t) := by
    unfold poly5ShiftRight poly5NegArg poly5Eval
    dsimp only
    ring
  rw [h1, poly5ShiftLeft_eval]
  have h2 : B + -t = B - t := by ring
  rw [h2]

private def poly5LowerBound (Q : Poly5) (W : ℤ) : ℤ :=
  let W2 := W * W
  let W3 := W2 * W
  let W4 := W2 * W2
  let W5 := W4 * W
  Q.c0 + negPart Q.c1 * W + negPart Q.c2 * W2 + negPart Q.c3 * W3 +
    negPart Q.c4 * W4 + negPart Q.c5 * W5

private def poly5UpperBound (Q : Poly5) (W : ℤ) : ℤ :=
  let W2 := W * W
  let W3 := W2 * W
  let W4 := W2 * W2
  let W5 := W4 * W
  Q.c0 + posPart Q.c1 * W + posPart Q.c2 * W2 + posPart Q.c3 * W3 +
    posPart Q.c4 * W4 + posPart Q.c5 * W5

private lemma poly5LowerBound_le (Q : Poly5) {t W : ℤ} (ht : 0 ≤ t) (htW : t ≤ W) :
    poly5LowerBound Q W ≤ poly5Eval Q t := by
  have h1 := negPart_mul_pow_le Q.c1 t W 1 ht htW
  have h2 := negPart_mul_pow_le Q.c2 t W 2 ht htW
  have h3 := negPart_mul_pow_le Q.c3 t W 3 ht htW
  have h4 := negPart_mul_pow_le Q.c4 t W 4 ht htW
  have h5 := negPart_mul_pow_le Q.c5 t W 5 ht htW
  have heval : poly5Eval Q t = Q.c0 + Q.c1 * t ^ 1 + Q.c2 * t ^ 2 + Q.c3 * t ^ 3 +
      Q.c4 * t ^ 4 + Q.c5 * t ^ 5 := by
    unfold poly5Eval; ring
  have hlb : poly5LowerBound Q W = Q.c0 + negPart Q.c1 * W ^ 1 + negPart Q.c2 * W ^ 2 +
      negPart Q.c3 * W ^ 3 + negPart Q.c4 * W ^ 4 + negPart Q.c5 * W ^ 5 := by
    unfold poly5LowerBound; dsimp only; ring
  linarith

private lemma poly5_le_upperBound (Q : Poly5) {t W : ℤ} (ht : 0 ≤ t) (htW : t ≤ W) :
    poly5Eval Q t ≤ poly5UpperBound Q W := by
  have h1 := posPart_mul_pow_ge Q.c1 t W 1 ht htW
  have h2 := posPart_mul_pow_ge Q.c2 t W 2 ht htW
  have h3 := posPart_mul_pow_ge Q.c3 t W 3 ht htW
  have h4 := posPart_mul_pow_ge Q.c4 t W 4 ht htW
  have h5 := posPart_mul_pow_ge Q.c5 t W 5 ht htW
  have heval : poly5Eval Q t = Q.c0 + Q.c1 * t ^ 1 + Q.c2 * t ^ 2 + Q.c3 * t ^ 3 +
      Q.c4 * t ^ 4 + Q.c5 * t ^ 5 := by
    unfold poly5Eval; ring
  have hub : poly5UpperBound Q W = Q.c0 + posPart Q.c1 * W ^ 1 + posPart Q.c2 * W ^ 2 +
      posPart Q.c3 * W ^ 3 + posPart Q.c4 * W ^ 4 + posPart Q.c5 * W ^ 5 := by
    unfold poly5UpperBound; dsimp only; ring
  linarith

private def checkSignOn5 (P : Poly5) (lo hi : ℤ) : Bool → Bool
  | true =>
    decide (0 < poly5LowerBound (poly5ShiftLeft P lo) (hi - lo)) ||
      decide (0 < poly5LowerBound (poly5ShiftRight P hi) (hi - lo))
  | false =>
    decide (poly5UpperBound (poly5ShiftLeft P lo) (hi - lo) < 0) ||
      decide (poly5UpperBound (poly5ShiftRight P hi) (hi - lo) < 0)

private lemma checkSignOn5_pos {P : Poly5} {lo hi u : ℤ}
    (hchk : checkSignOn5 P lo hi true = true) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    0 < poly5Eval P u := by
  unfold checkSignOn5 at hchk
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
  rcases hchk with hL | hR
  · have ht0 : 0 ≤ u - lo := by omega
    have htW : u - lo ≤ hi - lo := by omega
    have hle := poly5LowerBound_le (poly5ShiftLeft P lo) ht0 htW
    rw [poly5ShiftLeft_eval] at hle
    have hu : lo + (u - lo) = u := by ring
    rw [hu] at hle
    linarith
  · have ht0 : 0 ≤ hi - u := by omega
    have htW : hi - u ≤ hi - lo := by omega
    have hle := poly5LowerBound_le (poly5ShiftRight P hi) ht0 htW
    rw [poly5ShiftRight_eval] at hle
    have hu : hi - (hi - u) = u := by ring
    rw [hu] at hle
    linarith

private lemma checkSignOn5_neg {P : Poly5} {lo hi u : ℤ}
    (hchk : checkSignOn5 P lo hi false = true) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    poly5Eval P u < 0 := by
  unfold checkSignOn5 at hchk
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
  rcases hchk with hL | hR
  · have ht0 : 0 ≤ u - lo := by omega
    have htW : u - lo ≤ hi - lo := by omega
    have hle := poly5_le_upperBound (poly5ShiftLeft P lo) ht0 htW
    rw [poly5ShiftLeft_eval] at hle
    have hu : lo + (u - lo) = u := by ring
    rw [hu] at hle
    linarith
  · have ht0 : 0 ≤ hi - u := by omega
    have htW : hi - u ≤ hi - lo := by omega
    have hle := poly5_le_upperBound (poly5ShiftRight P hi) ht0 htW
    rw [poly5ShiftRight_eval] at hle
    have hu : hi - (hi - u) = u := by ring
    rw [hu] at hle
    linarith

private lemma checkSignOn5_ne_zero {P : Poly5} {lo hi u : ℤ} {wantPos : Bool}
    (hchk : checkSignOn5 P lo hi wantPos = true) (hlo : lo ≤ u) (hhi : u ≤ hi) :
    poly5Eval P u ≠ 0 := by
  cases wantPos
  · exact ne_of_lt (checkSignOn5_neg hchk hlo hhi)
  · exact ne_of_gt (checkSignOn5_pos hchk hlo hhi)

private def checkCoversSign5 (P : Poly5) (cur hi : ℤ) (wantPos : Bool) : List ℤ → Bool
  | [] => decide (hi < cur)
  | split :: rest =>
    decide (cur ≤ split) && checkSignOn5 P cur split wantPos &&
      checkCoversSign5 P (split + 1) hi wantPos rest

private lemma checkCoversSign5_pos {P : Poly5} {hi : ℤ} :
    ∀ (cur : ℤ) (splits : List ℤ),
      checkCoversSign5 P cur hi true splits = true →
      ∀ u : ℤ, cur ≤ u → u ≤ hi → 0 < poly5Eval P u
  | cur, [], hchk, u, hlo, hhi => by
    unfold checkCoversSign5 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, split :: rest, hchk, u, hlo, hhi => by
    unfold checkCoversSign5 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨_, hsign, hrest⟩
    by_cases hu : u ≤ split
    · exact checkSignOn5_pos hsign hlo hu
    · exact checkCoversSign5_pos (split + 1) rest hrest u (by omega) hhi

private lemma checkCoversSign5_neg {P : Poly5} {hi : ℤ} :
    ∀ (cur : ℤ) (splits : List ℤ),
      checkCoversSign5 P cur hi false splits = true →
      ∀ u : ℤ, cur ≤ u → u ≤ hi → poly5Eval P u < 0
  | cur, [], hchk, u, hlo, hhi => by
    unfold checkCoversSign5 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, split :: rest, hchk, u, hlo, hhi => by
    unfold checkCoversSign5 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨_, hsign, hrest⟩
    by_cases hu : u ≤ split
    · exact checkSignOn5_neg hsign hlo hu
    · exact checkCoversSign5_neg (split + 1) rest hrest u (by omega) hhi

private def checkCoversNonzero5 (P : Poly5) (cur hi : ℤ) : List (ℤ × Bool) → Bool
  | [] => decide (hi < cur)
  | (split, wantPos) :: rest =>
    decide (cur ≤ split) && checkSignOn5 P cur split wantPos &&
      checkCoversNonzero5 P (split + 1) hi rest

private lemma checkCoversNonzero5_sound {P : Poly5} {hi : ℤ} :
    ∀ (cur : ℤ) (certs : List (ℤ × Bool)),
      checkCoversNonzero5 P cur hi certs = true →
      ∀ u : ℤ, cur ≤ u → u ≤ hi → poly5Eval P u ≠ 0
  | cur, [], hchk, u, hlo, hhi => by
    unfold checkCoversNonzero5 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, (split, wantPos) :: rest, hchk, u, hlo, hhi => by
    unfold checkCoversNonzero5 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨_, hsign, hrest⟩
    by_cases hu : u ≤ split
    · exact checkSignOn5_ne_zero hsign hlo hu
    · exact checkCoversNonzero5_sound (split + 1) rest hrest u (by omega) hhi

private def checkAllR5 (a b p q : ℕ) (lo hi : ℤ) : ℤ → List (List (ℤ × Bool)) → Bool
  | _, [] => true
  | rCur, certs :: rest =>
    checkCoversNonzero5 (polyF5_coeffs a b p q rCur) lo hi certs &&
      checkAllR5 a b p q lo hi (rCur + 1) rest

private lemma checkAllR5_sound {a b p q : ℕ} {lo hi : ℤ} :
    ∀ (rCur : ℤ) (rCerts : List (List (ℤ × Bool))),
      checkAllR5 a b p q lo hi rCur rCerts = true →
      ∀ r u : ℤ, rCur ≤ r → r < rCur + (rCerts.length : ℤ) →
        lo ≤ u → u ≤ hi → polyF5 a b p q r u ≠ 0
  | rCur, [], _, r, _, hlo, hhi, _, _ => by
    simp only [List.length_nil, Nat.cast_zero, add_zero] at hhi
    omega
  | rCur, certs :: rest, hchk, r, u, hrlo, hrhi, hulo, huhi => by
    unfold checkAllR5 at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    by_cases hr : r = rCur
    · subst hr
      rw [← polyF5_coeffs_eval]
      exact checkCoversNonzero5_sound lo certs hhead u hulo huhi
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hrhi
      exact checkAllR5_sound (rCur + 1) rest htail r u (by omega) (by omega) hulo huhi

private def checkBlock5 (a b : ℕ) (blk : RatioBlock) : Bool :=
  decide (0 < blk.q) &&
  decide (2 * (blk.q : ℤ) ≤ (blk.p : ℤ) * blk.lo + (blk.rMin + (blk.rCerts.length : ℤ))) &&
  checkCoversSign5 (polyF5_coeffs a b blk.p blk.q (blk.rMin - 1)) blk.lo blk.hi false blk.loSplits &&
  checkCoversSign5 (polyF5_coeffs a b blk.p blk.q (blk.rMin + (blk.rCerts.length : ℤ))) blk.lo blk.hi true blk.hiSplits &&
  checkAllR5 a b blk.p blk.q blk.lo blk.hi blk.rMin blk.rCerts

private lemma checkBlock5_sound {a b : ℕ} {blk : RatioBlock}
    (hchk : checkBlock5 a b blk = true) {v u : ℤ}
    (hv : 3 ≤ v) (hulo : blk.lo ≤ u) (huhi : u ≤ blk.hi)
    (heq : (b : ℤ) * polyP5 v = (a : ℤ) * polyP5 u) : False := by
  unfold checkBlock5 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
  rcases hchk with ⟨hq_pos, h2q, hlo_cov, hhi_cov, hall⟩
  set r : ℤ := (blk.q : ℤ) * v - (blk.p : ℤ) * u
  have hF0 : polyF5 a b blk.p blk.q r u = 0 := polyF5_eq_zero_of_polyP5_eq heq
  have hr_ge : blk.rMin ≤ r := by
    by_contra hlt
    have hr_le : r ≤ blk.rMin - 1 := by omega
    have hz1 : 2 * (blk.q : ℤ) ≤ (blk.p : ℤ) * u + r := by
      have hsub : (blk.p : ℤ) * u + r = (blk.q : ℤ) * v := by ring
      rw [hsub]
      have hqZ : (1 : ℤ) ≤ (blk.q : ℤ) := by omega
      nlinarith
    have hmono := polyF5_mono_r (a := a) (b := b) hz1 hr_le
    have hneg : poly5Eval (polyF5_coeffs a b blk.p blk.q (blk.rMin - 1)) u < 0 :=
      checkCoversSign5_neg blk.lo blk.loSplits hlo_cov u hulo huhi
    rw [polyF5_coeffs_eval] at hneg
    linarith
  have hr_lt : r < blk.rMin + (blk.rCerts.length : ℤ) := by
    by_contra hge
    have hr_ge2 : blk.rMin + (blk.rCerts.length : ℤ) ≤ r := by omega
    have hz1 : 2 * (blk.q : ℤ) ≤ (blk.p : ℤ) * u + (blk.rMin + (blk.rCerts.length : ℤ)) := by
      have hp0 : (0 : ℤ) ≤ (blk.p : ℤ) := by omega
      nlinarith
    have hmono := polyF5_mono_r (a := a) (b := b) hz1 hr_ge2
    have hpos : 0 < poly5Eval (polyF5_coeffs a b blk.p blk.q (blk.rMin + (blk.rCerts.length : ℤ))) u :=
      checkCoversSign5_pos blk.lo blk.hiSplits hhi_cov u hulo huhi
    rw [polyF5_coeffs_eval] at hpos
    linarith
  exact checkAllR5_sound blk.rMin blk.rCerts hall r u hr_ge hr_lt hulo huhi hF0

private def checkRatioBlocks5 (a b : ℕ) (cur hi : ℤ) : List RatioBlock → Bool
  | [] => decide (hi < cur)
  | blk :: rest =>
    decide (blk.lo ≤ cur) && checkBlock5 a b blk && checkRatioBlocks5 a b (blk.hi + 1) hi rest

private lemma checkRatioBlocks5_sound {a b : ℕ} {hi : ℤ} :
    ∀ (cur : ℤ) (blocks : List RatioBlock),
      checkRatioBlocks5 a b cur hi blocks = true →
      ∀ v u : ℤ, 3 ≤ v → cur ≤ u → u ≤ hi →
        (b : ℤ) * polyP5 v = (a : ℤ) * polyP5 u → False
  | cur, [], hchk, _, _, _, hlo, hhi, _ => by
    unfold checkRatioBlocks5 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, blk :: rest, hchk, v, u, hv, hlo, hhi, heq => by
    unfold checkRatioBlocks5 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨hblo, hblk, hrest⟩
    by_cases hu : u ≤ blk.hi
    · exact checkBlock5_sound hblk hv (by omega) hu heq
    · exact checkRatioBlocks5_sound (blk.hi + 1) rest hrest v u hv (by omega) hhi heq

private lemma no_prod5_eq_on_range {a b nLo nHi : ℕ} {uLo uHi : ℤ} {blocks : List RatioBlock}
    (huLo : uLo = (nLo : ℤ) + 3) (huHi : uHi = (nHi : ℤ) + 3)
    (hchk : checkRatioBlocks5 a b uLo uHi blocks = true)
    {m n : ℕ} (hn_lo : nLo ≤ n) (hn_hi : n ≤ nHi) :
    b * prod5 m ≠ a * prod5 n := by
  intro heq
  have hP := polyP5_ratio_of_prod5_eq heq
  exact checkRatioBlocks5_sound uLo blocks hchk
    ((m : ℤ) + 3) ((n : ℤ) + 3) (by omega) (by omega) (by omega) hP

-- =============================================================================
-- SECTION 4: k = 5 CERTIFIED CONVERGENT TABLES (162 <= n <= 10^12)
-- =============================================================================

private def k5_blocks_4_3_le_1e9 : List RatioBlock := [
  ⟨161, 152, 165, 1063, 1, [1063], [416, 840, 1063], [[(320, true), (466, true), (511, true), (1063, false)], [(395, true), (723, true), (958, true), (996, true), (1063, false)]]⟩,
  ⟨5759, 5437, 1064, 75686, 0, [75686], [3743, 10773, 26688, 51804, 75686], [[(2518, true), (4247, true), (5130, true), (75686, false)], [(3491, true), (9342, true), (20736, true), (34020, true), (42623, true), (42664, true), (75686, false)]]⟩,
  ⟨1247199, 1177465, 75687, 3335063, (-1), [3335063], [262581, 724000, 1706297, 2898241, 3335063], [[(115292, true), (126880, true), (3335063, false)], [(196517, true), (366155, true), (489343, true), (501182, true), (3335063, false)], [(251341, true), (652425, true), (1266269, true), (1819198, true), (1979693, true), (3335063, false)]]⟩,
  ⟨17681649, 16693024, 3335064, 221791178, 0, [221791178], [11612567, 33156453, 81585391, 156467681, 221791178], [[(7796262, true), (12977329, true), (15388970, true), (221791178, false)], [(10827804, true), (28743032, true), (62464132, true), (101254886, true), (125110215, true), (221791178, false)]]⟩,
  ⟨394474428, 372418381, 221791179, 1000000003, 1, [1000000003], [542814362, 1000000003], [[(450005082, true), (690448548, true), (784169749, true), (1000000003, false)]]⟩
]

private def k5_blocks_3_2_le_1e9 : List RatioBlock := [
  ⟨77, 71, 165, 1063, (-2), [401, 765, 1063], [1063], [[(373, false), (621, false), (786, false), (792, false), (1063, true)], [(288, false), (376, false), (387, false), (1063, true)]]⟩,
  ⟨4763, 4392, 1064, 94239, 0, [94239], [3882, 11468, 29028, 58739, 90738, 94239], [[(2649, true), (4710, true), (6098, true), (6110, true), (94239, false)], [(3627, true), (9965, true), (23506, true), (40345, true), (51978, true), (53058, true), (94239, false)]]⟩,
  ⟨1078736, 994711, 94240, 10842444, (-1), [260896, 778998, 2077365, 4892951, 8778700, 10842444], [10842444], [[(148207, true), (166084, true), (192966, false), (448717, false), (1121770, false), (2570819, false), (4421452, false), (5714256, false), (5857495, false), (10842444, true)]]⟩,
  ⟨84939525, 78323408, 10842445, 639529718, (-1), [31661825, 87418642, 214676379, 419947349, 631927047, 639529718], [639529718], [[(13207789, true), (13207887, true), (14051032, false), (29082092, false), (70522485, false), (159120509, false), (265378850, false), (337415734, false), (342086400, false), (639529718, true)]]⟩,
  ⟨378877978, 349366381, 639529719, 1000000003, 1, [1000000003], [1000000003], []⟩
]

private def k5_blocks_2_le_1e9 : List RatioBlock := [
  ⟨85, 74, 165, 1063, 1, [1063], [399, 745, 1025, 1063], [[(254, true), (291, true), (1063, false)], [(327, true), (495, true), (553, true), (1063, false)], [(382, true), (640, true), (813, true), (822, true), (1063, false)]]⟩,
  ⟨8119, 7068, 1064, 66961, (-1), [2490, 6885, 17390, 37066, 59649, 66961], [66961], [[(1794, true), (2082, true), (2758, false), (6167, false), (13906, false), (25066, false), (33463, false), (35118, false), (66961, true)]]⟩,
  ⟨427217, 371914, 66962, 4900926, (-1), [4900926], [247670, 721312, 1788552, 3447297, 4900926], [[(95099, true), (99789, true), (4900926, false)], [(183491, true), (365310, true), (505873, true), (530715, true), (4900926, false)], [(235987, true), (644766, true), (1410150, true), (2288668, true), (2822526, true), (4900926, false)]]⟩,
  ⟨3119496, 2715679, 4900927, 258258085, (-1), [15745111, 43423723, 104602006, 194909358, 258258085], [258258085], [[(14136410, false), (35878975, false), (74878008, false), (118622585, false), (142717334, false), (258258085, true)]]⟩,
  ⟨494162019, 430193024, 258258086, 1000000003, 0, [1000000003], [652698450, 1000000003], [[(398404151, true), (443421876, true), (1000000003, false)]]⟩
]

private def k5_blocks_4_le_1e9 : List RatioBlock := [
  ⟨223, 169, 165, 1063, (-3), [397, 765, 1063], [1063], [[(378, false), (673, false), (883, false), (915, false), (1063, true)], [(321, false), (494, false), (580, false), (1063, true)]]⟩,
  ⟨3754, 2845, 1064, 292736, (-1), [292736], [4800, 16276, 45899, 112034, 212358, 292736], [[(1510, true), (1582, true), (292736, false)], [(3575, true), (8304, true), (13730, true), (16120, true), (292736, false)], [(4557, true), (14410, true), (37913, true), (82126, true), (132971, true), (164213, true), (292736, false)]]⟩,
  ⟨214837, 162816, 292737, 4505048, 0, [4505048], [818961, 1968694, 3612831, 4505048], [[(436613, true), (478403, true), (4505048, false)], [(758721, true), (1517122, true), (2306613, true), (2591133, true), (4505048, false)]]⟩,
  ⟨16523679, 12522607, 4505049, 85459142, (-1), [85459142], [13756940, 34431862, 65342314, 85459142], [[(6111905, true), (6218760, true), (85459142, false)], [(10153349, true), (16205809, true), (18273558, true), (85459142, false)], [(13148092, true), (28345540, true), (45174384, true), (53696061, true), (85459142, false)]]⟩,
  ⟨313735064, 237766717, 85459143, 1000000003, (-1), [1000000003], [269156672, 673932560, 1000000003], [[(119284582, true), (123748446, true), (1000000003, false)], [(208417045, true), (362437983, true), (456969275, true), (1000000003, false)]]⟩
]

private def k5_blocks_3_le_1e9 : List RatioBlock := [
  ⟨218, 175, 165, 1063, 1, [1063], [416, 824, 1063], [[(299, true), (395, true), (408, true), (1063, false)], [(362, true), (588, true), (723, true), (1063, false)], [(402, true), (745, true), (1003, true), (1054, true), (1063, false)]]⟩,
  ⟨2991, 2401, 1064, 128726, (-1), [3525, 10640, 28064, 65096, 109851, 128726], [128726], [[(1079, true), (1444, false), (3822, false), (10158, false), (24341, false), (45889, false), (65002, false), (70434, false), (128726, true)]]⟩,
  ⟨267147, 214450, 128727, 3286527, 0, [3286527], [394952, 1012657, 2059731, 3189039, 3286527], [[(272316, true), (389182, true), (416477, true), (3286527, false)], [(371075, true), (880922, true), (1487278, true), (1894831, true), (1916360, true), (3286527, false)]]⟩,
  ⟨13630479, 10941752, 3286528, 52836173, (-1), [7553839, 17656192, 33919040, 50652354, 52836173], [52836173], [[(5338636, true), (6125174, true), (6125250, true), (6295175, false), (9674826, false), (16106948, false), (21704135, false), (23228178, false), (52836173, true)]]⟩,
  ⟨72784937, 58427494, 52836174, 1000000003, 0, [1000000003], [158121498, 394468357, 755507022, 1000000003], [[(112055507, true), (160802365, true), (172501161, true), (1000000003, false)]]⟩
]

private def k5_blocks_6_le_1e9 : List RatioBlock := [
  ⟨83, 58, 165, 1063, (-4), [405, 790, 1063], [1063], [[(392, false), (725, false), (986, false), (1043, false), (1063, true)], [(369, false), (610, false), (770, false), (776, false), (1063, true)], [(313, false), (459, false), (505, false), (1063, true)], [(206, false), (210, false), (1063, true)]]⟩,
  ⟨2643, 1847, 1064, 16791, (-1), [2554, 5986, 11332, 16396, 16791], [16791], [[(1548, true), (1640, true), (1942, false), (3535, false), (5804, false), (7450, false), (7687, false), (16791, true)]]⟩,
  ⟨39987, 27944, 16792, 748359, (-1), [748359], [56996, 156489, 369391, 637086, 748359], [[(19540, true), (748359, false)], [(41271, true), (72364, true), (92227, true), (748359, false)], [(54070, true), (139068, true), (271413, true), (396743, true), (435296, true), (748359, false)]]⟩,
  ⟨2976772, 2080249, 748360, 14212307, (-1), [14212307], [2325515, 5851585, 11088135, 14212307], [[(1169716, true), (1306764, true), (14212307, false)], [(1751525, true), (2919091, true), (3467778, true), (14212307, false)], [(2235828, true), (4850882, true), (7747465, true), (9202490, true), (14212307, false)]]⟩,
  ⟨56518681, 39496787, 14212308, 1000000003, (-2), [1000000003], [57290097, 176220110, 456122332, 956764644, 1000000003], [[(14344899, true), (1000000003, false)], [(24171011, true), (28047696, true), (1000000003, false)], [(43563320, true), (95770127, true), (146053810, true), (161743324, true), (1000000003, false)], [(54894289, true), (158683868, true), (383753285, true), (687141055, true), (902368619, true), (932729101, true), (1000000003, false)]]⟩
]

private def k5_blocks_12_le_1e9 : List RatioBlock := [
  ⟨263, 160, 165, 1063, 0, [1063], [510, 1063], [[(384, true), (638, true), (752, true), (1063, false)]]⟩,
  ⟨263, 160, 1064, 6149, 1, [6149], [2582, 4795, 6149], [[(2121, true), (3211, true), (3574, true), (6149, false)]]⟩,
  ⟨5643, 3433, 6150, 58569, 0, [58569], [16364, 34736, 55376, 58569], [[(9611, true), (10754, true), (58569, false)], [(15314, true), (26885, true), (34942, true), (35771, true), (58569, false)]]⟩,
  ⟨106691, 64907, 58570, 1179997, (-1), [148518, 359831, 717821, 1103598, 1179997], [1179997], [[(76011, true), (76019, true), (87166, false), (168845, false), (321156, false), (491529, false), (579534, false), (1179997, true)]]⟩,
  ⟨2139463, 1301573, 1179998, 8032589, 0, [8032589], [3082078, 6021240, 8032589], [[(2006137, true), (2452320, true), (8032589, false)], [(2709664, true), (4484320, true), (5546763, true), (8032589, false)]]⟩,
  ⟨7541466, 4587959, 8032590, 83367239, 0, [83367239], [21638212, 47273726, 76779169, 83367239], [[(13018177, true), (14832784, true), (83367239, false)], [(20260748, true), (36981766, true), (48896083, true), (50658191, true), (83367239, false)]]⟩,
  ⟨227367057, 138322010, 83367240, 613558345, (-2), [194671664, 436607856, 613558345], [613558345], [[(140669125, false), (286595039, false), (467290073, false), (591178662, false), (600426394, false), (613558345, true)]]⟩,
  ⟨608825974, 370388013, 613558346, 1000000003, (-1), [1000000003], [1000000003], [[(639712761, true), (639819631, true), (640266282, false), (678143120, false), (820561503, false), (944902223, false), (957254129, false), (1000000003, true)]]⟩
]

private def k5_blocks_4_3_1e9_1e10 : List RatioBlock := [
  ⟨2349164919, 2217817262, 1000000003, 10000000003, 0, [2723426695, 6651392681, 10000000003], [10000000003], []⟩
]

private def k5_blocks_3_2_1e9_1e10 : List RatioBlock := [
  ⟨5010353239, 4620086361, 1000000003, 10000000003, 0, [2351902888, 5646288322, 10000000003], [10000000003], []⟩
]

private def k5_blocks_2_1e9_1e10 : List RatioBlock := [
  ⟨3790655143, 3299956970, 1000000003, 10000000003, 0, [10000000003], [3508227795, 9748211913, 10000000003], [[(2631540476, true), (4981104336, true), (6720038691, true), (6927484501, true), (10000000003, false)]]⟩
]

private def k5_blocks_4_1e9_1e10 : List RatioBlock := [
  ⟨6139293047, 4652714089, 1000000003, 10000000003, (-2), [2223551942, 5499337493, 10000000003], [2220934911, 4038448505, 10000000003], [[(1378962323, true), (1409231276, true), (1409231277, true), (1439613449, false), (2523472130, false), (5600950079, false), (10000000003, false)]]⟩
]

private def k5_blocks_3_1e9_1e10 : List RatioBlock := [
  ⟨1426121511, 1144807009, 1000000003, 10000000003, 0, [2421636034, 5534356027, 9798318057, 10000000003], [10000000003], []⟩
]

private def k5_blocks_6_1e9_1e10 : List RatioBlock := [
  ⟨2587364881, 1808120745, 1000000003, 10000000003, (-1), [2791486948, 7571638718, 10000000003], [10000000003], [[(1367878604, true), (1391064883, true), (1426452949, false), (2643075125, false), (6203046479, false), (10000000003, false)]]⟩
]

private def k5_blocks_12_1e9_1e10 : List RatioBlock := [
  ⟨2816762813, 1713618055, 1000000003, 10000000003, (-2), [2391738918, 5514162501, 10000000003], [2517114866, 10000000003], [[(1680362985, false), (3581095105, false), (6399359326, false), (8647749996, false), (9169127136, false), (10000000003, true)]]⟩
]

private def k5_blocks_4_3_1e10_1e11 : List RatioBlock := [
  ⟨46463226359, 43865351740, 10000000003, 100000000003, 0, [24286999385, 55632507734, 99265598587, 100000000003], [100000000003], []⟩
]

private def k5_blocks_3_2_1e10_1e11 : List RatioBlock := [
  ⟨25430644173, 23449798186, 10000000003, 100000000003, (-1), [26157093610, 61106870812, 100000000003], [100000000003], [[(22915136015, false), (43406268246, false), (63674002245, false), (70148291951, false), (100000000003, true)]]⟩
]

private def k5_blocks_2_1e10_1e11 : List RatioBlock := [
  ⟨3790655143, 3299956970, 10000000003, 100000000003, 1, [100000000003], [25828804247, 54480396287, 86790322817, 100000000003], [[(23632405122, true), (40508541803, true), (52142667906, true), (53186114523, true), (100000000003, false)]]⟩
]

private def k5_blocks_4_1e10_1e11 : List RatioBlock := [
  ⟨37149493346, 28154051251, 10000000003, 100000000003, (-1), [100000000003], [27729658733, 58845013488, 93249960743, 100000000003], [[(12695692839, true), (100000000003, false)], [(19780745129, true), (27310125759, true), (28594982091, true), (100000000003, false)], [(26531692565, true), (47755602167, true), (62704054596, true), (64405543764, true), (100000000003, false)]]⟩
]

private def k5_blocks_3_1e10_1e11 : List RatioBlock := [
  ⟨17186243069, 13796111602, 10000000003, 100000000003, 0, [100000000003], [37977582539, 100000000003], [[(27570547897, true), (55335452580, true), (76904365950, true), (80871439023, true), (100000000003, false)]]⟩
]

private def k5_blocks_6_1e10_1e11 : List RatioBlock := [
  ⟨40132414996, 28045619941, 10000000003, 100000000003, (-1), [100000000003], [29497527513, 70417151598, 100000000003], [[(15167331852, true), (16671983735, true), (100000000003, false)], [(22200250036, true), (34455470231, true), (38445501680, true), (100000000003, false)], [(28380463355, true), (56582904029, true), (81576545063, true), (88655112848, true), (100000000003, false)]]⟩
]

private def k5_blocks_12_1e10_1e11 : List RatioBlock := [
  ⟨42024075138, 25565948815, 10000000003, 100000000003, (-2), [19131903321, 42827024717, 80495606746, 100000000003], [100000000003], [[(14851245957, true), (15997362691, true), (15997370654, true), (16155580957, false), (24496119171, false), (43599346271, false), (65412218418, false), (76657322950, false), (100000000003, true)]]⟩
]

private def k5_blocks_4_3_1e11_1e12 : List RatioBlock := [
  ⟨599323612829, 565813938096, 100000000003, 1000000000003, 0, [234857068017, 541915880091, 1000000000003], [1000000000003], []⟩
]

private def k5_blocks_3_2_1e11_1e12 : List RatioBlock := [
  ⟨885819948772, 816821582911, 100000000003, 1000000000003, (-1), [264223756280, 682088549624, 1000000000003], [1000000000003], [[(139220276238, true), (143312568401, true), (143312568639, true), (144474360126, false), (233912156469, false), (516131560436, false), (1000000000003, false)]]⟩
]

private def k5_blocks_2_1e11_1e12 : List RatioBlock := [
  ⟨300121678821, 261271096555, 100000000003, 1000000000003, 0, [216939300810, 479048276395, 819676212750, 1000000000003], [1000000000003], []⟩
]

private def k5_blocks_4_1e11_1e12 : List RatioBlock := [
  ⟨63962253259, 48474323448, 100000000003, 1000000000003, (-2), [262335195779, 607925411373, 1000000000003], [1000000000003], [[(246612146707, false), (495481551534, false), (764172428315, false), (886084829737, false), (1000000000003, true)], [(209303809455, false), (337366476399, false), (420401821150, false), (420846309213, false), (1000000000003, true)]]⟩
]

private def k5_blocks_3_1e11_1e12 : List RatioBlock := [
  ⟨17186243069, 13796111602, 100000000003, 1000000000003, 1, [1000000000003], [259600217811, 551875697957, 883594129972, 1000000000003], []⟩
]

private def k5_blocks_6_1e11_1e12 : List RatioBlock := [
  ⟨205836804742, 143844341195, 100000000003, 1000000000003, (-1), [374477805291, 1000000000003], [1000000000003], [[(105992935026, true), (105992935423, true), (107417684899, false), (231033131067, false), (709260770290, false), (1000000000003, false)]]⟩
]

private def k5_blocks_12_1e11_1e12 : List RatioBlock := [
  ⟨233644763085, 142141142531, 100000000003, 1000000000003, (-2), [236448550417, 515683171434, 846133226014, 1000000000003], [1000000000003], [[(199609877726, false), (378246896011, false), (574254308455, false), (667126420333, false), (1000000000003, true)]]⟩
]

private lemma check_k5_4_3_le_1e9 :
    checkRatioBlocks5 4 3 165 1000000003 k5_blocks_4_3_le_1e9 = true := by decide

private lemma check_k5_3_2_le_1e9 :
    checkRatioBlocks5 3 2 165 1000000003 k5_blocks_3_2_le_1e9 = true := by decide

private lemma check_k5_2_le_1e9 :
    checkRatioBlocks5 2 1 165 1000000003 k5_blocks_2_le_1e9 = true := by decide

private lemma check_k5_4_le_1e9 :
    checkRatioBlocks5 4 1 165 1000000003 k5_blocks_4_le_1e9 = true := by decide

private lemma check_k5_3_le_1e9 :
    checkRatioBlocks5 3 1 165 1000000003 k5_blocks_3_le_1e9 = true := by decide

private lemma check_k5_6_le_1e9 :
    checkRatioBlocks5 6 1 165 1000000003 k5_blocks_6_le_1e9 = true := by decide

private lemma check_k5_12_le_1e9 :
    checkRatioBlocks5 12 1 165 1000000003 k5_blocks_12_le_1e9 = true := by decide

private lemma check_k5_4_3_1e9_1e10 :
    checkRatioBlocks5 4 3 1000000003 10000000003 k5_blocks_4_3_1e9_1e10 = true := by decide

private lemma check_k5_3_2_1e9_1e10 :
    checkRatioBlocks5 3 2 1000000003 10000000003 k5_blocks_3_2_1e9_1e10 = true := by decide

private lemma check_k5_2_1e9_1e10 :
    checkRatioBlocks5 2 1 1000000003 10000000003 k5_blocks_2_1e9_1e10 = true := by decide

private lemma check_k5_4_1e9_1e10 :
    checkRatioBlocks5 4 1 1000000003 10000000003 k5_blocks_4_1e9_1e10 = true := by decide

private lemma check_k5_3_1e9_1e10 :
    checkRatioBlocks5 3 1 1000000003 10000000003 k5_blocks_3_1e9_1e10 = true := by decide

private lemma check_k5_6_1e9_1e10 :
    checkRatioBlocks5 6 1 1000000003 10000000003 k5_blocks_6_1e9_1e10 = true := by decide

private lemma check_k5_12_1e9_1e10 :
    checkRatioBlocks5 12 1 1000000003 10000000003 k5_blocks_12_1e9_1e10 = true := by decide

private lemma check_k5_4_3_1e10_1e11 :
    checkRatioBlocks5 4 3 10000000003 100000000003 k5_blocks_4_3_1e10_1e11 = true := by decide

private lemma check_k5_3_2_1e10_1e11 :
    checkRatioBlocks5 3 2 10000000003 100000000003 k5_blocks_3_2_1e10_1e11 = true := by decide

private lemma check_k5_2_1e10_1e11 :
    checkRatioBlocks5 2 1 10000000003 100000000003 k5_blocks_2_1e10_1e11 = true := by decide

private lemma check_k5_4_1e10_1e11 :
    checkRatioBlocks5 4 1 10000000003 100000000003 k5_blocks_4_1e10_1e11 = true := by decide

private lemma check_k5_3_1e10_1e11 :
    checkRatioBlocks5 3 1 10000000003 100000000003 k5_blocks_3_1e10_1e11 = true := by decide

private lemma check_k5_6_1e10_1e11 :
    checkRatioBlocks5 6 1 10000000003 100000000003 k5_blocks_6_1e10_1e11 = true := by decide

private lemma check_k5_12_1e10_1e11 :
    checkRatioBlocks5 12 1 10000000003 100000000003 k5_blocks_12_1e10_1e11 = true := by decide

private lemma check_k5_4_3_1e11_1e12 :
    checkRatioBlocks5 4 3 100000000003 1000000000003 k5_blocks_4_3_1e11_1e12 = true := by decide

private lemma check_k5_3_2_1e11_1e12 :
    checkRatioBlocks5 3 2 100000000003 1000000000003 k5_blocks_3_2_1e11_1e12 = true := by decide

private lemma check_k5_2_1e11_1e12 :
    checkRatioBlocks5 2 1 100000000003 1000000000003 k5_blocks_2_1e11_1e12 = true := by decide

private lemma check_k5_4_1e11_1e12 :
    checkRatioBlocks5 4 1 100000000003 1000000000003 k5_blocks_4_1e11_1e12 = true := by decide

private lemma check_k5_3_1e11_1e12 :
    checkRatioBlocks5 3 1 100000000003 1000000000003 k5_blocks_3_1e11_1e12 = true := by decide

private lemma check_k5_6_1e11_1e12 :
    checkRatioBlocks5 6 1 100000000003 1000000000003 k5_blocks_6_1e11_1e12 = true := by decide

private lemma check_k5_12_1e11_1e12 :
    checkRatioBlocks5 12 1 100000000003 1000000000003 k5_blocks_12_1e11_1e12 = true := by decide

private lemma no_prod5_eq_162_to_1e12 {a b : ℕ} {b1 b2 b3 b4 : List RatioBlock}
    (h1 : checkRatioBlocks5 a b 165 1000000003 b1 = true)
    (h2 : checkRatioBlocks5 a b 1000000003 10000000003 b2 = true)
    (h3 : checkRatioBlocks5 a b 10000000003 100000000003 b3 = true)
    (h4 : checkRatioBlocks5 a b 100000000003 1000000000003 b4 = true)
    {m n : ℕ} (hn_lo : 162 ≤ n) (hn_hi : n ≤ 1000000000000) :
    b * prod5 m ≠ a * prod5 n := by
  by_cases hmid : n ≤ 10000000000
  · by_cases hle1 : n ≤ 1000000000
    · exact no_prod5_eq_on_range (nLo := 162) (nHi := 1000000000) (by norm_num) (by norm_num) h1 hn_lo hle1
    · exact no_prod5_eq_on_range (nLo := 1000000000) (nHi := 10000000000) (by norm_num) (by norm_num) h2 (by omega) hmid
  · by_cases hle3 : n ≤ 100000000000
    · exact no_prod5_eq_on_range (nLo := 10000000000) (nHi := 100000000000) (by norm_num) (by norm_num) h3 (by omega) hle3
    · exact no_prod5_eq_on_range (nLo := 100000000000) (nHi := 1000000000000) (by norm_num) (by norm_num) h4 (by omega) hn_hi

private lemma no_k5_all_seven_ratios_162_to_1e12 (m n : ℕ)
    (hn_lo : 162 ≤ n) (hn_hi : n ≤ 1000000000000) :
    3 * prod5 m ≠ 4 * prod5 n ∧
    2 * prod5 m ≠ 3 * prod5 n ∧
    prod5 m ≠ 2 * prod5 n ∧
    prod5 m ≠ 4 * prod5 n ∧
    prod5 m ≠ 3 * prod5 n ∧
    prod5 m ≠ 6 * prod5 n ∧
    prod5 m ≠ 12 * prod5 n := by
  refine ⟨no_prod5_eq_162_to_1e12 check_k5_4_3_le_1e9 check_k5_4_3_1e9_1e10 check_k5_4_3_1e10_1e11 check_k5_4_3_1e11_1e12 hn_lo hn_hi,
          no_prod5_eq_162_to_1e12 check_k5_3_2_le_1e9 check_k5_3_2_1e9_1e10 check_k5_3_2_1e10_1e11 check_k5_3_2_1e11_1e12 hn_lo hn_hi,
          ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact no_prod5_eq_162_to_1e12 check_k5_2_le_1e9 check_k5_2_1e9_1e10 check_k5_2_1e10_1e11 check_k5_2_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)
  · intro h
    exact no_prod5_eq_162_to_1e12 check_k5_4_le_1e9 check_k5_4_1e9_1e10 check_k5_4_1e10_1e11 check_k5_4_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)
  · intro h
    exact no_prod5_eq_162_to_1e12 check_k5_3_le_1e9 check_k5_3_1e9_1e10 check_k5_3_1e10_1e11 check_k5_3_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)
  · intro h
    exact no_prod5_eq_162_to_1e12 check_k5_6_le_1e9 check_k5_6_1e9_1e10 check_k5_6_1e10_1e11 check_k5_6_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)
  · intro h
    exact no_prod5_eq_162_to_1e12 check_k5_12_le_1e9 check_k5_12_1e9_1e10 check_k5_12_1e10_1e11 check_k5_12_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)

-- =============================================================================
-- SECTION 5: k = 6 CENTERED SEXTIC SHIFTED-TAYLOR ENGINE
-- =============================================================================

private def polyP6 (Z : ℤ) : ℤ :=
  (Z ^ 2 - 1) * (Z ^ 2 - 9) * (Z ^ 2 - 25)

private lemma sixtyfour_mul_prod6 (n : ℕ) :
    (64 : ℤ) * (prod6 n : ℤ) = polyP6 (2 * (n : ℤ) + 7) := by
  unfold prod6 polyP6
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma polyP6_ratio_of_prod6_eq {a b m n : ℕ}
    (heq : b * prod6 m = a * prod6 n) :
    (b : ℤ) * polyP6 (2 * (m : ℤ) + 7) = (a : ℤ) * polyP6 (2 * (n : ℤ) + 7) := by
  have hm := sixtyfour_mul_prod6 m
  have hn := sixtyfour_mul_prod6 n
  have heqZ : (b : ℤ) * (prod6 m : ℤ) = (a : ℤ) * (prod6 n : ℤ) := by
    exact_mod_cast heq
  rw [← hm, ← hn]
  linear_combination (64 : ℤ) * heqZ

private def polyF6 (a b p q : ℕ) (r Y : ℤ) : ℤ :=
  (b : ℤ) * ((((p : ℤ) * Y + r) ^ 2 - (q : ℤ) ^ 2) *
             (((p : ℤ) * Y + r) ^ 2 - 9 * (q : ℤ) ^ 2) *
             (((p : ℤ) * Y + r) ^ 2 - 25 * (q : ℤ) ^ 2)) -
  (a : ℤ) * (q : ℤ) ^ 6 * polyP6 Y

private lemma polyF6_eq_zero_of_polyP6_eq {a b p q : ℕ} {X Y : ℤ}
    (heq : (b : ℤ) * polyP6 X = (a : ℤ) * polyP6 Y) :
    polyF6 a b p q ((q : ℤ) * X - (p : ℤ) * Y) Y = 0 := by
  unfold polyF6 polyP6 at *
  have hsub : (p : ℤ) * Y + ((q : ℤ) * X - (p : ℤ) * Y) = (q : ℤ) * X := by ring
  rw [hsub]
  have hfac :
      (b : ℤ) * ((((q : ℤ) * X) ^ 2 - (q : ℤ) ^ 2) *
          (((q : ℤ) * X) ^ 2 - 9 * (q : ℤ) ^ 2) *
          (((q : ℤ) * X) ^ 2 - 25 * (q : ℤ) ^ 2)) -
        (a : ℤ) * (q : ℤ) ^ 6 * ((Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25)) =
      (q : ℤ) ^ 6 *
        ((b : ℤ) * ((X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25)) -
          (a : ℤ) * ((Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25))) := by
    ring
  rw [hfac]
  linear_combination (q : ℤ) ^ 6 * heq

private lemma prod3_mono6 {q z1 z2 : ℤ} (hq : 0 ≤ q) (hz1 : 5 * q ≤ z1) (h12 : z1 ≤ z2) :
    (z1 ^ 2 - q ^ 2) * (z1 ^ 2 - 9 * q ^ 2) * (z1 ^ 2 - 25 * q ^ 2) ≤
      (z2 ^ 2 - q ^ 2) * (z2 ^ 2 - 9 * q ^ 2) * (z2 ^ 2 - 25 * q ^ 2) := by
  have hsq : z1 ^ 2 ≤ z2 ^ 2 := by nlinarith
  have h1 : 0 ≤ z1 ^ 2 - q ^ 2 := by nlinarith
  have h9 : 0 ≤ z1 ^ 2 - 9 * q ^ 2 := by nlinarith
  have h25 : 0 ≤ z1 ^ 2 - 25 * q ^ 2 := by nlinarith
  have h1_le : z1 ^ 2 - q ^ 2 ≤ z2 ^ 2 - q ^ 2 := by linarith
  have h9_le : z1 ^ 2 - 9 * q ^ 2 ≤ z2 ^ 2 - 9 * q ^ 2 := by linarith
  have h25_le : z1 ^ 2 - 25 * q ^ 2 ≤ z2 ^ 2 - 25 * q ^ 2 := by linarith
  have h12_le :
      (z1 ^ 2 - q ^ 2) * (z1 ^ 2 - 9 * q ^ 2) ≤
        (z2 ^ 2 - q ^ 2) * (z2 ^ 2 - 9 * q ^ 2) :=
    mul_le_mul h1_le h9_le h9 (by linarith)
  exact mul_le_mul h12_le h25_le h25 (mul_nonneg (by linarith) (by linarith))

private lemma polyF6_mono_r {a b p q : ℕ} {r1 r2 Y : ℤ}
    (hz1 : 5 * (q : ℤ) ≤ (p : ℤ) * Y + r1) (h12 : r1 ≤ r2) :
    polyF6 a b p q r1 Y ≤ polyF6 a b p q r2 Y := by
  unfold polyF6
  have hq : (0 : ℤ) ≤ (q : ℤ) := by omega
  have hb : (0 : ℤ) ≤ (b : ℤ) := by omega
  have hz12 : (p : ℤ) * Y + r1 ≤ (p : ℤ) * Y + r2 := by linarith
  have hprod := prod3_mono6 hq hz1 hz12
  have hmul :
      (b : ℤ) * ((((p : ℤ) * Y + r1) ^ 2 - (q : ℤ) ^ 2) *
          (((p : ℤ) * Y + r1) ^ 2 - 9 * (q : ℤ) ^ 2) *
          (((p : ℤ) * Y + r1) ^ 2 - 25 * (q : ℤ) ^ 2)) ≤
        (b : ℤ) * ((((p : ℤ) * Y + r2) ^ 2 - (q : ℤ) ^ 2) *
          (((p : ℤ) * Y + r2) ^ 2 - 9 * (q : ℤ) ^ 2) *
          (((p : ℤ) * Y + r2) ^ 2 - 25 * (q : ℤ) ^ 2)) :=
    mul_le_mul_of_nonneg_left hprod hb
  linarith

private structure Poly6 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  c6 : ℤ

private def poly6Eval (P : Poly6) (Y : ℤ) : ℤ :=
  P.c0 + Y * (P.c1 + Y * (P.c2 + Y * (P.c3 + Y * (P.c4 + Y * (P.c5 + Y * P.c6)))))

private def polyF6_coeffs (a b p q : ℕ) (r : ℤ) : Poly6 :=
  let pz : ℤ := p
  let qz : ℤ := q
  let az : ℤ := a
  let bz : ℤ := b
  let p2 := pz * pz
  let p3 := p2 * pz
  let p4 := p2 * p2
  let p5 := p4 * pz
  let p6 := p3 * p3
  let r2 := r * r
  let r3 := r2 * r
  let r4 := r2 * r2
  let r5 := r4 * r
  let r6 := r3 * r3
  let q2 := qz * qz
  let q4 := q2 * q2
  let q6 := q4 * q2
  ⟨ bz * (r6 - 35 * q2 * r4 + 259 * q4 * r2 - 225 * q6) + 225 * az * q6,
    bz * (6 * pz * r5 - 140 * q2 * pz * r3 + 518 * q4 * pz * r),
    bz * (15 * p2 * r4 - 210 * q2 * p2 * r2 + 259 * q4 * p2) - 259 * az * q6,
    bz * (20 * p3 * r3 - 140 * q2 * p3 * r),
    bz * (15 * p4 * r2 - 35 * q2 * p4) + 35 * az * q6,
    bz * (6 * p5 * r),
    bz * p6 - az * q6 ⟩

private lemma polyF6_coeffs_eval (a b p q : ℕ) (r Y : ℤ) :
    poly6Eval (polyF6_coeffs a b p q r) Y = polyF6 a b p q r Y := by
  unfold polyF6_coeffs poly6Eval polyF6 polyP6
  dsimp only
  ring

private def poly6ShiftLeft (P : Poly6) (A : ℤ) : Poly6 :=
  let A2 := A * A
  let A3 := A2 * A
  let A4 := A2 * A2
  let A5 := A4 * A
  let A6 := A3 * A3
  ⟨ P.c0 + P.c1 * A + P.c2 * A2 + P.c3 * A3 + P.c4 * A4 + P.c5 * A5 + P.c6 * A6,
    P.c1 + 2 * P.c2 * A + 3 * P.c3 * A2 + 4 * P.c4 * A3 + 5 * P.c5 * A4 + 6 * P.c6 * A5,
    P.c2 + 3 * P.c3 * A + 6 * P.c4 * A2 + 10 * P.c5 * A3 + 15 * P.c6 * A4,
    P.c3 + 4 * P.c4 * A + 10 * P.c5 * A2 + 20 * P.c6 * A3,
    P.c4 + 5 * P.c5 * A + 15 * P.c6 * A2,
    P.c5 + 6 * P.c6 * A,
    P.c6 ⟩

private def poly6NegArg (P : Poly6) : Poly6 :=
  ⟨P.c0, -P.c1, P.c2, -P.c3, P.c4, -P.c5, P.c6⟩

private def poly6ShiftRight (P : Poly6) (B : ℤ) : Poly6 :=
  poly6NegArg (poly6ShiftLeft P B)

private lemma poly6ShiftLeft_eval (P : Poly6) (A t : ℤ) :
    poly6Eval (poly6ShiftLeft P A) t = poly6Eval P (A + t) := by
  unfold poly6ShiftLeft poly6Eval
  dsimp only
  ring

private lemma poly6ShiftRight_eval (P : Poly6) (B t : ℤ) :
    poly6Eval (poly6ShiftRight P B) t = poly6Eval P (B - t) := by
  have h1 : poly6Eval (poly6ShiftRight P B) t = poly6Eval (poly6ShiftLeft P B) (-t) := by
    unfold poly6ShiftRight poly6NegArg poly6Eval
    dsimp only
    ring
  rw [h1, poly6ShiftLeft_eval]
  have h2 : B + -t = B - t := by ring
  rw [h2]

private def poly6LowerBound (Q : Poly6) (W : ℤ) : ℤ :=
  let W2 := W * W
  let W3 := W2 * W
  let W4 := W2 * W2
  let W5 := W4 * W
  let W6 := W3 * W3
  Q.c0 + negPart Q.c1 * W + negPart Q.c2 * W2 + negPart Q.c3 * W3 +
    negPart Q.c4 * W4 + negPart Q.c5 * W5 + negPart Q.c6 * W6

private def poly6UpperBound (Q : Poly6) (W : ℤ) : ℤ :=
  let W2 := W * W
  let W3 := W2 * W
  let W4 := W2 * W2
  let W5 := W4 * W
  let W6 := W3 * W3
  Q.c0 + posPart Q.c1 * W + posPart Q.c2 * W2 + posPart Q.c3 * W3 +
    posPart Q.c4 * W4 + posPart Q.c5 * W5 + posPart Q.c6 * W6

private lemma poly6LowerBound_le (Q : Poly6) {t W : ℤ} (ht : 0 ≤ t) (htW : t ≤ W) :
    poly6LowerBound Q W ≤ poly6Eval Q t := by
  have h1 := negPart_mul_pow_le Q.c1 t W 1 ht htW
  have h2 := negPart_mul_pow_le Q.c2 t W 2 ht htW
  have h3 := negPart_mul_pow_le Q.c3 t W 3 ht htW
  have h4 := negPart_mul_pow_le Q.c4 t W 4 ht htW
  have h5 := negPart_mul_pow_le Q.c5 t W 5 ht htW
  have h6 := negPart_mul_pow_le Q.c6 t W 6 ht htW
  have heval : poly6Eval Q t = Q.c0 + Q.c1 * t ^ 1 + Q.c2 * t ^ 2 + Q.c3 * t ^ 3 +
      Q.c4 * t ^ 4 + Q.c5 * t ^ 5 + Q.c6 * t ^ 6 := by
    unfold poly6Eval; ring
  have hlb : poly6LowerBound Q W = Q.c0 + negPart Q.c1 * W ^ 1 + negPart Q.c2 * W ^ 2 +
      negPart Q.c3 * W ^ 3 + negPart Q.c4 * W ^ 4 + negPart Q.c5 * W ^ 5 +
      negPart Q.c6 * W ^ 6 := by
    unfold poly6LowerBound; dsimp only; ring
  linarith

private lemma poly6_le_upperBound (Q : Poly6) {t W : ℤ} (ht : 0 ≤ t) (htW : t ≤ W) :
    poly6Eval Q t ≤ poly6UpperBound Q W := by
  have h1 := posPart_mul_pow_ge Q.c1 t W 1 ht htW
  have h2 := posPart_mul_pow_ge Q.c2 t W 2 ht htW
  have h3 := posPart_mul_pow_ge Q.c3 t W 3 ht htW
  have h4 := posPart_mul_pow_ge Q.c4 t W 4 ht htW
  have h5 := posPart_mul_pow_ge Q.c5 t W 5 ht htW
  have h6 := posPart_mul_pow_ge Q.c6 t W 6 ht htW
  have heval : poly6Eval Q t = Q.c0 + Q.c1 * t ^ 1 + Q.c2 * t ^ 2 + Q.c3 * t ^ 3 +
      Q.c4 * t ^ 4 + Q.c5 * t ^ 5 + Q.c6 * t ^ 6 := by
    unfold poly6Eval; ring
  have hub : poly6UpperBound Q W = Q.c0 + posPart Q.c1 * W ^ 1 + posPart Q.c2 * W ^ 2 +
      posPart Q.c3 * W ^ 3 + posPart Q.c4 * W ^ 4 + posPart Q.c5 * W ^ 5 +
      posPart Q.c6 * W ^ 6 := by
    unfold poly6UpperBound; dsimp only; ring
  linarith

private def checkSignOn6 (P : Poly6) (lo hi : ℤ) : Bool → Bool
  | true =>
    decide (0 < poly6LowerBound (poly6ShiftLeft P lo) (hi - lo)) ||
      decide (0 < poly6LowerBound (poly6ShiftRight P hi) (hi - lo))
  | false =>
    decide (poly6UpperBound (poly6ShiftLeft P lo) (hi - lo) < 0) ||
      decide (poly6UpperBound (poly6ShiftRight P hi) (hi - lo) < 0)

private lemma checkSignOn6_pos {P : Poly6} {lo hi Y : ℤ}
    (hchk : checkSignOn6 P lo hi true = true) (hlo : lo ≤ Y) (hhi : Y ≤ hi) :
    0 < poly6Eval P Y := by
  unfold checkSignOn6 at hchk
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
  rcases hchk with hL | hR
  · have ht0 : 0 ≤ Y - lo := by omega
    have htW : Y - lo ≤ hi - lo := by omega
    have hle := poly6LowerBound_le (poly6ShiftLeft P lo) ht0 htW
    rw [poly6ShiftLeft_eval] at hle
    have hY : lo + (Y - lo) = Y := by ring
    rw [hY] at hle
    linarith
  · have ht0 : 0 ≤ hi - Y := by omega
    have htW : hi - Y ≤ hi - lo := by omega
    have hle := poly6LowerBound_le (poly6ShiftRight P hi) ht0 htW
    rw [poly6ShiftRight_eval] at hle
    have hY : hi - (hi - Y) = Y := by ring
    rw [hY] at hle
    linarith

private lemma checkSignOn6_neg {P : Poly6} {lo hi Y : ℤ}
    (hchk : checkSignOn6 P lo hi false = true) (hlo : lo ≤ Y) (hhi : Y ≤ hi) :
    poly6Eval P Y < 0 := by
  unfold checkSignOn6 at hchk
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
  rcases hchk with hL | hR
  · have ht0 : 0 ≤ Y - lo := by omega
    have htW : Y - lo ≤ hi - lo := by omega
    have hle := poly6_le_upperBound (poly6ShiftLeft P lo) ht0 htW
    rw [poly6ShiftLeft_eval] at hle
    have hY : lo + (Y - lo) = Y := by ring
    rw [hY] at hle
    linarith
  · have ht0 : 0 ≤ hi - Y := by omega
    have htW : hi - Y ≤ hi - lo := by omega
    have hle := poly6_le_upperBound (poly6ShiftRight P hi) ht0 htW
    rw [poly6ShiftRight_eval] at hle
    have hY : hi - (hi - Y) = Y := by ring
    rw [hY] at hle
    linarith

private lemma checkSignOn6_ne_zero {P : Poly6} {lo hi Y : ℤ} {wantPos : Bool}
    (hchk : checkSignOn6 P lo hi wantPos = true) (hlo : lo ≤ Y) (hhi : Y ≤ hi) :
    poly6Eval P Y ≠ 0 := by
  cases wantPos
  · exact ne_of_lt (checkSignOn6_neg hchk hlo hhi)
  · exact ne_of_gt (checkSignOn6_pos hchk hlo hhi)

private def checkCoversSign6 (P : Poly6) (cur hi : ℤ) (wantPos : Bool) : List ℤ → Bool
  | [] => decide (hi < cur)
  | split :: rest =>
    decide (cur ≤ split) && checkSignOn6 P cur split wantPos &&
      checkCoversSign6 P (split + 1) hi wantPos rest

private lemma checkCoversSign6_pos {P : Poly6} {hi : ℤ} :
    ∀ (cur : ℤ) (splits : List ℤ),
      checkCoversSign6 P cur hi true splits = true →
      ∀ Y : ℤ, cur ≤ Y → Y ≤ hi → 0 < poly6Eval P Y
  | cur, [], hchk, Y, hlo, hhi => by
    unfold checkCoversSign6 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, split :: rest, hchk, Y, hlo, hhi => by
    unfold checkCoversSign6 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨_, hsign, hrest⟩
    by_cases hY : Y ≤ split
    · exact checkSignOn6_pos hsign hlo hY
    · exact checkCoversSign6_pos (split + 1) rest hrest Y (by omega) hhi

private lemma checkCoversSign6_neg {P : Poly6} {hi : ℤ} :
    ∀ (cur : ℤ) (splits : List ℤ),
      checkCoversSign6 P cur hi false splits = true →
      ∀ Y : ℤ, cur ≤ Y → Y ≤ hi → poly6Eval P Y < 0
  | cur, [], hchk, Y, hlo, hhi => by
    unfold checkCoversSign6 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, split :: rest, hchk, Y, hlo, hhi => by
    unfold checkCoversSign6 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨_, hsign, hrest⟩
    by_cases hY : Y ≤ split
    · exact checkSignOn6_neg hsign hlo hY
    · exact checkCoversSign6_neg (split + 1) rest hrest Y (by omega) hhi

private def checkCoversNonzero6 (P : Poly6) (cur hi : ℤ) : List (ℤ × Bool) → Bool
  | [] => decide (hi < cur)
  | (split, wantPos) :: rest =>
    decide (cur ≤ split) && checkSignOn6 P cur split wantPos &&
      checkCoversNonzero6 P (split + 1) hi rest

private lemma checkCoversNonzero6_sound {P : Poly6} {hi : ℤ} :
    ∀ (cur : ℤ) (certs : List (ℤ × Bool)),
      checkCoversNonzero6 P cur hi certs = true →
      ∀ Y : ℤ, cur ≤ Y → Y ≤ hi → poly6Eval P Y ≠ 0
  | cur, [], hchk, Y, hlo, hhi => by
    unfold checkCoversNonzero6 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, (split, wantPos) :: rest, hchk, Y, hlo, hhi => by
    unfold checkCoversNonzero6 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨_, hsign, hrest⟩
    by_cases hY : Y ≤ split
    · exact checkSignOn6_ne_zero hsign hlo hY
    · exact checkCoversNonzero6_sound (split + 1) rest hrest Y (by omega) hhi

private def checkAllR6 (a b p q : ℕ) (lo hi : ℤ) : ℤ → List (List (ℤ × Bool)) → Bool
  | _, [] => true
  | rCur, certs :: rest =>
    checkCoversNonzero6 (polyF6_coeffs a b p q rCur) lo hi certs &&
      checkAllR6 a b p q lo hi (rCur + 1) rest

private lemma checkAllR6_sound {a b p q : ℕ} {lo hi : ℤ} :
    ∀ (rCur : ℤ) (rCerts : List (List (ℤ × Bool))),
      checkAllR6 a b p q lo hi rCur rCerts = true →
      ∀ r Y : ℤ, rCur ≤ r → r < rCur + (rCerts.length : ℤ) →
        lo ≤ Y → Y ≤ hi → polyF6 a b p q r Y ≠ 0
  | rCur, [], _, r, _, hlo, hhi, _, _ => by
    simp only [List.length_nil, Nat.cast_zero, add_zero] at hhi
    omega
  | rCur, certs :: rest, hchk, r, Y, hrlo, hrhi, hYlo, hYhi => by
    unfold checkAllR6 at hchk
    rw [Bool.and_eq_true] at hchk
    rcases hchk with ⟨hhead, htail⟩
    by_cases hr : r = rCur
    · subst hr
      rw [← polyF6_coeffs_eval]
      exact checkCoversNonzero6_sound lo certs hhead Y hYlo hYhi
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hrhi
      exact checkAllR6_sound (rCur + 1) rest htail r Y (by omega) (by omega) hYlo hYhi

private def checkBlock6 (a b : ℕ) (blk : RatioBlock) : Bool :=
  decide (0 < blk.q) &&
  decide (5 * (blk.q : ℤ) ≤ (blk.p : ℤ) * blk.lo + (blk.rMin + (blk.rCerts.length : ℤ))) &&
  checkCoversSign6 (polyF6_coeffs a b blk.p blk.q (blk.rMin - 1)) blk.lo blk.hi false blk.loSplits &&
  checkCoversSign6 (polyF6_coeffs a b blk.p blk.q (blk.rMin + (blk.rCerts.length : ℤ))) blk.lo blk.hi true blk.hiSplits &&
  checkAllR6 a b blk.p blk.q blk.lo blk.hi blk.rMin blk.rCerts

private lemma checkBlock6_sound {a b : ℕ} {blk : RatioBlock}
    (hchk : checkBlock6 a b blk = true) {X Y : ℤ}
    (hX : 7 ≤ X) (hYlo : blk.lo ≤ Y) (hYhi : Y ≤ blk.hi)
    (heq : (b : ℤ) * polyP6 X = (a : ℤ) * polyP6 Y) : False := by
  unfold checkBlock6 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
  rcases hchk with ⟨hq_pos, h5q, hlo_cov, hhi_cov, hall⟩
  set r : ℤ := (blk.q : ℤ) * X - (blk.p : ℤ) * Y
  have hF0 : polyF6 a b blk.p blk.q r Y = 0 := polyF6_eq_zero_of_polyP6_eq heq
  have hr_ge : blk.rMin ≤ r := by
    by_contra hlt
    have hr_le : r ≤ blk.rMin - 1 := by omega
    have hz1 : 5 * (blk.q : ℤ) ≤ (blk.p : ℤ) * Y + r := by
      have hsub : (blk.p : ℤ) * Y + r = (blk.q : ℤ) * X := by ring
      rw [hsub]
      have hqZ : (1 : ℤ) ≤ (blk.q : ℤ) := by omega
      nlinarith
    have hmono := polyF6_mono_r (a := a) (b := b) hz1 hr_le
    have hneg : poly6Eval (polyF6_coeffs a b blk.p blk.q (blk.rMin - 1)) Y < 0 :=
      checkCoversSign6_neg blk.lo blk.loSplits hlo_cov Y hYlo hYhi
    rw [polyF6_coeffs_eval] at hneg
    linarith
  have hr_lt : r < blk.rMin + (blk.rCerts.length : ℤ) := by
    by_contra hge
    have hr_ge2 : blk.rMin + (blk.rCerts.length : ℤ) ≤ r := by omega
    have hz1 : 5 * (blk.q : ℤ) ≤ (blk.p : ℤ) * Y + (blk.rMin + (blk.rCerts.length : ℤ)) := by
      have hp0 : (0 : ℤ) ≤ (blk.p : ℤ) := by omega
      nlinarith
    have hmono := polyF6_mono_r (a := a) (b := b) hz1 hr_ge2
    have hpos : 0 < poly6Eval (polyF6_coeffs a b blk.p blk.q (blk.rMin + (blk.rCerts.length : ℤ))) Y :=
      checkCoversSign6_pos blk.lo blk.hiSplits hhi_cov Y hYlo hYhi
    rw [polyF6_coeffs_eval] at hpos
    linarith
  exact checkAllR6_sound blk.rMin blk.rCerts hall r Y hr_ge hr_lt hYlo hYhi hF0

private def checkRatioBlocks6 (a b : ℕ) (cur hi : ℤ) : List RatioBlock → Bool
  | [] => decide (hi < cur)
  | blk :: rest =>
    decide (blk.lo ≤ cur) && checkBlock6 a b blk && checkRatioBlocks6 a b (blk.hi + 1) hi rest

private lemma checkRatioBlocks6_sound {a b : ℕ} {hi : ℤ} :
    ∀ (cur : ℤ) (blocks : List RatioBlock),
      checkRatioBlocks6 a b cur hi blocks = true →
      ∀ X Y : ℤ, 7 ≤ X → cur ≤ Y → Y ≤ hi →
        (b : ℤ) * polyP6 X = (a : ℤ) * polyP6 Y → False
  | cur, [], hchk, _, _, _, hlo, hhi, _ => by
    unfold checkRatioBlocks6 at hchk
    rw [decide_eq_true_eq] at hchk
    omega
  | cur, blk :: rest, hchk, X, Y, hX, hlo, hhi, heq => by
    unfold checkRatioBlocks6 at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hchk
    rcases hchk with ⟨hblo, hblk, hrest⟩
    by_cases hY : Y ≤ blk.hi
    · exact checkBlock6_sound hblk hX (by omega) hY heq
    · exact checkRatioBlocks6_sound (blk.hi + 1) rest hrest X Y hX (by omega) hhi heq

private lemma no_prod6_eq_on_range {a b nLo nHi : ℕ} {yLo yHi : ℤ} {blocks : List RatioBlock}
    (hyLo : yLo = 2 * (nLo : ℤ) + 7) (hyHi : yHi = 2 * (nHi : ℤ) + 7)
    (hchk : checkRatioBlocks6 a b yLo yHi blocks = true)
    {m n : ℕ} (hn_lo : nLo ≤ n) (hn_hi : n ≤ nHi) :
    b * prod6 m ≠ a * prod6 n := by
  intro heq
  have hP := polyP6_ratio_of_prod6_eq heq
  exact checkRatioBlocks6_sound yLo blocks hchk
    (2 * (m : ℤ) + 7) (2 * (n : ℤ) + 7) (by omega) (by omega) (by omega) hP

-- =============================================================================
-- SECTION 6: k = 6 CERTIFIED CONVERGENT TABLES (14 <= n <= 10^12)
-- =============================================================================

private def k6_blocks_2_le_1e9 : List RatioBlock := [
  ⟨55, 49, 35, 1561, (-1), [1561], [113, 302, 668, 1143, 1526, 1561], [[(54, true), (63, true), (1561, false)], [(91, true), (186, true), (280, true), (321, true), (1561, false)]]⟩,
  ⟨5252, 4679, 1562, 39494, (-4), [3724, 9252, 21409, 39494], [4084, 39494], [[(1630, true), (2358, false), (5570, false), (13032, false), (25707, false), (39494, false)], [(2116, true), (2233, true), (3205, false), (7102, false), (15138, false), (25738, false), (34750, false), (37261, false), (39494, true)], [(2723, true), (3568, true), (3672, true), (4807, false), (9167, false), (15372, false), (20992, false), (22657, false), (39494, true)]]⟩,
  ⟨29798, 26547, 39495, 424799, (-1), [93897, 211604, 368089, 424799], [424799], [[(42125, true), (50667, false), (94691, false), (160227, false), (220404, false), (241074, false), (424799, true)]]⟩,
  ⟨1270810, 1132163, 424800, 11814356, (-3), [11814356], [1377116, 3587647, 7173432, 10947855, 11814356], [[(502641, true), (11814356, false)], [(649217, true), (741392, true), (11814356, false)], [(828987, true), (1237906, true), (1370360, true), (11814356, false)], [(1133527, true), (2385276, true), (3631481, true), (4250625, true), (11814356, false)]]⟩,
  ⟨12397847, 11045226, 11814357, 38259689, (-2), [22566402, 35948620, 38259689], [38259689], [[(16479015, false), (21709286, false), (23946156, false), (38259689, true)]]⟩,
  ⟨39735161, 35400004, 38259690, 465873087, (-1), [88438926, 200437243, 372063337, 465873087], [465873087], [[(54438540, true), (59041633, true), (59041651, true), (61008333, false), (96587713, false), (162480084, false), (225048167, false), (251540406, false), (465873087, true)]]⟩,
  ⟨702835051, 626154846, 465873088, 2000000007, (-2), [1066694175, 2000000007], [1871058878, 2000000007], [[(473864543, true), (495970625, false), (903728022, false), (1761152263, false), (2000000007, false)]]⟩
]

private def k6_blocks_5_2_le_1e9 : List RatioBlock := [
  ⟨7, 6, 35, 149, (-1), [76, 132, 149], [149], [[(59, false), (81, false), (87, false), (149, true)]]⟩,
  ⟨233, 200, 150, 1079, (-2), [317, 704, 1079], [1079], [[(200, true), (209, true), (314, false), (580, false), (924, false), (1079, false)]]⟩,
  ⟨812, 697, 1080, 6394, 0, [6394], [2694, 4886, 6394], [[(1952, true), (2650, true), (2823, true), (6394, false)]]⟩,
  ⟨7541, 6473, 6395, 57112, (-1), [57112], [17263, 35208, 54798, 57112], [[(9093, true), (9871, true), (57112, false)], [(13825, true), (21470, true), (25714, true), (57112, false)]]⟩,
  ⟨67057, 57560, 57113, 825737, (-1), [825737], [162520, 369262, 639477, 825737], [[(84082, true), (92573, true), (825737, false)], [(130244, true), (224165, true), (284625, true), (291567, true), (825737, false)]]⟩,
  ⟨1929571, 1656294, 825738, 9863106, (-3), [9863106], [2430101, 5359270, 9064121, 9863106], [[(956564, true), (9863106, false)], [(1241011, true), (1384113, true), (9863106, false)], [(1557278, true), (2202591, true), (2385503, true), (9863106, false)], [(1993035, true), (3649460, true), (5034430, true), (5405468, true), (9863106, false)]]⟩,
  ⟨23087795, 19817968, 9863107, 178040678, (-3), [178040678], [30418041, 75516669, 136714616, 178040678], [[(11565122, true), (178040678, false)], [(14966038, true), (16919374, true), (178040678, false)], [(18956938, true), (27622925, true), (30292525, true), (178040678, false)], [(24987540, true), (48585145, true), (71258443, true), (79441418, true), (178040678, false)]]⟩,
  ⟨413650739, 355067130, 178040679, 2000000007, (-3), [426913632, 1127154277, 2000000007], [2000000007], [[(216169437, true), (216169578, true), (231028747, false), (504997225, false), (1258139607, false), (2000000007, false)], [(280367451, true), (333525707, true), (333525997, true), (352256749, false), (701316810, false), (1600054500, false), (2000000007, false)], [(383849035, true), (643429186, true), (828344791, true), (835945622, true), (835945623, true), (850019436, false), (1216677584, false), (1878151045, false), (2000000007, false)]]⟩
]

private def k6_blocks_5_le_1e9 : List RatioBlock := [
  ⟨17, 13, 35, 1450, (-1), [103, 293, 751, 1450], [1450], [[(42, true), (86, false), (221, false), (535, false), (1096, false), (1450, false)]]⟩,
  ⟨17, 13, 1451, 3625, (-1), [2777, 3625], [3625], [[(2085, false), (2375, false), (3625, true)]]⟩,
  ⟨3158, 2415, 3626, 29843, (-1), [29843], [9279, 18102, 26505, 29843], [[(5064, true), (5454, true), (29843, false)], [(6722, true), (9422, true), (10185, true), (29843, false)], [(8152, true), (13949, true), (18158, true), (19020, true), (29843, false)]]⟩,
  ⟨34772, 26591, 29844, 133662, (-3), [61403, 115820, 133662], [133662], [[(34665, true), (39705, false), (67357, false), (106885, false), (133662, false)]]⟩,
  ⟨88509, 67685, 133663, 512910, (-2), [262418, 434982, 512910], [512910], [[(166764, true), (166981, true), (169733, false), (210199, false), (268635, false), (299300, false), (512910, true)]]⟩,
  ⟨319264, 244149, 512911, 2150312, (-1), [919455, 1568409, 2150312], [2150312], []⟩,
  ⟨1827075, 1397209, 2150313, 21192861, (-1), [21192861], [5604406, 11276319, 17446323, 21164616, 21192861], [[(3042799, true), (3296832, true), (21192861, false)], [(4104145, true), (5951136, true), (6529002, true), (21192861, false)], [(5046155, true), (8911664, true), (12086419, true), (12929950, true), (21192861, false)]]⟩,
  ⟨37499292, 28676627, 21192862, 241719157, (-4), [42515380, 93771612, 173366734, 241719157], [54092031, 241719157], [[(25367875, true), (25367942, true), (27410804, false), (51941425, false), (100446864, false), (162060552, false), (206984206, false), (216351215, false), (241719157, true)], [(33113179, true), (38413302, true), (38413719, true), (39522811, false), (60068709, false), (96640080, false), (131074030, false), (142875648, false), (241719157, true)]]⟩,
  ⟨314930200, 240834837, 241719158, 2000000007, (-3), [2000000007], [673945251, 1379322937, 2000000007], [[(244114761, true), (2000000007, false)], [(329718860, true), (350102655, true), (2000000007, false)], [(433287405, true), (566434120, true), (586949296, true), (2000000007, false)], [(550079915, true), (942641685, true), (1194824877, true), (1222579705, true), (2000000007, false)]]⟩
]

private def k6_blocks_10_le_1e9 : List RatioBlock := [
  ⟨22, 15, 35, 88, (-1), [88], [64, 88], [[(40, true), (88, false)], [(53, true), (63, true), (88, false)]]⟩,
  ⟨69, 47, 89, 223, (-3), [143, 199, 223], [223], []⟩,
  ⟨342, 233, 224, 1443, (-5), [447, 885, 1443], [508, 1443], [[(247, true), (340, false), (649, false), (1078, false), (1443, false)], [(323, true), (354, true), (460, false), (721, false), (981, false), (1089, false), (1443, true)]]⟩,
  ⟨1641, 1118, 1444, 9551, (-4), [2970, 5623, 8739, 9551], [9551], [[(1526, true), (2076, false), (3754, false), (5973, false), (7647, false), (8024, false), (9551, true)], [(2322, true), (2811, true), (2819, true), (2934, false), (3527, false), (4157, false), (4343, false), (9551, true)]]⟩,
  ⟨3715, 2531, 9552, 27959, (-1), [16394, 24588, 27959], [27959], []⟩,
  ⟨28079, 19130, 27960, 288744, (-3), [59248, 130760, 233578, 288744], [288744], [[(33035, true), (40167, false), (80013, false), (146626, false), (215771, false), (255708, false), (288744, true)], [(48490, true), (65359, true), (67678, true), (70467, false), (91181, false), (115951, false), (124817, false), (288744, true)]]⟩,
  ⟨136680, 93119, 288745, 1294503, 0, [1294503], [619868, 1031118, 1294503], [[(434551, true), (501382, true), (1294503, false)], [(548664, true), (788854, true), (875532, true), (1294503, false)]]⟩,
  ⟨848159, 577844, 1294504, 7778138, (-2), [2832581, 5987203, 7778138], [7778138], [[(1560306, true), (1560314, true), (1726932, false), (3206654, false), (5617078, false), (7778138, false)]]⟩,
  ⟨7770111, 5293715, 7778139, 83010087, (-3), [16595099, 36770840, 66537934, 83010087], [83010087], [[(9091499, true), (9091511, true), (9943492, false), (18947438, false), (36046389, false), (57278075, false), (71624354, false), (73918576, false), (83010087, true)], [(13295319, true), (17599702, true), (17995368, true), (17995373, true), (18124724, false), (22366145, false), (30601770, false), (36518166, false), (37344684, false), (83010087, true)]]⟩,
  ⟨121777299, 82965908, 83010088, 2000000007, (-4), [2000000007], [287286972, 781227684, 1663843451, 2000000007], [[(94487840, true), (2000000007, false)], [(116329442, true), (125302858, true), (2000000007, false)], [(141509596, true), (181626138, true), (185152214, true), (2000000007, false)], [(177394652, true), (283190213, true), (344788557, true), (2000000007, false)], [(238597324, true), (534305698, true), (884777993, true), (1107262395, true), (1123398752, true), (2000000007, false)]]⟩
]

private def k6_blocks_2_1e9_1e10 : List RatioBlock := [
  ⟨2440055098, 2173841959, 2000000007, 20000000007, (-1), [20000000007], [5927770937, 14758708695, 20000000007], [[(2656606697, true), (2773736254, true), (20000000007, false)], [(4711969457, true), (8397056742, true), (11176542924, true), (11785094761, true), (20000000007, false)]]⟩
]

private def k6_blocks_5_2_1e9_1e10 : List RatioBlock := [
  ⟨413650739, 355067130, 2000000007, 8933671855, (-2), [4276247708, 7223859448, 8933671855], [8933671855], [[(3783852870, false), (5602420601, false), (6624291182, false), (8933671855, true)], [(2523530821, false), (2642962966, false), (8933671855, true)]]⟩,
  ⟨12237328493, 10504207287, 8933671856, 20000000007, (-2), [17607759512, 20000000007], [14622111730, 20000000007], []⟩
]

private def k6_blocks_5_1e9_1e10 : List RatioBlock := [
  ⟨2292618773, 1753221725, 2000000007, 5023772874, (-3), [3429232609, 5023772874], [3449813381, 5023772874], []⟩,
  ⟨2607548973, 1994056562, 5023772875, 20000000007, 0, [20000000007], [11716883208, 20000000007], [[(7784978503, true), (9301916309, true), (20000000007, false)], [(10230949387, true), (15501347742, true), (18402513260, true), (20000000007, false)]]⟩
]

private def k6_blocks_10_1e9_1e10 : List RatioBlock := [
  ⟨121777299, 82965908, 2000000007, 6324555332, 1, [6324555332], [3876080983, 5770499109, 6324555332], [[(3044705806, true), (3660286080, true), (6324555332, false)]]⟩,
  ⟨4833089564, 3292745589, 6324555333, 20000000007, (-2), [10782231681, 18848183398, 20000000007], [20000000007], []⟩
]

private def k6_blocks_2_1e10_1e11 : List RatioBlock := [
  ⟨51943992109, 46276835985, 20000000007, 200000000007, (-3), [44523213572, 102480195229, 199742659633, 200000000007], [200000000007], [[(22516716041, true), (22516719891, true), (22974339431, false), (40854397440, false), (88820921849, false), (164953387081, false), (200000000007, false)], [(31990780468, true), (38698424085, true), (38698752145, true), (39001539555, false), (56654108808, false), (97172972078, false), (139037755606, false), (162490661161, false), (200000000007, true)]]⟩
]

private def k6_blocks_5_2_1e10_1e11 : List RatioBlock := [
  ⟨44594437315, 38278715299, 20000000007, 200000000007, (-3), [43015522775, 100080528531, 200000000007], [200000000007], [[(24568020704, true), (24568104811, true), (25255440669, false), (46129472949, false), (100849148024, false), (187955418642, false), (200000000007, false)], [(32995059096, true), (41773525149, true), (41823653564, true), (42240438407, false), (63540024989, false), (110322109389, false), (159718640868, false), (188615261262, false), (200000000007, true)]]⟩
]

private def k6_blocks_5_1e10_1e11 : List RatioBlock := [
  ⟨17937912611, 13717561097, 20000000007, 200000000007, (-2), [200000000007], [57189502441, 127623302867, 200000000007], [[(21578720280, true), (200000000007, false)], [(33214199892, true), (41981626414, true), (42337340466, true), (200000000007, false)]]⟩
]

private def k6_blocks_10_1e10_1e11 : List RatioBlock := [
  ⟨19454135555, 13253948264, 20000000007, 65000000007, (-3), [38571778536, 65000000007], [65000000007], [[(26781706108, true), (27801974649, true), (27801976975, true), (28007842333, false), (37549422062, false), (55783065566, false), (65000000007, false)]]⟩,
  ⟨53529317101, 36469099203, 65000000008, 200000000007, (-2), [118533569188, 200000000007], [200000000007], [[(102440574307, true), (119028435012, true), (119037319816, true), (119291694711, false), (145730508127, false), (200000000007, false)]]⟩
]

private def k6_blocks_2_1e11_1e12 : List RatioBlock := [
  ⟨106328039316, 94727513929, 200000000007, 2000000000007, 0, [2000000000007], [508385653685, 1072279419934, 1783477637188, 2000000000007], [[(290180233535, true), (318629202316, true), (2000000000007, false)], [(423613562567, true), (698089021024, true), (879378028122, true), (905544100771, true), (2000000000007, false)], [(490919891327, true), (950188832474, true), (1405931831002, true), (1648447321099, true), (2000000000007, false)]]⟩
]

private def k6_blocks_5_2_1e11_1e12 : List RatioBlock := [
  ⟨149961866356, 128723399903, 200000000007, 632455532045, (-2), [398555278904, 632455532045], [632455532045], [[(323848182546, false), (446910895973, false), (504015490793, false), (632455532045, true)]]⟩,
  ⟨405291161753, 347891484410, 632455532046, 2000000000007, (-1), [1352258923312, 2000000000007], [2000000000007], []⟩
]

private def k6_blocks_5_1e11_1e12 : List RatioBlock := [
  ⟨17937912611, 13717561097, 200000000007, 2000000000007, 0, [2000000000007], [520502266538, 1211536660707, 2000000000007], [[(256880808399, true), (265119685959, true), (2000000000007, false)], [(487624209768, true), (944510056443, true), (1405742493265, true), (1660199887584, true), (2000000000007, false)]]⟩
]

private def k6_blocks_10_1e11_1e12 : List RatioBlock := [
  ⟨53529317101, 36469099203, 200000000007, 632455532045, (-3), [388225619604, 609806578139, 632455532045], [632455532045], [[(350488113213, false), (488048841595, false), (538577125069, false), (632455532045, true)], [(261976857365, false), (281491242945, false), (632455532045, true)]]⟩,
  ⟨301721767051, 205560646954, 632455532046, 2000000000007, (-1), [979829057015, 1536573077263, 2000000000007], [2000000000007], []⟩
]

private lemma check_k6_2_le_1e9 :
    checkRatioBlocks6 2 1 35 2000000007 k6_blocks_2_le_1e9 = true := by decide

private lemma check_k6_5_2_le_1e9 :
    checkRatioBlocks6 5 2 35 2000000007 k6_blocks_5_2_le_1e9 = true := by decide

private lemma check_k6_5_le_1e9 :
    checkRatioBlocks6 5 1 35 2000000007 k6_blocks_5_le_1e9 = true := by decide

private lemma check_k6_10_le_1e9 :
    checkRatioBlocks6 10 1 35 2000000007 k6_blocks_10_le_1e9 = true := by decide

private lemma check_k6_2_1e9_1e10 :
    checkRatioBlocks6 2 1 2000000007 20000000007 k6_blocks_2_1e9_1e10 = true := by decide

private lemma check_k6_5_2_1e9_1e10 :
    checkRatioBlocks6 5 2 2000000007 20000000007 k6_blocks_5_2_1e9_1e10 = true := by decide

private lemma check_k6_5_1e9_1e10 :
    checkRatioBlocks6 5 1 2000000007 20000000007 k6_blocks_5_1e9_1e10 = true := by decide

private lemma check_k6_10_1e9_1e10 :
    checkRatioBlocks6 10 1 2000000007 20000000007 k6_blocks_10_1e9_1e10 = true := by decide

private lemma check_k6_2_1e10_1e11 :
    checkRatioBlocks6 2 1 20000000007 200000000007 k6_blocks_2_1e10_1e11 = true := by decide

private lemma check_k6_5_2_1e10_1e11 :
    checkRatioBlocks6 5 2 20000000007 200000000007 k6_blocks_5_2_1e10_1e11 = true := by decide

private lemma check_k6_5_1e10_1e11 :
    checkRatioBlocks6 5 1 20000000007 200000000007 k6_blocks_5_1e10_1e11 = true := by decide

private lemma check_k6_10_1e10_1e11 :
    checkRatioBlocks6 10 1 20000000007 200000000007 k6_blocks_10_1e10_1e11 = true := by decide

private lemma check_k6_2_1e11_1e12 :
    checkRatioBlocks6 2 1 200000000007 2000000000007 k6_blocks_2_1e11_1e12 = true := by decide

private lemma check_k6_5_2_1e11_1e12 :
    checkRatioBlocks6 5 2 200000000007 2000000000007 k6_blocks_5_2_1e11_1e12 = true := by decide

private lemma check_k6_5_1e11_1e12 :
    checkRatioBlocks6 5 1 200000000007 2000000000007 k6_blocks_5_1e11_1e12 = true := by decide

private lemma check_k6_10_1e11_1e12 :
    checkRatioBlocks6 10 1 200000000007 2000000000007 k6_blocks_10_1e11_1e12 = true := by decide

private lemma no_prod6_eq_le_1e12 {a b : ℕ} {b1 b2 b3 b4 : List RatioBlock}
    (h1 : checkRatioBlocks6 a b 35 2000000007 b1 = true)
    (h2 : checkRatioBlocks6 a b 2000000007 20000000007 b2 = true)
    (h3 : checkRatioBlocks6 a b 20000000007 200000000007 b3 = true)
    (h4 : checkRatioBlocks6 a b 200000000007 2000000000007 b4 = true)
    {m n : ℕ} (hn_lo : 14 ≤ n) (hn_hi : n ≤ 1000000000000) :
    b * prod6 m ≠ a * prod6 n := by
  by_cases hmid : n ≤ 10000000000
  · by_cases hle1 : n ≤ 1000000000
    · exact no_prod6_eq_on_range (nLo := 14) (nHi := 1000000000) (by norm_num) (by norm_num) h1 hn_lo hle1
    · exact no_prod6_eq_on_range (nLo := 1000000000) (nHi := 10000000000) (by norm_num) (by norm_num) h2 (by omega) hmid
  · by_cases hle3 : n ≤ 100000000000
    · exact no_prod6_eq_on_range (nLo := 10000000000) (nHi := 100000000000) (by norm_num) (by norm_num) h3 (by omega) hle3
    · exact no_prod6_eq_on_range (nLo := 100000000000) (nHi := 1000000000000) (by norm_num) (by norm_num) h4 (by omega) hn_hi

private lemma no_k6_all_four_ratios_le_1e12 (m n : ℕ)
    (hn_lo : 14 ≤ n) (hn_hi : n ≤ 1000000000000) :
    prod6 m ≠ 2 * prod6 n ∧
    2 * prod6 m ≠ 5 * prod6 n ∧
    prod6 m ≠ 5 * prod6 n ∧
    prod6 m ≠ 10 * prod6 n := by
  refine ⟨?_, no_prod6_eq_le_1e12 check_k6_5_2_le_1e9 check_k6_5_2_1e9_1e10 check_k6_5_2_1e10_1e11 check_k6_5_2_1e11_1e12 hn_lo hn_hi, ?_, ?_⟩
  · intro h
    exact no_prod6_eq_le_1e12 check_k6_2_le_1e9 check_k6_2_1e9_1e10 check_k6_2_1e10_1e11 check_k6_2_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)
  · intro h
    exact no_prod6_eq_le_1e12 check_k6_5_le_1e9 check_k6_5_1e9_1e10 check_k6_5_1e10_1e11 check_k6_5_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)
  · intro h
    exact no_prod6_eq_le_1e12 check_k6_10_le_1e9 check_k6_10_1e9_1e10 check_k6_10_1e10_1e11 check_k6_10_1e11_1e12 hn_lo hn_hi (by rw [one_mul]; exact h)

-- =============================================================================
-- SECTION 7: PUBLIC HYPOTHESES H1, H2 AND MAIN REDUCTION THEOREM
-- =============================================================================

/-- Residual `k = 5` branch above the trillion frontier (`1,000,000,000,000 < n`),
    with strict gap `n + 6 <= m` and linear ceiling `m + 1 < 3 * (n + 5)`. -/
def H1 : Prop :=
  ∀ m n : ℕ,
    1000000000000 < n →
    n + 6 ≤ m →
    m + 1 < 3 * (n + 5) →
    Finset.lcmInterval m 5 ≠ Finset.lcmInterval n 5

/-- Residual `k = 6` branch above the trillion frontier (`1,000,000,000,000 < n`),
    with strict gap `n + 7 <= m` and linear ceiling `m + 1 < 3 * (n + 6)`. -/
def H2 : Prop :=
  ∀ m n : ℕ,
    1000000000000 < n →
    n + 7 ≤ m →
    m + 1 < 3 * (n + 6) →
    Finset.lcmInterval m 6 ≠ Finset.lcmInterval n 6

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1.H1
  intro k m n hk5 hk6 _hm500 hn162 hgap hlin heq
  have hk_cases : k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl
  · by_cases hn_gt : 1000000000000 < n
    · exact h1 m n hn_gt hgap hlin heq
    · have hn_le : n ≤ 1000000000000 := by omega
      have hno := no_k5_all_seven_ratios_162_to_1e12 m n hn162 hn_le
      rcases k5_ratio_exhaustive heq (by omega) with h | h | h | h | h | h | h
      · exact hno.1 h
      · exact hno.2.1 h
      · exact hno.2.2.1 h
      · exact hno.2.2.2.1 h
      · exact hno.2.2.2.2.1 h
      · exact hno.2.2.2.2.2.1 h
      · exact hno.2.2.2.2.2.2 h
  · by_cases hn_gt : 1000000000000 < n
    · exact h2 m n hn_gt hgap hlin heq
    · have hn_le : n ≤ 1000000000000 := by omega
      have hno := no_k6_all_four_ratios_le_1e12 m n (by omega) hn_le
      rcases k6_ratio_exhaustive heq (by omega) with h | h | h | h
      · exact hno.1 h
      · exact hno.2.1 h
      · exact hno.2.2.1 h
      · exact hno.2.2.2 h

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H1_R1_H1_R1
