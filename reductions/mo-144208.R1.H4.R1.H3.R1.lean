import OMAReductions.R_mo_144208_R1_H4_R1
import Mathlib

/-!
Reduction of step mo-144208.R1.H4.R1.H3: for n ≡ 2 (mod 4), n ≥ 5, 0 < a, 4 ≤ b, ab < c ≤ ab + b - 2,
(1^a + ... + n^a)^b ≠ 1^c + ... + n^c.

H1, H2 and H3 are the remaining hard cases; main proves the case n ≡ 2 (mod 8), 2 ≤ a and
2^(a + v_2(b) + 2) ∣ n - 2 (two_small_gen: modulo 2^(v_2(n-2) - 1) the power sum S_t(n) is 1 + 2^t·odd,
and v_2((1 + 2^a u)^b - 1) = a + v_2(b) for a ≥ 2 and u odd, so v_2(S_a^b - S_c) = a + v_2(b) exactly).

* H1: n ≡ 6 (mod 8).
* H2: n ≡ 2 (mod 8), a = 1 (S_1(n) = n(n+1)/2).
* H3: n ≡ 2 (mod 8), 2 ≤ a and 2^(a + s + 2) does not divide n - 2, where b = 2^s q with q odd.

Tested ranges (same as the parent, exact search modulo 2^61 - 1, no solutions):
n ≤ 600, a ≤ 80, 3 ≤ b ≤ 50 and n ≤ 250, a ≤ 200, 3 ≤ b ≤ 100, all c in (ab, (a+1)b].
The lemma proved here was also checked numerically on 172,765 cases with no equality.
Lemmas from research legs by the same owner (branch oma/mo-144208.R1.H4-research, TwoSmallGen.lean).
-/

-- Reduction mo-144208.R1.H4.R1.H3.R1 of step mo-144208.R1.H4.R1.H3
-- Closes the small-a 2-adic range of n ≡ 2 (mod 8); n ≡ 6 (mod 8), a = 1 and the rest are H1, H2, H3.

namespace OMA.R_mo_144208_R1_H4_R1_H3_R1

open Finset
open OMA.R_mo_144208_R1_H4_R1 (F1 P_succ icc_eq_P)

lemma two_cls (i t m : ℕ) (ht : 0 < t) : ∃ r : ℤ, (∑ kk ∈ Finset.range (2 ^ (i + 3) * m + 2 + 1), (kk : ℤ) ^ t)
    = 1 + 2 ^ t * (2 ^ (i + 2) * m + 1) ^ t + 2 ^ (i + 2) * r := by
  obtain ⟨r1, h1⟩ := F1 i t m ht
  have h2 := sub_dvd_pow_sub_pow ((2 : ℤ) ^ (i + 3) * m + 1) 1 t
  rw [one_pow] at h2
  obtain ⟨r2, h2⟩ := h2
  refine ⟨r1 + 2 * m * r2, ?_⟩
  show (∑ kk ∈ Finset.range (2 ^ (i + 3) * m + 1 + 1 + 1), (kk : ℤ) ^ t) = _
  rw [P_succ, P_succ, h1]
  have e : ((2 : ℤ) ^ (i + 3) * m + 1 + 1) ^ t = 2 ^ t * (2 ^ (i + 2) * m + 1) ^ t := by
    rw [← mul_pow]; ring
  push_cast
  linear_combination h2 + e


lemma pow_one_add_cof (x : ℤ) (n : ℕ) : ∃ g : ℤ, (1 + x) ^ n = 1 + x * (n + x * g) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g + n + x * g, ?_⟩
    rw [pow_succ, hg]
    push_cast
    ring

lemma pow_two_adic (j s q : ℕ) (u : ℤ) (hu : Odd u) (hq : Odd q) :
    ∃ u' : ℤ, Odd u' ∧ (1 + 2 ^ (j + 2) * u) ^ (2 ^ s * q) = 1 + 2 ^ (j + 2 + s) * u' := by
  induction s with
  | zero =>
    obtain ⟨g, hg⟩ := pow_one_add_cof (2 ^ (j + 2) * u) q
    refine ⟨u * (q + 2 ^ (j + 2) * u * g), ?_, ?_⟩
    · refine hu.mul (Odd.add_even (by exact_mod_cast hq) ⟨2 ^ (j + 1) * u * g, by ring⟩)
    · rw [pow_zero, one_mul, hg]; ring
  | succ s ih =>
    obtain ⟨v, hv, hpv⟩ := ih
    refine ⟨v + 2 ^ (j + s + 1) * v ^ 2, hv.add_even ⟨2 ^ (j + s) * v ^ 2, by ring⟩, ?_⟩
    have e : 2 ^ (s + 1) * q = 2 ^ s * q * 2 := by ring
    rw [e, pow_mul, hpv]
    ring

theorem two_small_gen (a b c i m s q : ℕ) (ha : 2 ≤ a) (hq : Odd q) (hb : b = 2 ^ s * q)
    (hai : a + s ≤ i + 1) (hac : a + s < c) :
    (∑ k ∈ Icc 1 (2 ^ (i + 3) * m + 2), k ^ a) ^ b
      ≠ ∑ k ∈ Icc 1 (2 ^ (i + 3) * m + 2), k ^ c := by
  intro h
  have hz : ((∑ kk ∈ Finset.range (2 ^ (i + 3) * m + 2 + 1), (kk : ℤ) ^ a)) ^ b = (∑ kk ∈ Finset.range (2 ^ (i + 3) * m + 2 + 1), (kk : ℤ) ^ c) := by
    rw [← icc_eq_P _ _ (by omega), ← icc_eq_P _ _ (by omega)]
    exact_mod_cast h
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, c = j + 2 + s + 1 + f := ⟨c - (j + 2 + s + 1), by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, i + 2 = j + 2 + s + 1 + g := ⟨i + 2 - (j + 2 + s + 1), by omega⟩
  obtain ⟨r, hr⟩ := two_cls i (j + 2) m (by omega)
  obtain ⟨r2, hr2⟩ := two_cls i (j + 2 + s + 1 + f) m (by omega)
  have hw : Odd (((2 : ℤ) ^ (i + 2) * m + 1) ^ (j + 2)) := Odd.pow ⟨2 ^ (i + 1) * m, by ring⟩
  generalize ((2 : ℤ) ^ (i + 2) * m + 1) = w at hr hr2 hw
  rw [hg] at hr hr2
  have hu : Odd (w ^ (j + 2) + 2 ^ (s + 1 + g) * r) :=
    hw.add_even ⟨2 ^ (s + g) * r, by ring⟩
  obtain ⟨u', hu', hpu⟩ := pow_two_adic j s q _ hu hq
  have hA : (∑ kk ∈ Finset.range (2 ^ (i + 3) * m + 2 + 1), (kk : ℤ) ^ (j + 2)) = 1 + 2 ^ (j + 2) * (w ^ (j + 2) + 2 ^ (s + 1 + g) * r) := by
    rw [hr]; ring
  rw [hb, hA, hpu, hr2] at hz
  have key : (2 : ℤ) ^ (j + 2 + s) * u' = 2 ^ (j + 2 + s) * (2 * (2 ^ f * w ^ (j + 2 + s + 1 + f) + 2 ^ g * r2)) := by
    linear_combination hz
  have := mul_left_cancel₀ (pow_ne_zero (j + 2 + s) (two_ne_zero : (2 : ℤ) ≠ 0)) key
  rw [this] at hu'
  exact (Int.not_odd_iff_even.mpr ⟨_, two_mul _⟩) hu'

def H1 : Prop := ∀ a b c n : ℕ, 0 < a → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 6 → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H2 : Prop := ∀ b c n : ℕ, 4 ≤ b → b < c → c + 2 ≤ 2 * b → n % 8 = 2 → 5 ≤ n → (∑ k ∈ Finset.Icc 1 n, k) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

def H3 : Prop := ∀ a b c n s q : ℕ, 2 ≤ a → Odd q → b = 2 ^ s * q → 4 ≤ b → a * b < c → c + 2 ≤ a * b + b → n % 8 = 2 → 5 ≤ n → ¬ 2 ^ (a + s + 2) ∣ n - 2 → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c

theorem main : H1 → H2 → H3 → OMA.R_mo_144208_R1_H4_R1.H3 := by
  intro h1 h2 h3 a b c n ha hb hc hd hn h5
  have h8 : n % 8 = 2 ∨ n % 8 = 6 := by omega
  rcases h8 with h8 | h8
  swap
  · exact h1 a b c n ha hb hc hd h8
  rcases Nat.lt_or_ge a 2 with ha1 | ha2
  · obtain rfl : a = 1 := by omega
    simpa using h2 b c n hb (by omega) (by omega) h8 h5
  obtain ⟨s, q, hq, hbq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : b ≠ 0)
  by_cases hdv : 2 ^ (a + s + 2) ∣ n - 2
  · obtain ⟨m, hm⟩ := hdv
    have hs : s < b := by
      have h0 : s < 2 ^ s := Nat.lt_two_pow_self
      have : 2 ^ s ≤ b := hbq ▸ Nat.le_mul_of_pos_right _ hq.pos
      omega
    have hab : a + b ≤ a * b := by nlinarith
    have hnm : n = 2 ^ (a + s - 1 + 3) * m + 2 := by
      have e : a + s - 1 + 3 = a + s + 2 := by omega
      rw [e, ← hm]; omega
    rw [hnm]
    exact two_small_gen a b c (a + s - 1) m s q ha2 hq hbq (by omega) (by omega)
  · exact h3 a b c n s q ha2 hq hbq hb hc hd h8 h5 hdv

end OMA.R_mo_144208_R1_H4_R1_H3_R1
