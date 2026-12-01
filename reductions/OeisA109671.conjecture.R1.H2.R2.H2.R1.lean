import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2
import Mathlib

/-!
Reduction of step OeisA109671.conjecture.R1.H2.R2.H2: every m > 0 coprime to 105 with
m ≡ 2 (mod 3) is a value a(n), n > 0, of A109671.

H1 and H2 are the remaining hard cases; main proves the two families just below a power of 3,
m = 3^j - 1 and m = 2 * 3^j - 1: the top values a(2^(2h+1) - 1) = 3^h and a(2^(2h) - 1) = 2 * 3^(h-1)
(from a(2^(k+2) - 1) = 3 a(2^k - 1), the scaling block at 3 * 2^k), and a(2^k + 1) = a(2^k - 1) - 1.

* H1: m odd, coprime to 105, m ≡ 2 (mod 3), m + 1 neither 3^j nor 2 * 3^j: m occurs.
* H2: m even, coprime to 105, m ≡ 2 (mod 3), m + 1 neither 3^j nor 2 * 3^j: m occurs.
Tested range: every m ≤ 14731 with 3 ∤ m occurs among a(1..2^30) (compute/a109671.c on the
research branch oma/OeisA109671.conjecture.R1.H2-research), the same range as the step itself.
Lemmas from research legs by the same owner (TopValues.lean on that branch).
-/

-- Reduction OeisA109671.conjecture.R1.H2.R2.H2.R1 of step OeisA109671.conjecture.R1.H2.R2.H2
-- Proves the families 3^j - 1 and 2 * 3^j - 1; the rest, split by parity of m, are H1, H2.

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2_H2_R1

open OeisA109671 Finset
open A109671R2 (a_even a_odd a_dyadic a_block_scale firstValue firstDouble focusDouble a_one)

theorem seed : ∀ k : ℕ, 0 < k → a (3 * 2 ^ k - 1) = 1 := by
  intro k hk
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨j, rfl⟩
  have hf (j : ℕ) : ∀ i < 3 * 2 ^ j - 1, 2 * a (3 * 2 ^ j - (i + 1)) ≤
      ∑ l ∈ range i, a (3 * 2 ^ j - (l + 1)) + 2 := by
    induction j with
    | zero =>
      intro i hi
      have hi' : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi' with rfl | rfl
      · have h : a 2 = 1 := by rw [show (2 : ℕ) = 2 * 1 by decide, a_even, firstValue]
        simp [h]
      · simp [firstValue]
    | succ j ih =>
      rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
      exact focusDouble (by positivity) (dvd_mul_right 3 _) ih
  rw [pow_succ, show 3 * (2 ^ j * 2) = 2 * (3 * 2 ^ j) by ring]
  exact firstDouble (by positivity) (dvd_mul_right 3 _) (hf j)

theorem T_step (k : ℕ) (hk : 1 ≤ k) : a (2 ^ (k + 2) - 1) = 3 * a (2 ^ k - 1) := by
  have h1 : 0 < 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have h2 : 2 ^ k - 1 < 2 ^ k := by omega
  have e : 2 ^ (k + 2) - 1 = 3 * 2 ^ k + (2 ^ k - 1) := by
    rw [pow_add]; omega
  rw [e, a_block_scale seed k _ h1 h2]

theorem a_three : a 3 = 2 := by
  change a (2 * 1 + 1) = 2
  rw [a_odd 1 (by decide), show 2 * 1 - 1 = 1 by decide, a_one]
  decide

theorem top_odd (h : ℕ) : a (2 ^ (2 * h + 1) - 1) = 3 ^ h := by
  induction h with
  | zero => simpa using a_one
  | succ h ih =>
    rw [show 2 * (h + 1) + 1 = (2 * h + 1) + 2 by ring, T_step _ (by omega), ih, pow_succ]
    ring

theorem top_even (h : ℕ) (hh : 1 ≤ h) : a (2 ^ (2 * h) - 1) = 2 * 3 ^ (h - 1) := by
  induction h, hh using Nat.le_induction with
  | base => simpa using a_three
  | succ h hh ih =>
    rw [show 2 * (h + 1) = 2 * h + 2 by ring, T_step _ (by omega), ih,
      show h + 1 - 1 = (h - 1) + 1 by omega, pow_succ]
    ring

theorem top_gt_one (k : ℕ) (hk : 2 ≤ k) : 1 < a (2 ^ k - 1) := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [top_even h (by omega)]
    have := Nat.one_le_pow (h - 1) 3 (by norm_num)
    omega
  · rw [top_odd h]
    exact Nat.one_lt_pow (by omega) (by norm_num)

theorem after_pow (k : ℕ) (hk : 2 ≤ k) : a (2 ^ k + 1) = a (2 ^ k - 1) - 1 := by
  have hp : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : 0 < 2 ^ (k - 1) := by positivity
  have hmid : a (2 ^ (k - 1)) = 1 := by
    have := a_dyadic 1 (k - 1)
    rw [mul_one] at this
    rw [this, a_one]
  have hgt := top_gt_one k hk
  rw [hp, a_odd _ hpos, hmid] at *
  rw [if_pos hgt]

def H1 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 2 → m % 2 = 1 →
  (∀ j : ℕ, m + 1 ≠ 3 ^ j) → (∀ j : ℕ, m + 1 ≠ 2 * 3 ^ j) → ∃ n : ℕ, 0 < n ∧ a n = m

def H2 : Prop := ∀ m : ℕ, 0 < m → Nat.Coprime m 105 → m % 3 = 2 → m % 2 = 0 →
  (∀ j : ℕ, m + 1 ≠ 3 ^ j) → (∀ j : ℕ, m + 1 ≠ 2 * 3 ^ j) → ∃ n : ℕ, 0 < n ∧ a n = m

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 m hm hc h3
  by_cases hA : ∃ j : ℕ, m + 1 = 3 ^ j
  · obtain ⟨j, hj⟩ := hA
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with rfl | h
      · simp at hj; omega
      · exact h
    refine ⟨2 ^ (2 * j + 1) + 1, by positivity, ?_⟩
    rw [after_pow _ (by omega), top_odd, ← hj]
    omega
  by_cases hB : ∃ j : ℕ, m + 1 = 2 * 3 ^ j
  · obtain ⟨j, hj⟩ := hB
    refine ⟨2 ^ (2 * (j + 1)) + 1, by positivity, ?_⟩
    rw [after_pow _ (by omega), top_even (j + 1) (by omega), Nat.add_sub_cancel, ← hj]
    omega
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact h2 m hm hc h3 h (fun j hj => hA ⟨j, hj⟩) (fun j hj => hB ⟨j, hj⟩)
  · exact h1 m hm hc h3 h (fun j hj => hA ⟨j, hj⟩) (fun j hj => hB ⟨j, hj⟩)

end OMA.R_OeisA109671_conjecture_R1_H2_R2_H2_R1
