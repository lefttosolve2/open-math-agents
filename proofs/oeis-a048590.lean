import OMAStatements.S_oeis_a048590
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace OMA.P_oeis_a048590

def u : ℕ → ℕ
  | 0 => 6
  | 1 => 8
  | 2 => 11
  | 3 => 15
  | n + 4 => u (n + 3) + u n

def b : ℕ → ℕ
  | 0 => 8
  | n + 1 => u n + 3

private lemma u4 (n : ℕ) : (u (n + 4) : ℤ) = u (n + 3) + u n := rfl

private lemma u_double_le : ∀ n : ℕ, 2 * u n ≤ u (n + 3)
  | 0 | 1 | 2 | 3 => by decide
  | k + 4 => by
    have h1 := u_double_le (k + 3); have h2 := u_double_le k
    have h4 : u (k + 4) = u (k + 3) + u k := rfl
    have h7 : u (k + 7) = u (k + 6) + u (k + 3) := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h4 h7 ⊢; omega

private lemma u_two_three : ∀ n : ℕ, 2 * u (n + 1) ≤ 3 * u n
  | 0 | 1 | 2 => by decide
  | k + 3 => by
    have := u_double_le k; have h4 : u (k + 4) = u (k + 3) + u k := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at h4 ⊢; omega

private lemma u_mono : ∀ n : ℕ, u n ≤ u (n + 1)
  | 0 | 1 | 2 => by decide
  | k + 3 => by have h4 : u (k + 3 + 1) = u (k + 3) + u k := rfl; omega

private lemma u_four_six (m : ℕ) : 4 * u m ≤ u (m + 6) := by
  have := u_double_le m; have h2 := u_double_le (m + 3); simp only [Nat.add_assoc, Nat.reduceAdd] at h2; omega

private lemma u_six_twelve (m : ℕ) : u (m + 6) ≤ 12 * u m := by
  have := u_two_three m; have h1 := u_two_three (m + 1); have h2 := u_two_three (m + 2)
  have h4 : u (m + 4) = u (m + 3) + u m := rfl
  have h5 : u (m + 5) = u (m + 4) + u (m + 1) := rfl
  have h6 : u (m + 6) = u (m + 5) + u (m + 2) := rfl
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h4 h5 h6; omega

private def Q (n : ℕ) : ℤ := (u n : ℤ) * u (n + 2) - (u (n + 1) : ℤ) ^ 2

private lemma Q_rec6 (n : ℕ) : Q (n + 6) = Q n + Q (n + 2) - Q (n + 3) - Q (n + 4) := by
  simp only [Q, Nat.add_assoc, Nat.reduceAdd]
  have h4 := u4 n; have h5 := u4 (n + 1); have h6 := u4 (n + 2); have h7 := u4 (n + 3); have h8 := u4 (n + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h5 h6 h7 h8
  rw [h8, h7, h6, h5, h4]; ring

private lemma ab4 {x y : ℤ} : 4 * |x| ≤ y ↔ -y ≤ 4 * x ∧ 4 * x ≤ y := by
  rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma Q_bound : ∀ k : ℕ, 4 * |Q (k + 7)| ≤ (u (k + 7) : ℤ) := by
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k < 10
    · interval_cases k <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 10 := ⟨k - 10, by omega⟩
      have hm0 := ab4.1 (ih m (by omega)); have hm1 := ab4.1 (ih (m + 1) (by omega))
      have hm3 := ab4.1 (ih (m + 3) (by omega)); have hm5 := ab4.1 (ih (m + 5) (by omega))
      have hm6 := ab4.1 (ih (m + 6) (by omega))
      have hrec : Q (m + 17) = Q (m + 13) + 2 * Q (m + 12) - 2 * Q (m + 10) - Q (m + 8) + Q (m + 7) := by
        have r0 := Q_rec6 (m + 7); have r1 := Q_rec6 (m + 8); have r2 := Q_rec6 (m + 9); have r4 := Q_rec6 (m + 11)
        simp only [Nat.add_assoc, Nat.reduceAdd] at r0 r1 r2 r4; linarith
      have hmono := u_mono (m + 8)
      have a4 := u4 (m + 7); have a5 := u4 (m + 8); have a6 := u4 (m + 9); have a7 := u4 (m + 10)
      have a8 := u4 (m + 11); have a9 := u4 (m + 12); have a10 := u4 (m + 13)
      simp only [Nat.add_assoc, Nat.reduceAdd] at hm0 hm1 hm3 hm5 hm6 hmono a4 a5 a6 a7 a8 a9 a10 ⊢
      exact ab4.2 ⟨by omega, by omega⟩

private def D (n : ℕ) : ℤ := (b n : ℤ) * b (n + 2) - (b (n + 1) : ℤ) ^ 2

private lemma D_bounds (n : ℕ) : 0 ≤ D n ∧ D n < (b n : ℤ) := by
  by_cases hn : n < 8
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hq := ab4.1 (Q_bound m); have h4 := u_four_six (m + 1); have h12 := u_six_twelve (m + 1)
    have h5 := u4 (m + 1); have h8 := u4 (m + 4); have h9 := u4 (m + 5)
    have hd : D (m + 8) = Q (m + 7) + 3 * (u (m + 1) : ℤ) := by
      simp only [D, Q]; change ((u (m + 7) + 3 : ℕ) : ℤ) * (u (m + 9) + 3 : ℕ) - ((u (m + 8) + 3 : ℕ) : ℤ) ^ 2 = _
      simp only [Nat.add_assoc, Nat.reduceAdd] at h5 h8 h9 ⊢; push_cast; linear_combination 3 * h9 - 3 * h8 + 3 * h5
    have hb : (b (m + 8) : ℤ) = u (m + 7) + 3 := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at hq h4 h12 hd hb; omega

private lemma a_eq_b (n : ℕ) : OMA.S_oeis_a048590.a n = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => rfl
    | k + 2 =>
      have bpos : ∀ j, 0 < b j := fun | 0 => by decide | j + 1 => by change 0 < u j + 3; omega
      have hb0 : (0 : ℚ) < b k := Nat.cast_pos.2 (bpos k)
      have ⟨hd0, hd1⟩ := D_bounds k
      have hd0q : (0 : ℚ) ≤ (b k : ℚ) * b (k + 2) - (b (k + 1) : ℚ) ^ 2 := by exact_mod_cast hd0
      have hd1q : (b k : ℚ) * b (k + 2) - (b (k + 1) : ℚ) ^ 2 < b k := by exact_mod_cast hd1
      have hceil : ⌈(b (k + 1) : ℚ) ^ 2 / b k⌉₊ = b (k + 2) := by
        rw [Nat.ceil_eq_iff (bpos (k + 2)).ne']
        exact ⟨by rw [lt_div_iff₀ hb0, Nat.cast_sub (bpos (k + 2)), Nat.cast_one]; linarith, by rw [div_le_iff₀ hb0]; linarith⟩
      change ⌈(OMA.S_oeis_a048590.a (k + 1) : ℚ) ^ 2 / OMA.S_oeis_a048590.a k⌉₊ = b (k + 2)
      rw [ih (k + 1) (by omega), ih k (by omega), hceil]

end OMA.P_oeis_a048590

open OMA.P_oeis_a048590 in
theorem OMA.solution : type_of% @OMA.S_oeis_a048590.main := by
  intro n hn; obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rw [show k + 6 - 1 = k + 5 by omega, show k + 6 - 2 = k + 4 by omega,
    show k + 6 - 4 = k + 2 by omega, show k + 6 - 5 = k + 1 by omega]
  simp only [a_eq_b]
  have hu4 : u (k + 4) = u (k + 3) + u k := rfl
  have hu5 : u (k + 5) = u (k + 4) + u (k + 1) := rfl
  change ((u (k + 5) + 3 : ℕ) : ℤ) =
    2 * (u (k + 4) + 3 : ℕ) - (u (k + 3) + 3 : ℕ) + (u (k + 1) + 3 : ℕ) - (u k + 3 : ℕ)
  omega
