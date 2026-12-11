import OMAStatements.S_oeis_a048590
import Mathlib.Tactic

namespace OMA.P_oeis_a048590

private def u : ℕ → ℕ
  | 0 => 6
  | 1 => 8
  | 2 => 11
  | 3 => 15
  | n + 4 => u (n + 3) + u n

private def b : ℕ → ℕ
  | 0 => 8
  | n + 1 => u n + 3

private lemma um : ∀ n, u n ≤ u (n + 1)
  | 0 | 1 | 2 => by decide
  | _ + 3 => Nat.le_add_right _ _

private lemma u6 : ∀ n, 4 * u n ≤ u (n + 6) ∧ u (n + 6) ≤ 12 * u n
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => by
    have := u6 (n + 3); have := u6 n
    have : u (n + 4) = u (n + 3) + u n := rfl
    have : u (n + 10) = u (n + 9) + u (n + 6) := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

private def Q (n : ℕ) : ℤ := (u n : ℤ) * u (n + 2) - (u (n + 1) : ℤ) ^ 2

private lemma Q6 (n : ℕ) : Q (n + 6) = Q n + Q (n + 2) - Q (n + 3) - Q (n + 4) := by
  simp only [Q, u]; push_cast; ring

private lemma Qb : ∀ k, -(u (k + 7) : ℤ) ≤ 4 * Q (k + 7) ∧ 4 * Q (k + 7) ≤ u (k + 7) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
    | m + 10 =>
      have := ih m (by omega); have := ih (m + 1) (by omega)
      have := ih (m + 3) (by omega); have := ih (m + 5) (by omega)
      have := ih (m + 6) (by omega)
      have := Q6 (m + 7); have := Q6 (m + 8); have := Q6 (m + 9); have := Q6 (m + 11)
      have := um (m + 8)
      have hu : u (m + 17) = u (m + 13) + 2 * u (m + 12) + 2 * u (m + 10) + u (m + 9) + u (m + 7) := by
        simp only [u]; omega
      simp only [Nat.add_assoc, Nat.reduceAdd] at *
      omega

private def D (n : ℕ) : ℤ := (b n : ℤ) * b (n + 2) - (b (n + 1) : ℤ) ^ 2

private lemma Db : ∀ n, 0 ≤ D n ∧ D n < b n
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => by decide
  | m + 8 => by
    have := Qb m; have := u6 (m + 1)
    have : D (m + 8) = Q (m + 7) + 3 * u (m + 1) := by simp only [D, Q, b, u]; push_cast; ring
    have : (b (m + 8) : ℤ) = u (m + 7) + 3 := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

private lemma ab : ∀ n, OMA.S_oeis_a048590.a n = b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => rfl
    | k + 2 =>
      change ⌈(OMA.S_oeis_a048590.a (k + 1) : ℚ) ^ 2 / OMA.S_oeis_a048590.a k⌉₊ = b (k + 2)
      rw [ih k (by omega), ih (k + 1) (by omega)]
      have h0 : 0 < b k := by cases k <;> simp [b]
      have h2 : 0 < b (k + 2) := by simp [b]
      have h0q : (0 : ℚ) < b k := Nat.cast_pos.mpr h0
      rw [Nat.ceil_eq_iff h2.ne']
      have ⟨d0, d1⟩ := Db k
      have d0q : (0 : ℚ) ≤ (b k : ℚ) * b (k + 2) - (b (k + 1) : ℚ) ^ 2 := by exact_mod_cast d0
      have d1q : (b k : ℚ) * b (k + 2) - (b (k + 1) : ℚ) ^ 2 < b k := by exact_mod_cast d1
      exact ⟨by rw [lt_div_iff₀ h0q, Nat.cast_sub h2, Nat.cast_one]; linarith,
        by rw [div_le_iff₀ h0q]; linarith⟩

end OMA.P_oeis_a048590

theorem OMA.solution : type_of% @OMA.S_oeis_a048590.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  simp only [show k + 6 - 1 = k + 5 by omega,
    show k + 6 - 2 = k + 4 by omega, show k + 6 - 4 = k + 2 by omega,
    show k + 6 - 5 = k + 1 by omega, OMA.P_oeis_a048590.ab, OMA.P_oeis_a048590.b,
    OMA.P_oeis_a048590.u]
  push_cast; ring
