import OMAStatements.S_mo_119182
import Mathlib

namespace OMA.P119182
open OMA.S_mo_119182

lemma a_pos (q : ℝ) (hq : 0 < q) : ∀ p, 0 < a q p := by
  intro p; induction p with
  | zero => simp [a]
  | succ p ih => simp only [a]; positivity

lemma b_pos (q : ℝ) (hq : 0 < q) : ∀ p, 0 < b q p := by
  intro p; induction p with
  | zero => simp only [b]; positivity
  | succ p ih => simp only [b]; have := a_pos q hq (p + 1); positivity

theorem X : ∀ (n : ℕ) (M N : ℕ → ℝ), 2 ≤ n →
  (N 0 = 1 + ((n : ℝ) - 1) / n * M (n - 1)) →
  (M 1 = 1 + ((n : ℝ) - 2) / n * M (n - 1) + (2 : ℝ) / n * N 0) →
  (∀ p : ℕ, 1 ≤ p → p ≤ n - 2 →
    N p = 1 + ((n : ℝ) - p - 1) / n * M (n - 1) + (p : ℝ) / n * N (p - 1)) →
  (∀ p : ℕ, 2 ≤ p → p ≤ n - 1 →
    M p = 1 + ((n : ℝ) - p - 1) / n * M (n - 1) +
      (2 : ℝ) / n * N (p - 1) + ((p : ℝ) - 1) / n * M (p - 1)) →
  M (n - 1) = (n : ℝ) * (1 + a n (n - 2) / b n (n - 2)) := by
  intro n M N hn h0 h1 hN hM
  have hq : (0 : ℝ) < n := by positivity
  have hq0 : (n : ℝ) ≠ 0 := hq.ne'
  set X := M (n - 1) with hX
  set W := X / n - 1 with hW
  have A : ∀ p, p ≤ n - 2 → X - N p = W * a n p := by
    intro p
    induction p with
    | zero =>
      intro _
      rw [h0]; simp only [a, hW]; field_simp; ring
    | succ p ih =>
      intro hp
      have e := ih (by omega)
      rw [hN (p + 1) (by omega) hp]
      simp only [Nat.add_sub_cancel] at *
      have hNp : N p = X - W * a n p := by linarith
      rw [hNp]
      simp only [a, hW]
      push_cast
      field_simp
      ring
  have B : ∀ k, k + 1 ≤ n - 1 → X - M (k + 1) = W * b n k - a n k := by
    intro k
    induction k with
    | zero =>
      intro _
      have e := A 0 (by omega)
      have hN0 : N 0 = X - W * a n 0 := by linarith
      simp only [zero_add]
      rw [h1, hN0]
      simp only [a, b, hW]
      field_simp
      ring
    | succ k ih =>
      intro hk
      have e1 := ih (by omega)
      have e2 := A (k + 1) (by omega)
      have hMk : M (k + 1) = X - W * b n k + a n k := by linarith
      have hNk : N (k + 1) = X - W * a n (k + 1) := by linarith
      rw [hM (k + 1 + 1) (by omega) hk]
      simp only [Nat.add_sub_cancel]
      rw [hMk, hNk]
      simp only [b, a, hW]
      push_cast
      field_simp
      ring
  have hfin := B (n - 2) (by omega)
  have e : n - 2 + 1 = n - 1 := by omega
  rw [e, sub_self] at hfin
  have hb := b_pos n hq (n - 2)
  have hW' : W = a n (n - 2) / b n (n - 2) := by
    field_simp; linarith
  have : X = n * (W + 1) := by rw [hW]; field_simp; ring
  rw [this, hW']
  ring

end OMA.P119182

theorem OMA.solution : type_of% @OMA.S_mo_119182.main := OMA.P119182.X
