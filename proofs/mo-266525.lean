import OMAStatements.S_mo_266525
import Mathlib

/-!
# Proof of MO 266525: Partial sums of the hydrogen-atom Gamma-ratio series

Using `Real.Gamma_add_one` on `n` and `n + 1/2` gives `4(n+1)^2 a(n+1) - a(n+1) = 4n^2 a(n)`.
For `n = 1`, `Γ(1) = 1` and `Γ(3/2) = √π / 2` yield `a 1 = 8 / (3π)`, and induction via
`Finset.sum_Icc_succ_top` proves `∑_{i=1}^n a(i) = 4n^2 a(n) - 8/π`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have hrec : ∀ n : ℕ, 1 ≤ n →
      4 * ((n : ℝ) + 1) ^ 2 * OMA.S_mo_266525.a (n + 1) =
        4 * (n : ℝ) ^ 2 * OMA.S_mo_266525.a n + OMA.S_mo_266525.a (n + 1) := by
    intro n hn
    dsimp [OMA.S_mo_266525.a]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : Real.Gamma ((n : ℝ) + 1) = (n : ℝ) * Real.Gamma (n : ℝ) :=
      Real.Gamma_add_one hn_pos.ne'
    have h2 : Real.Gamma (((n + 1 : ℕ) : ℝ) + 1 / 2) =
        ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
      have heq : (((n + 1 : ℕ) : ℝ) + 1 / 2) = ((n : ℝ) + 1 / 2) + 1 := by
        push_cast; ring
      rw [heq, Real.Gamma_add_one (by positivity)]
    have hg1 : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    push_cast
    rw [h1]
    have h2' : Real.Gamma ((n : ℝ) + 1 + 1 / 2) =
        ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using h2
    rw [h2']
    have hn1 : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hn2 : (n : ℝ) + 1 + 1 / 2 ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hrec, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    have ha1 : OMA.S_mo_266525.a 1 = 8 / (3 * Real.pi) := by
      dsimp [OMA.S_mo_266525.a]
      have hg32 : Real.Gamma ((1 : ℝ) + 1 / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
        have heq : (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 := by ring
        rw [heq, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      rw [Nat.cast_one, Real.Gamma_one, hg32]
      have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      rw [hsq]
      ring
    rw [ha1]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hr := hrec k hk
    push_cast
    linarith
