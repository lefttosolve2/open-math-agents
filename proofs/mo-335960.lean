import OMAStatements.S_mo_335960
import Mathlib

/-!
# Finite identity for the Ramanujan Machine continued fraction for `e` (MathOverflow 335960)

Proves `OMA.S_mo_335960.main` by induction on `n` (quantifying over all `x ≥ 2`),
verifying that `x' = n + 4 - (n + 2) / x ≥ 2` and reducing the recurrence step
to rational algebra via `alg_step`.
-/

private lemma alg_step (S F x m D : ℝ) (hx : x ≠ 0) (hF : F ≠ 0) (hm : m ≠ 0) (hD : D ≠ 0) :
    S + 1 / F * ((D + (x - 1)) / x) / (m * D / x) =
      (S + 1 / (m * F)) + 1 / (m * F) * (x - 1) / D := by
  field_simp [hx, hF, hm, hD]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    simp only [OMA.S_mo_335960.fraction, OMA.S_mo_335960.partialSum,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
    field_simp [hx0]
    ring
  | succ n ih =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    let x' : ℝ := (n : ℝ) + 4 - ((n : ℝ) + 2) / x
    have hx'_ge : 2 ≤ x' := by
      have hdiv : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      dsimp [x']
      linarith
    have hstep := ih x' hx'_ge
    have hfac1 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden2 : ((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ) ≠ 0 := by
      have hn : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast show 2 ≤ n + 2 by omega
      nlinarith
    have hsum : OMA.S_mo_335960.partialSum (n + 2) =
        OMA.S_mo_335960.partialSum (n + 1) + 1 / ((n + 2).factorial : ℝ) := by
      unfold OMA.S_mo_335960.partialSum
      rw [Finset.sum_range_succ]
    have hfac_rel : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hx'_num : x' - 1 = ((((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ)) + (x - 1)) / x := by
      dsimp [x']
      push_cast
      field_simp [hx0]
      ring
    have hx'_den : ((n + 1 : ℕ) : ℝ) * x' + 1 - ((n + 1 : ℕ) : ℝ) =
        ((n : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ)) / x := by
      dsimp [x']
      push_cast
      field_simp [hx0]
      ring
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    calc
      OMA.S_mo_335960.fraction (n + 1) x = OMA.S_mo_335960.fraction n x' := rfl
      _ = OMA.S_mo_335960.partialSum (n + 1) +
            1 / ((n + 1).factorial : ℝ) * (x' - 1) /
              (((n + 1 : ℕ) : ℝ) * x' + 1 - ((n + 1 : ℕ) : ℝ)) := hstep
      _ = OMA.S_mo_335960.partialSum (n + 2) +
            1 / ((n + 2).factorial : ℝ) * (x - 1) /
              (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ)) := by
            rw [hx'_num, hx'_den, hsum, hfac_rel]
            exact alg_step (OMA.S_mo_335960.partialSum (n + 1)) ((n + 1).factorial : ℝ) x
              ((n : ℝ) + 2) (((n + 2 : ℕ) : ℝ) * x + 1 - ((n + 2 : ℕ) : ℝ))
              hx0 hfac1 hn2 hden2
