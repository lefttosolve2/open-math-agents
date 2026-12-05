import OMAStatements.S_mo_335960

-- Credit: @Oceanswave

/-!
# Proof of the finite identity for the continued fraction for `e`

We prove `OMA.S_mo_335960.main` by induction on `n`, generalizing the tail parameter `x ≥ 2`.
At the inductive step, `y = n + 4 - (n + 2) / x` satisfies `2 ≤ y`, and the rational correction
term simplifies directly to `1 / (n + 2)!` plus the next correction term.
-/

open OMA.S_mo_335960

theorem OMA.solution : type_of% @OMA.S_mo_335960.main := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    simp [fraction, partialSum, Finset.sum_range_succ, Nat.factorial]
    field_simp [hx0]
    ring
  | succ n ih =>
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    set y : ℝ := (n : ℝ) + 4 - ((n : ℝ) + 2) / x
    have hy : 2 ≤ y := by
      have hdiv : ((n : ℝ) + 2) / x ≤ ((n : ℝ) + 2) / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hx
      dsimp [y]
      linarith
    rw [fraction, ih y hy]
    have hps : partialSum (n + 1 + 1) = partialSum (n + 1) + 1 / ((n + 2).factorial : ℝ) := by
      unfold partialSum
      rw [Finset.sum_range_succ]
    rw [hps, add_assoc]
    congr 1
    have hnum : y - 1 = (((n : ℝ) + 3) * x - ((n : ℝ) + 2)) / x := by
      dsimp [y]
      field_simp
      ring
    have hden : ((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ) =
        (((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1))) / x := by
      dsimp [y]
      push_cast
      field_simp
      ring
    have hquot :
        (y - 1) / (((n + 1 : ℕ) : ℝ) * y + 1 - ((n + 1 : ℕ) : ℝ)) =
          (((n : ℝ) + 3) * x - ((n : ℝ) + 2)) /
            (((n : ℝ) + 2) * (((n : ℝ) + 2) * x - ((n : ℝ) + 1))) := by
      rw [hnum, hden, div_div_div_cancel_right₀ hx0]
    rw [mul_div_assoc, hquot]
    have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    have hdx : ((n : ℝ) + 2) * x - ((n : ℝ) + 1) ≠ 0 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hdx' : ((n + 1 + 1 : ℕ) : ℝ) * x + 1 - ((n + 1 + 1 : ℕ) : ℝ) =
        ((n : ℝ) + 2) * x - ((n : ℝ) + 1) := by
      push_cast
      ring
    have hfac0 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn20 : ((n : ℝ) + 2) ≠ 0 := by positivity
    set D : ℝ := ((n : ℝ) + 2) * x - ((n : ℝ) + 1)
    have hD0 : D ≠ 0 := hdx
    rw [hdx', show n + 1 + 1 = n + 2 from rfl, hfac]
    change 1 / ((n + 1).factorial : ℝ) * ((((n : ℝ) + 3) * x - ((n : ℝ) + 2)) / (((n : ℝ) + 2) * D)) =
      1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) +
      1 / (((n : ℝ) + 2) * ((n + 1).factorial : ℝ)) * (x - 1) / D
    field_simp [hD0, hfac0, hn20]
    dsimp only [D]
    ring
