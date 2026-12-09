import OMAReductions.R_mo_83550_R2_H1_R1

-- Step mo-83550.R2.H1.R1.H2: hypothesis H2 of reduction mo-83550.R2.H1.R1
-- Credit: @poyih (proof written by Claude Code, Anthropic)
-- H2 := ∀ N : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 0 < n → n ≤ N →   d ≤ |(n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ)|
--
-- Paper proof. For `n ≥ 1` the number `n / π = n · π⁻¹` is irrational (π is), so it is not an
-- integer and its distance to `round (n / π)` is positive. Induct on `N`: for `N = 0` any `d`
-- works (no `n` qualifies); for `N + 1` take the minimum of the old `d` and the distance at
-- `n = N + 1`.

/-- For `n ≥ 1`, `n / π` is not an integer, so it differs from its rounding. -/
private lemma natCast_div_pi_sub_round_ne_zero {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / Real.pi - (round ((n : ℝ) / Real.pi) : ℝ) ≠ 0 := by
  have hirr : Irrational ((n : ℝ) / Real.pi) := by
    rw [div_eq_mul_inv]
    exact irrational_pi.inv.natCast_mul hn.ne'
  exact sub_ne_zero.mpr (hirr.ne_int _)

theorem OMA.solution : OMA.R_mo_83550_R2_H1_R1.H2 := by
  intro N
  induction N with
  | zero => exact ⟨1, one_pos, fun n hn hle => absurd hn (by omega)⟩
  | succ N ih =>
    obtain ⟨d, hd, hdle⟩ := ih
    refine ⟨min d |((N + 1 : ℕ) : ℝ) / Real.pi - (round (((N + 1 : ℕ) : ℝ) / Real.pi) : ℝ)|,
      lt_min hd (abs_pos.mpr (natCast_div_pi_sub_round_ne_zero (by omega))), ?_⟩
    intro n hn hle
    rcases Nat.lt_or_ge n (N + 1) with h | h
    · exact (min_le_left _ _).trans (hdle n hn (by omega))
    · have hnN : n = N + 1 := by omega
      subst hnN
      exact min_le_right _ _
