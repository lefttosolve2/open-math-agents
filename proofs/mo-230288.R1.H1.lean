import OMAReductions.R_mo_230288_R1

/-! After pairing, the unsigned corrections are dominated by the summable
sequence `1/(j+1)^2`. Passing to logs turns the Thue–Morse signs into
multiplications by `±1`, which do not change the absolute convergence. -/

open OMA.S_mo_230288

theorem OMA.solution : OMA.R_mo_230288_R1.H1 := by
  let u (j : ℕ) : ℝ := 2 / ((4*((j:ℝ)+1)+1)*(4*((j:ℝ)+1)+2))
  have hu (j : ℕ) : 0 ≤ u j := by dsimp [u]; positivity
  have hlt (j : ℕ) : u j < 1 := by
    dsimp [u]
    rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg (j : ℝ)]
  have hs : Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)^2) := by
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    simpa [Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
  have hsu : Summable u := by
    apply Summable.of_nonneg_of_le hu _ hs
    intro j
    dsimp [u]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (j : ℝ)]
  have hl : Summable (fun j => Real.log (1 - u j)) := by
    simpa only [sub_eq_add_neg] using Real.summable_log_one_add_of_summable hsu.neg
  change Multipliable (fun j : ℕ => (1 - u j) ^ thueMorseSign (j+1))
  apply Real.multipliable_of_summable_log
  · intro j
    exact zpow_pos (sub_pos.mpr (hlt j)) _
  · apply hl.norm.of_norm_bounded
    intro j
    rw [Real.log_zpow]
    rcases (show thueMorseSign (j+1) = 1 ∨ thueMorseSign (j+1) = -1 from
      neg_one_pow_eq_or ℤ _) with h | h <;> simp [h]
