import OMAStatements.S_mo_130638

-- Credit: @Oceanswave
/-! Direct proof of `mo-130638`: proves the joint invariants `0 ≤ x_n`, `0 ≤ y_n`,
`ξ_n - ζ_n = 2^n x_n^2`, and `η_n - ζ_n = 2^n y_n^2` by induction, then telescopes `ξ_n`. -/

open OMA.S_mo_130638

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ
  have hinv : ∀ n : ℕ, 0 ≤ (agm β n).1 ∧ 0 ≤ (agm β n).2 ∧
      (magm β n).1 - (magm β n).2.2 = (2 : ℝ) ^ n * (agm β n).1 ^ 2 ∧
      (magm β n).2.1 - (magm β n).2.2 = (2 : ℝ) ^ n * (agm β n).2 ^ 2 := fun n => by
    induction n with
    | zero => dsimp only [agm, magm]; exact ⟨by linarith, by norm_num, by ring, by ring⟩
    | succ n ih =>
      rcases ih with ⟨hx, hy, hξ, hη⟩
      have hsq : Real.sqrt (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)) =
          (2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2) := by
        rw [hξ, hη, show (2 : ℝ) ^ n * (agm β n).1 ^ 2 * ((2 : ℝ) ^ n * (agm β n).2 ^ 2) =
          ((2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      dsimp only [agm, magm]
      refine ⟨by linarith, Real.sqrt_nonneg _, ?_, by rw [hsq, Real.sq_sqrt (mul_nonneg hx hy)]; ring⟩
      rw [hsq, show (magm β n).1 = (magm β n).2.2 + (2 : ℝ) ^ n * (agm β n).1 ^ 2 by linarith,
        show (magm β n).2.1 = (magm β n).2.2 + (2 : ℝ) ^ n * (agm β n).2 ^ 2 by linarith]; ring
  intro n
  induction n with
  | zero => simp [magm]
  | succ n ih =>
    rcases hinv n with ⟨_, _, hξ, hη⟩
    rw [Finset.sum_range_succ]; dsimp only [magm]
    linarith [show (2 : ℝ) ^ n * (((agm β n).1 ^ 2 - (agm β n).2 ^ 2) / 2) =
      ((2 : ℝ) ^ n * (agm β n).1 ^ 2 - (2 : ℝ) ^ n * (agm β n).2 ^ 2) / 2 by ring]
