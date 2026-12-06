import OMAStatements.S_mo_130638

open scoped BigOperators
open OMA.S_mo_130638

private lemma agm_pos {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    0 < (agm β n).1 ∧ 0 < (agm β n).2 := by
  induction n with
  | zero =>
      dsimp [agm]
      exact ⟨by linarith, zero_lt_one⟩
  | succ n ih =>
      dsimp [agm]
      exact ⟨by linarith [ih.1, ih.2], Real.sqrt_pos.mpr (mul_pos ih.1 ih.2)⟩

private lemma magm_diff_eq {β : ℝ} (hβ : 1 < β) (n : ℕ) :
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
    (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  induction n with
  | zero =>
      simp [magm, agm]
  | succ n ih =>
      have hpos := agm_pos hβ n
      have hprod : ((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2) =
          (2 ^ n * (agm β n).1 * (agm β n).2) ^ 2 := by
        rw [ih.1, ih.2]
        ring
      have h1 := hpos.1
      have h2 := hpos.2
      have hsqrt : Real.sqrt
          (((magm β n).1 - (magm β n).2.2) * ((magm β n).2.1 - (magm β n).2.2)) =
          2 ^ n * (agm β n).1 * (agm β n).2 := by
        rw [hprod, Real.sqrt_sq (by positivity)]
      have hysq : (Real.sqrt ((agm β n).1 * (agm β n).2)) ^ 2 = (agm β n).1 * (agm β n).2 :=
        Real.sq_sqrt (mul_pos hpos.1 hpos.2).le
      dsimp [magm, agm]
      rw [hsqrt]
      constructor
      · rw [pow_succ]
        nlinarith [ih.1, ih.2]
      · rw [hysq, pow_succ]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  induction n with
  | zero =>
      simp [magm]
  | succ n ih =>
      have hdiff := magm_diff_eq hβ n
      rw [Finset.sum_range_succ]
      have hstep : (magm β (n + 1)).1 =
          (magm β n).1 - 2 ^ n * (((agm β n).1 ^ 2 - (agm β n).2 ^ 2) / 2) := by
        dsimp [magm]
        linarith [hdiff.1, hdiff.2]
      rw [hstep, ih]
      ring
