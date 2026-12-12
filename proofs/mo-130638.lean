import OMAStatements.S_mo_130638

open OMA.S_mo_130638

private lemma oma_agm_nonneg (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    0 ≤ (agm β n).1 ∧ 0 ≤ (agm β n).2 := by
  induction n with
  | zero =>
      change 0 ≤ β ∧ 0 ≤ (1 : ℝ)
      exact ⟨by linarith, by norm_num⟩
  | succ n ih =>
      change 0 ≤ ((agm β n).1 + (agm β n).2) / 2 ∧
        0 ≤ Real.sqrt ((agm β n).1 * (agm β n).2)
      exact ⟨by linarith [ih.1, ih.2], Real.sqrt_nonneg _⟩

private lemma oma_magm_agm (β : ℝ) (hβ : 1 < β) (n : ℕ) :
    (magm β n).1 - (magm β n).2.2 = (2 : ℝ) ^ n * (agm β n).1 ^ 2 ∧
      (magm β n).2.1 - (magm β n).2.2 = (2 : ℝ) ^ n * (agm β n).2 ^ 2 := by
  induction n with
  | zero =>
      norm_num [agm, magm]
  | succ n ih =>
      have hx : 0 ≤ (agm β n).1 := (oma_agm_nonneg β hβ n).1
      have hy : 0 ≤ (agm β n).2 := (oma_agm_nonneg β hβ n).2
      have hr :
          Real.sqrt (((magm β n).1 - (magm β n).2.2) *
            ((magm β n).2.1 - (magm β n).2.2)) =
            (2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2) := by
        rw [ih.1, ih.2]
        have hsq :
            (2 : ℝ) ^ n * (agm β n).1 ^ 2 *
                ((2 : ℝ) ^ n * (agm β n).2 ^ 2) =
              ((2 : ℝ) ^ n * ((agm β n).1 * (agm β n).2)) ^ 2 := by
          ring
        rw [hsq]
        exact Real.sqrt_sq
          (mul_nonneg (pow_nonneg (by norm_num) n) (mul_nonneg hx hy))
      simp only [magm, agm, hr, Real.sq_sqrt (mul_nonneg hx hy), pow_succ]
      constructor <;> nlinarith [ih.1, ih.2]

theorem OMA.solution : type_of% @OMA.S_mo_130638.main := by
  intro β hβ n
  induction n with
  | zero =>
      norm_num [magm]
  | succ n ih =>
      have h := oma_magm_agm β hβ n
      have hdiff :
          (magm β n).1 - (magm β n).2.1 =
            (2 : ℝ) ^ n * ((agm β n).1 ^ 2 - (agm β n).2 ^ 2) := by
        nlinarith [h.1, h.2]
      rw [Finset.sum_range_succ]
      simp only [magm]
      nlinarith [ih, hdiff]
