import OMAStatements.S_mo_2897

theorem OMA.solution : type_of% @OMA.S_mo_2897.main := by
  let t : ℝ := (1 + Real.sqrt (1 / 3)) / 2
  have hs : (Real.sqrt (1 / 3)) ^ 2 = (1 / 3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsn : 0 ≤ Real.sqrt (1 / 3) := Real.sqrt_nonneg _
  have hst : Real.sqrt (1 / 3) ≤ 1 := by nlinarith [sq_nonneg (Real.sqrt (1 / 3) - 1)]
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hu : 0 ≤ (1 - t) / 2 := by dsimp [t]; linarith
  let a := Real.sqrt t
  let b := Real.sqrt ((1 - t) / 2)
  have ha : a ^ 2 = t := Real.sq_sqrt ht
  have hb : b ^ 2 = (1 - t) / 2 := Real.sq_sqrt hu
  have hprod : 4 * a ^ 2 * b ^ 2 = (1 / 3 : ℝ) := by
    rw [ha, hb]
    dsimp [t]
    nlinarith [hs]
  refine ⟨⟨a, 0⟩, ⟨b, b⟩, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [Complex.normSq_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] <;>
      first
      | nlinarith only [ha, hb]
      | linear_combination hprod
      | dsimp [t] at ha hb; nlinarith only [ha, hb, hs,
          congrArg (fun x : ℝ => x ^ 2) (show a ^ 2 - 2 * b ^ 2 = Real.sqrt (1 / 3) by
            linarith only [ha, hb])]
