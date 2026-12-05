import OMAStatements.S_mo_448418

open Set OMA.S_mo_448418
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_448418.main := by
  intro f hf a c δ k n hδ hkc hca hkn hnc M u
  have hvar x y (hy : y ∈ Icc x (x + δ)) : |f x - f y| ≤ variation f x δ :=
    le_csSup (isCompact_Icc.bddAbove_image ((continuous_const.sub hf).abs.continuousOn))
      (mem_image_of_mem _ hy)
  have hstart (i : ℕ) :
      |f ((i : ℝ) * δ) - f 0| ≤ ∑ j ∈ Finset.range i, variation f ((j : ℝ) * δ) δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Finset.sum_range_succ]
      have h := hvar ((i : ℝ) * δ) (((i + 1 : ℕ) : ℝ) * δ) ⟨by
        push_cast
        linarith, by push_cast; ring_nf; exact le_rfl⟩
      rw [abs_sub_comm] at h
      exact (abs_sub_le _ _ _).trans (by linarith [ih, h])
  have hfM x (hx : x ∈ Icc 0 a) : |f x| ≤ M :=
    le_csSup (isCompact_Icc.bddAbove_image hf.abs.continuousOn) (mem_image_of_mem _ hx)
  have hfm : Continuous (fun x => f x - f 0) := hf.sub continuous_const
  have hsum : (∑ i ∈ Finset.Ico k n, ∫ x in u i..u (i+1), f x - f 0) =
      ∫ x in (k : ℝ) * δ..c, f x - f 0 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals_Ico hkn
      (fun i _ => hfm.intervalIntegrable _ _)]
    rw [show u k = (k : ℝ) * δ from min_eq_right hkc, show u n = c from min_eq_left hnc]
  rw [← hsum]
  calc
    _ ≤ ∑ i ∈ Finset.Ico k n, |∫ x in u i..u (i + 1), f x - f 0| := by
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : c ≤ (i : ℝ) * δ
      · have he : u (i + 1) = c := min_eq_left (hi.trans (by push_cast; linarith))
        rw [he, show u i = c from min_eq_left hi]
        simp
      · have hlow : u i = (i : ℝ) * δ := min_eq_right (le_of_not_ge hi)
        have hup : u i ≤ u (i + 1) := min_le_min_left _ (by push_cast; linarith)
        have hbound : ∀ x ∈ Set.uIoc (u i) (u (i + 1)),
            ‖f x - f 0‖ ≤ min (M + |f 0|)
              (∑ j ∈ Finset.range (i+1), variation f ((j : ℝ) * δ) δ) := by
          rw [uIoc_of_le hup]
          intro x hx
          have hleft : (i : ℝ) * δ ≤ x := hlow ▸ hx.1.le
          have hright : x ≤ (i : ℝ) * δ + δ := hx.2.trans (by
            dsimp [u]
            exact (min_le_right _ _).trans (by push_cast; linarith))
          rw [Real.norm_eq_abs]
          apply le_min
          · exact (abs_sub _ _).trans (add_le_add
              (hfM x ⟨le_trans (by positivity) hleft, hx.2.trans ((min_le_left _ _).trans hca)⟩) le_rfl)
          · rw [Finset.sum_range_succ]
            have h := hvar ((i : ℝ) * δ) x ⟨hleft, hright⟩
            rw [abs_sub_comm] at h
            exact (abs_sub_le _ ((i : ℝ) * δ |> f) _).trans (by linarith [hstart i])
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hup), mul_comm] using
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
