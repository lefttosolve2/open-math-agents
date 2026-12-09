import OMAStatements.S_mo_455194

open OMA.S_mo_455194

lemma peano_rpow_cube (t : ℝ) : |t ^ 3| ^ (2 / 3 : ℝ) = t ^ 2 := by
  rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
  norm_num

lemma peano_g_cont : Continuous (fun u : ℝ => 1 + 3 * |u| ^ (2 / 3 : ℝ)) := by
  have : Continuous (fun u : ℝ => |u| ^ (2 / 3 : ℝ)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))
  fun_prop

lemma peano_zero_rpow : (0 : ℝ) ^ (2 / 3 : ℝ) = 0 := Real.zero_rpow (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_455194.main := by
  intro ι _ _ hcard
  obtain ⟨i0, i1, hne⟩ := Fintype.one_lt_card_iff.mp hcard
  refine ⟨fun p i => if i = i0 then 1 else 1 + 3 * |p i - p i0| ^ (2 / 3 : ℝ), ?_, ?_,
    fun t _ => t, fun t i => t + (if i = i0 then 0 else t ^ 3), ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases h : i = i0
    · simp [h]
      exact continuous_const
    · simp only [h, if_false]
      have hc : Continuous (fun p : ι → ℝ => p i - p i0) :=
        (continuous_apply i).sub (continuous_apply i0)
      exact peano_g_cont.comp hc
  · intro p i
    by_cases h : i = i0
    · simp [h]
    · simp only [h, if_false]
      positivity
  · rfl
  · funext i
    simp
  · intro t
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = i0
    · simp [h]
      exact hasDerivAt_id t
    · simp [h]
      exact hasDerivAt_id t
  · intro t
    rw [hasDerivAt_pi]
    intro i
    by_cases h : i = i0
    · simp only [h, if_true, add_zero]
      exact hasDerivAt_id t
    · simp only [h, ↓reduceIte, add_zero, add_sub_cancel_left]
      rw [peano_rpow_cube]
      have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using hasDerivAt_pow 3 t
      exact (hasDerivAt_id' t).add h3
  · intro h
    have := congrFun (congrFun h 1) i1
    simp [hne.symm] at this
