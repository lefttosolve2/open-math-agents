import OMAStatements.S_mo_319399

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_319399.main := by
  constructor
  · intro K f lam hI
    have split (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
        (∫ s in (0 : ℝ)..1, K s x * f s) + (∫ s in (1 : ℝ)..4, K s x * f s) =
          ∫ s in (0 : ℝ)..4, K s x * f s := by
      have h := hI x hx
      exact intervalIntegral.integral_add_adjacent_intervals
        (h.mono_set (by simp [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4), Icc_subset_Icc_iff]))
        (h.mono_set (by simp [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4),
          uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4), Icc_subset_Icc_iff]))
    constructor <;> intro h x hx <;> have h' := h x hx
    · rw [← split x hx] at h'
      linear_combination h'
    · rw [← split x hx]
      linear_combination h'
  · let g (x : ℝ) := ((x - 1) * (4 - x)) ^ 2
    let p (x : ℝ) := 2 * ((x - 1) * (4 - x)) * (5 - 2 * x)
    let f (x : ℝ) := if x ≤ 1 then 0 else p x
    have hp : ∀ x : ℝ, HasDerivAt g (p x) x := by
      intro x
      unfold g p
      convert (((hasDerivAt_id x).sub_const 1).mul
        ((hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_id x))).pow 2 using 1 <;> first | rfl | (norm_num <;> ring_nf <;> simp)
    have hg : Continuous p := by unfold p; fun_prop
    have hf : Continuous f := by
      apply continuous_if
      · intro x hx
        have hx' : x = 1 := by
          rw [show {x : ℝ | x ≤ 1} = Iic 1 from rfl, frontier_Iic] at hx
          exact hx
        simp [hx', p]
      · exact continuous_const.continuousOn
      · exact hg.continuousOn
    have hint : (∫ s in (0 : ℝ)..4, f s) = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 1) (hf.intervalIntegrable 1 4)]
      have h0 : (∫ s in (0 : ℝ)..1, f s) = ∫ _ : ℝ in (0 : ℝ)..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        simp [f, hx.2]
      have h1 : (∫ s in (1 : ℝ)..4, f s) = ∫ s in (1 : ℝ)..4, p s := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)] at hx
        by_cases he : x = 1
        · simp [he, f, p]
        · simp [f, not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm he))]
      rw [h0, h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hp x)
        (hg.intervalIntegrable 1 4)]
      norm_num [g]
    refine ⟨f, hf, by norm_num [f, p], ?_⟩
    intro lam x hx
    simp [show f x = 0 by exact if_pos hx.2.le, hint]
