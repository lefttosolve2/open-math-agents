import OMAStatements.S_mo_304404
import Mathlib.Tactic.Positivity

open Real Set MeasureTheory OMA.S_mo_304404

theorem OMA.solution : type_of% @OMA.S_mo_304404.main := by
  constructor
  · intro w f hw pos
    have sol (h : f 0 = 0) (k) : w k * (f k / w k) = f k := by
      by_cases z : k = 0
      · simp [z,hw,h]
      · exact mul_div_cancel₀ _ (pos k z).ne'
    refine ⟨⟨?_,fun h => ⟨_,sol h⟩⟩,?_⟩
    · rintro ⟨u,h⟩
      simpa [hw] using (h 0).symm
    · intro h u
      constructor
      · rintro ⟨z,e⟩
        funext k
        by_cases b : k = 0
        · simp [b,h,z]
        · exact mul_left_cancel₀ (pos k b).ne' ((e k).trans (sol h k).symm)
      · rintro rfl
        exact ⟨by simp [h],sol h⟩
  intro q r hr one
  let f := fun s : ℝ => s^(q-1)
  have value : (∫ s in r..1, f s) = model q r := by
    unfold f model
    split
    next h =>
      subst q
      simp only [zero_sub, Real.rpow_neg_one]
      rw [integral_inv_of_pos hr zero_lt_one,one_div,log_inv]
    next h =>
      rw [integral_rpow (Or.inr ⟨by intro e; exact h (by linarith),notMem_uIcc_of_lt hr zero_lt_one⟩),
        sub_add_cancel,one_rpow]
  have p (s) (hs : s ∈ Set.uIcc r 1) : 0 < s :=
    hr.trans_le ((uIcc_of_le one ▸ hs : s ∈ Icc r 1).1)
  have cf : ContinuousOn f (Set.uIcc r 1) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (p s hs).ne')
  have cg : ContinuousOn (fun s => f s * exp (-((r/s)^2))) (Set.uIcc r 1) :=
    cf.mul (continuous_exp.comp_continuousOn
      (((continuousOn_const.div continuousOn_id (fun s hs => (p s hs).ne')).pow 2).neg))
  dsimp only
  rw [← value, ← intervalIntegral.integral_const_mul]
  constructor
  · apply intervalIntegral.integral_mono_on one
      ((continuousOn_const.mul cf).intervalIntegrable) cg.intervalIntegrable
    intro s hs
    have h := hr.trans_le hs.1
    have le := (div_le_one h).mpr hs.1
    have nn := div_pos hr h
    change exp (-1)* f s ≤ _
    rw [mul_comm (exp (-1))]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (rpow_nonneg h.le _)
  · apply intervalIntegral.integral_mono_on one cg.intervalIntegrable cf.intervalIntegrable
    intro s hs
    exact mul_le_of_le_one_right (rpow_nonneg (hr.trans_le hs.1).le _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
