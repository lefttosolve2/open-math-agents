import OMAStatements.S_mo_372406
import Mathlib

open OMA.S_mo_372406

theorem OMA.solution : type_of% @OMA.S_mo_372406.main := by
  let f : OMA.S_mo_372406.Circle → OMA.S_mo_372406.Circle := fun x => 2 • x
  have hcover : IsCoveringMap f :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).isCoveringMap
  refine ⟨f, hcover, ?_, ?_⟩
  · intro a b h
    have hab : |a - b| ≤ |(1 : ℝ)| / 2 := by norm_num; linarith
    have htwo : |2 * (a - b)| ≤ |(1 : ℝ)| / 2 := by
      rw [abs_mul]
      norm_num
      linarith
    simp only [f, dist_eq_norm, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 htwo,
      (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 hab, abs_mul]
    norm_num
  · intro x γ hγ hproj hclosed
    let lift : unitInterval → OMA.S_mo_372406.Circle :=
      fun t => γ 0 + (((t : ℝ) / 2 : ℝ) : OMA.S_mo_372406.Circle)
    have h_lift : Continuous lift := by
      exact continuous_const.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
        (continuous_subtype_val.div_const 2))
    have h0 : f (γ 0) = x := by simpa using hproj 0
    have h_lift_proj (t : unitInterval) : f (lift t) = x + ((t : ℝ) : OMA.S_mo_372406.Circle) := by
      dsimp [lift]
      change 2 • (γ 0 + (((t : ℝ) / 2 : ℝ) : OMA.S_mo_372406.Circle)) = _
      rw [nsmul_add, show (2 : ℕ) • γ 0 = x from h0, ← AddCircle.coe_nsmul]
      congr 2
      norm_num [nsmul_eq_mul]
      ring
    have hstart : γ 0 = lift 0 := by simp [lift]
    have heq := hcover.eq_of_comp_eq hγ h_lift (funext fun t => (hproj t).trans (h_lift_proj t).symm) 0 hstart
    have hend : γ 0 = γ 0 + (((1 : ℝ) / 2 : ℝ) : OMA.S_mo_372406.Circle) := by
      simpa [lift] using hclosed.trans (congrFun heq 1)
    have hz : (((1 : ℝ) / 2 : ℝ) : OMA.S_mo_372406.Circle) = 0 := by
      exact add_left_cancel (hend.symm.trans (add_zero (γ 0)).symm)
    have hn := AddCircle.norm_half_period_eq (1 : ℝ)
    norm_num [hz] at hn
