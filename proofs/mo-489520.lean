import OMAStatements.S_mo_489520
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_489520.main := by
  refine ⟨fun F s z d hd n => ?_, ?_⟩
  · induction n with
    | zero => simp only [OMA.S_mo_489520.orbit, Finset.range_zero, Finset.prod_empty]; exact hasDerivAt_id' z
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_comm]
      exact (hd n).comp z ih
  · let a : Bool → ℂ := fun b => if b then 2 else -2
    let F : Bool → ℂ → ℂ := fun b z => if ‖z‖ < 1 then a b * z else 0
    have hF0 : ∀ b, F b 0 = 0 := fun b => by simp [F]
    have hFbig : ∀ b z, 1 ≤ ‖z‖ → F b z = 0 := fun b z h => by simp [F, not_lt.mpr h]
    have hFsmall : ∀ b z, ‖z‖ < 1 → ‖F b z‖ = 2 * ‖z‖ := by
      intro b z h
      simp only [F, if_pos h, norm_mul]
      cases b <;> simp [a]
    refine ⟨F, a, ?_, fun i => ⟨?_, hF0 i, ?_, ?_⟩, fun z s => ?_⟩
    · intro h
      have := congrFun h (1/2)
      simp only [F, a] at this
      norm_num at this
    · exact Measurable.ite (measurableSet_lt continuous_norm.measurable measurable_const)
        (measurable_const.mul measurable_id) measurable_const
    · have h1 : HasDerivAt (fun z : ℂ => a i * z) (a i) 0 := by
        simpa using (hasDerivAt_id (0:ℂ)).const_mul (a i)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with w hw
      simp only [F, Metric.mem_ball, dist_zero_right] at hw ⊢
      rw [if_pos hw]
    · cases i <;> simp [a]
    · have hz0 : ∀ k, OMA.S_mo_489520.orbit F s z k = 0 → ∀ m ≥ k, OMA.S_mo_489520.orbit F s z m = 0 := by
        intro k hk m hm
        induction m, hm using Nat.le_induction with
        | base => exact hk
        | succ m _ ih => simp only [OMA.S_mo_489520.orbit, ih, hF0]
      have claim : ∀ k, OMA.S_mo_489520.orbit F s z k = 0 ∨ 2 ^ k * ‖z‖ ≤ ‖OMA.S_mo_489520.orbit F s z k‖ := by
        intro k
        induction k with
        | zero => right; simp [OMA.S_mo_489520.orbit]
        | succ k ih =>
          simp only [OMA.S_mo_489520.orbit]
          rcases ih with h | h
          · left; rw [h, hF0]
          · by_cases hb : 1 ≤ ‖OMA.S_mo_489520.orbit F s z k‖
            · left; exact hFbig _ _ hb
            · right
              rw [hFsmall _ _ (not_le.mp hb), pow_succ]
              nlinarith
      by_cases hz : z = 0
      · refine ⟨0, fun n _ => hz0 0 (by simp [OMA.S_mo_489520.orbit, hz]) n (Nat.zero_le n)⟩
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
        obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (1 / ‖z‖) (by norm_num : (1:ℝ) < 2)
        refine ⟨K + 1, fun n hn => hz0 (K + 1) ?_ n hn⟩
        simp only [OMA.S_mo_489520.orbit]
        rcases claim K with h | h
        · rw [h, hF0]
        · apply hFbig
          rw [div_lt_iff₀ hzpos] at hK
          linarith
