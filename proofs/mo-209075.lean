import OMAStatements.S_mo_209075

namespace OMA.P_mo_209075
open OMA.S_mo_209075 Filter
open scoped Topology

theorem solution :
    let m : ℝ → ℝ := fun t => (Real.sin t - Real.cos t + Real.exp (-t))/2
    let q : ℝ → ℝ := fun t => (Real.sin t - Real.cos t)/2
    (∀ t, HasDerivAt m (Real.sin t - m t) t) ∧ m 0 = 0 ∧
    Function.Periodic q (2*Real.pi) ∧ q 0 ≠ q Real.pi ∧
    Tendsto (fun t => m t - q t) atTop (𝓝 0) := by
  dsimp only
  refine ⟨fun t => ?_, by simp, fun t => ?_, ?_, ?_⟩
  · have h1 := ((Real.hasDerivAt_sin t).sub (Real.hasDerivAt_cos t)).add
      (((hasDerivAt_id t).neg).exp)
    exact (h1.div_const 2).congr_deriv (by simp; ring)
  · dsimp only; rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  · simp; norm_num
  · have hfun : (fun t : ℝ => (Real.sin t - Real.cos t + Real.exp (-t)) / 2 -
        (Real.sin t - Real.cos t) / 2) = fun t : ℝ => Real.exp (-t) / 2 := by
      ext t; ring
    rw [hfun]
    have h0 : Tendsto (fun t : ℝ => Real.exp (-t) / 2) atTop (𝓝 (0 / 2)) :=
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const 2
    rwa [zero_div] at h0

end OMA.P_mo_209075

theorem OMA.solution : type_of% @OMA.S_mo_209075.main := OMA.P_mo_209075.solution
