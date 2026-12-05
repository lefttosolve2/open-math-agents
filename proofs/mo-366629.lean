import OMAStatements.S_mo_366629

namespace OMA.P_mo_366629

open MeasureTheory

theorem solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, x u
  let G : ℝ → ℝ := fun s => s * F s - ∫ u in (0 : ℝ)..s, u * x u
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (x s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 s)
      (hx.stronglyMeasurableAtFilter _ _) hx.continuousAt
  have hux_cont : Continuous (fun u : ℝ => u * x u) := continuous_id.mul hx
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (F s) s := by
    intro s _
    have h1 : HasDerivAt (fun r : ℝ => r * F r) (1 * F s + s * x s) s :=
      (hasDerivAt_id s).mul (hF_deriv s)
    have h2 : HasDerivAt (fun r : ℝ => ∫ u in (0 : ℝ)..r, u * x u) (s * x s) s :=
      intervalIntegral.integral_hasDerivAt_right (hux_cont.intervalIntegrable 0 s)
        (hux_cont.stronglyMeasurableAtFilter _ _) hux_cont.continuousAt
    have h3 : HasDerivAt G (1 * F s + s * x s - s * x s) s := h1.fun_sub h2
    rwa [show 1 * F s + s * x s - s * x s = F s by ring] at h3
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s => (hF_deriv s).continuousAt
  have hint : (∫ s in (0 : ℝ)..t, F s) = G t - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hF_cont.intervalIntegrable 0 t)
  have hG0 : G 0 = 0 := by simp [G, F]
  rw [hint, hG0, sub_zero]
  dsimp only [G, F]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((hx.const_mul t).intervalIntegrable 0 t)
      (hux_cont.intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

end OMA.P_mo_366629

theorem OMA.solution : type_of% @OMA.S_mo_366629.main :=
  OMA.P_mo_366629.solution
