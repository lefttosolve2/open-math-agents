import OMAStatements.S_mo_224660
import Mathlib

/-!
Variation of constants. With `I t = ∫ s in 0..t, G s (A s (N s) + b s)`, the map
`t ↦ G t (X t - N t) - I t` has zero derivative under the ODE, hence is constant equal to `v`;
applying `F t` gives the formula. Conversely the formula gives `X - N = F (v + I)`, whose
derivative is computed by the product rule.
-/

theorem OMA.solution : type_of% @OMA.S_mo_224660.main := by
  intro n A F G b N X v hA hb hN hN0 hF hG hF0 hG0 hFG
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt
  have hφ : Continuous fun s => G s (A s (N s) + b s) := hGc.clm_apply ((hA.clm_apply hN).add hb)
  have hI : ∀ t, HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, G s (A s (N s) + b s))
      (G t (A t (N t) + b t)) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  constructor
  · rintro ⟨hX0, hX⟩
    have hD : ∀ t, HasDerivAt (fun s => G s (X s - N s) - ∫ u in (0 : ℝ)..s, G u (A u (N u) + b u))
        0 t := by
      intro t
      refine (((hG t).clm_apply (hX t)).sub (hI t)).congr_deriv ?_
      simp only [neg_apply, ContinuousLinearMap.comp_apply, map_sub, map_add]
      abel
    intro t
    have hc := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt) (fun t => (hD t).deriv)
      t 0
    rw [intervalIntegral.integral_same, hG0, hN0, hX0] at hc
    simp only [ContinuousLinearMap.id_apply, sub_zero] at hc
    have h2 : G t (X t - N t) = v + ∫ s in (0 : ℝ)..t, G s (A s (N s) + b s) := by
      rw [← hc]
      abel
    calc X t = N t + (X t - N t) := by abel
      _ = N t + F t (G t (X t - N t)) := by rw [hFG]
      _ = _ := by rw [h2]
  · intro hform
    refine ⟨?_, ?_⟩
    · rw [hform 0, hN0, intervalIntegral.integral_same, hF0]
      simp only [ContinuousLinearMap.id_apply, add_zero, zero_add]
    have key : (fun s => X s - N s) =
        fun s => F s (v + ∫ u in (0 : ℝ)..s, G u (A u (N u) + b u)) :=
      funext fun s => by rw [hform s, add_sub_cancel_left]
    intro t
    rw [key]
    refine ((hF t).clm_apply ((hI t).const_add v)).congr_deriv ?_
    have hx : F t (v + ∫ s in (0 : ℝ)..t, G s (A s (N s) + b s)) = X t - N t := by
      rw [hform t, add_sub_cancel_left]
    rw [ContinuousLinearMap.comp_apply, hx, hFG, map_sub]
    abel
