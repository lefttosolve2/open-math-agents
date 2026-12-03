import OMAStatements.S_mo_255268

namespace OMA.P_mo_255268

open OMA.S_mo_255268 Real MeasureTheory

theorem solution : (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) = 3*π/4 ∧
  ∀ C : ℝ, 2*π ≤ C^4 * (∫ t in (0 : ℝ)..(2 * π), (cos t)^4) → 8/3 ≤ C^4 := by
  have hint : (∫ t in (0 : ℝ)..(2 * π), (cos t) ^ 4) = 3 * π / 4 := by
    let F : ℝ → ℝ := fun t => 3 / 8 * t + 1 / 4 * sin (2 * t) + 1 / 32 * sin (4 * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt F ((cos t) ^ 4) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => 3 / 8 * t) (3 / 8) t :=
        ((hasDerivAt_id t).const_mul (3 / 8 : ℝ)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => 1 / 4 * sin (2 * t)) (1 / 2 * cos (2 * t)) t := by
        have ht2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t :=
          ((hasDerivAt_id t).const_mul (2 : ℝ)).congr_deriv (by ring)
        exact ((ht2.sin).const_mul (1 / 4 : ℝ)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun t : ℝ => 1 / 32 * sin (4 * t)) (1 / 8 * cos (4 * t)) t := by
        have ht4 : HasDerivAt (fun t : ℝ => 4 * t) 4 t :=
          ((hasDerivAt_id t).const_mul (4 : ℝ)).congr_deriv (by ring)
        exact ((ht4.sin).const_mul (1 / 32 : ℝ)).congr_deriv (by ring)
      refine ((h1.add h2).add h3).congr_deriv ?_
      have hc2 : cos (2 * t) = 2 * cos t ^ 2 - 1 := cos_two_mul t
      have hc4 : cos (4 * t) = 2 * cos (2 * t) ^ 2 - 1 := by
        have := cos_two_mul (2 * t)
        rwa [show 2 * (2 * t) = 4 * t by ring] at this
      rw [hc4, hc2]
      ring
    have hint_c : IntervalIntegrable (fun t : ℝ => (cos t) ^ 4) volume 0 (2 * π) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c]
    have hsin4 : sin (4 * (2 * π)) = 0 := by
      rw [show 4 * (2 * π) = (8 : ℕ) * π by ring]; exact sin_nat_mul_pi 8
    have hsin2 : sin (2 * (2 * π)) = 0 := by
      rw [show 2 * (2 * π) = (4 : ℕ) * π by ring]; exact sin_nat_mul_pi 4
    dsimp only [F]
    rw [hsin4, hsin2]
    simp
    ring
  refine ⟨hint, fun C hC => ?_⟩
  rw [hint] at hC
  have hpi : 0 < π := pi_pos
  nlinarith

end OMA.P_mo_255268

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := OMA.P_mo_255268.solution
