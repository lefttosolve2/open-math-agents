import OMAStatements.S_mo_255268
import Mathlib

/-!
Proof of mo-255268:
By the fundamental theorem of calculus applied to
`F(t) = (3 / 8) * t + (1 / 4) * sin (2 * t) + (1 / 32) * sin (4 * t)`,
the integral `∫ t in 0..(2 * π), (cos t)^4` equals `3 * π / 4`, from which
`2 * π ≤ C^4 * (3 * π / 4)` implies `8 / 3 ≤ C^4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have hint : (∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t) ^ 4) = 3 * Real.pi / 4 := by
    let F : ℝ → ℝ := fun t => (3 / 8) * t + (1 / 4) * Real.sin (2 * t) + (1 / 32) * Real.sin (4 * t)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F ((Real.cos t) ^ 4) t := by
      intro t _
      have hd1 : HasDerivAt (fun x : ℝ => (3 / 8 : ℝ) * x) (3 / 8) t := by
        simpa using (hasDerivAt_id t).const_mul (3 / 8 : ℝ)
      have hd2 : HasDerivAt (fun x : ℝ => (1 / 4 : ℝ) * Real.sin (2 * x))
          ((1 / 4 : ℝ) * (Real.cos (2 * t) * 2)) t := by
        have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * t)).comp t h2x).const_mul (1 / 4 : ℝ)
      have hd3 : HasDerivAt (fun x : ℝ => (1 / 32 : ℝ) * Real.sin (4 * x))
          ((1 / 32 : ℝ) * (Real.cos (4 * t) * 4)) t := by
        have h4x : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by
          simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
        exact ((Real.hasDerivAt_sin (4 * t)).comp t h4x).const_mul (1 / 32 : ℝ)
      have hsum := (hd1.add hd2).add hd3
      have h2t : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := Real.cos_two_mul t
      have h4t : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by
        rw [show (4 : ℝ) * t = 2 * (2 * t) by ring]
        exact Real.cos_two_mul (2 * t)
      have htrig :
          (3 / 8 : ℝ) + (1 / 4 : ℝ) * (Real.cos (2 * t) * 2) +
            (1 / 32 : ℝ) * (Real.cos (4 * t) * 4) = (Real.cos t) ^ 4 := by
        rw [h4t, h2t]
        ring
      exact hsum.congr_deriv htrig
    have hi : IntervalIntegrable (fun t : ℝ => (Real.cos t) ^ 4) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Real.continuous_cos.pow 4).intervalIntegrable 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    have h4pi : Real.sin (4 * Real.pi) = 0 := by
      rw [show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring]
      simp [Real.sin_two_mul]
    have h8pi : Real.sin (8 * Real.pi) = 0 := by
      rw [show (8 : ℝ) * Real.pi = 2 * (4 * Real.pi) by ring]
      simp [Real.sin_two_mul, h4pi]
    have hF2pi : F (2 * Real.pi) = 3 * Real.pi / 4 := by
      simp only [F]
      rw [show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring,
        show (4 : ℝ) * (2 * Real.pi) = 8 * Real.pi by ring, h4pi, h8pi]
      ring
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF2pi, hF0, sub_zero]
  refine ⟨hint, ?_⟩
  intro C hC
  rw [hint] at hC
  nlinarith [Real.pi_pos]
