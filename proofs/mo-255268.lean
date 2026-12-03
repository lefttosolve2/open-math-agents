import OMAStatements.S_mo_255268

open Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  have hint : (∫ t in (0 : ℝ)..(2 * π), (cos t) ^ 4) = 3 * π / 4 := by
    let F : ℝ → ℝ := fun t => 3 * t / 8 + sin (2 * t) / 4 + sin (4 * t) / 32
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * π), HasDerivAt F ((cos t) ^ 4) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => 3 * x / 8) (3 / 8) t := by
        simpa using ((hasDerivAt_id t).const_mul (3 : ℝ)).div_const (8 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => sin (2 * x) / 4) (cos (2 * t) * 2 / 4) t := by
        have h2a : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        exact ((Real.hasDerivAt_sin (2 * t)).comp t h2a).div_const 4
      have h3 : HasDerivAt (fun x : ℝ => sin (4 * x) / 32) (cos (4 * t) * 4 / 32) t := by
        have h3a : HasDerivAt (fun x : ℝ => 4 * x) 4 t := by
          simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
        exact ((Real.hasDerivAt_sin (4 * t)).comp t h3a).div_const 32
      have hsum : HasDerivAt F (3 / 8 + cos (2 * t) * 2 / 4 + cos (4 * t) * 4 / 32) t := (h1.add h2).add h3
      convert hsum using 1
      have hc2 : cos (2 * t) = 2 * cos t ^ 2 - 1 := Real.cos_two_mul t
      have hc4 : cos (4 * t) = 2 * cos (2 * t) ^ 2 - 1 := by
        have : (4 : ℝ) * t = 2 * (2 * t) := by ring
        rw [this, Real.cos_two_mul]
      rw [hc4, hc2]
      ring
    have hcont : IntervalIntegrable (fun t => (cos t) ^ 4) volume 0 (2 * π) :=
      (Real.continuous_cos.pow 4).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    dsimp [F]
    have hs1 : sin (2 * (2 * π)) = 0 := by
      rw [show (2 : ℝ) * (2 * π) = (4 : ℕ) * π by push_cast; ring, Real.sin_nat_mul_pi]
    have hs2 : sin (4 * (2 * π)) = 0 := by
      rw [show (4 : ℝ) * (2 * π) = (8 : ℕ) * π by push_cast; ring, Real.sin_nat_mul_pi]
    rw [hs1, hs2]
    simp
    ring
  refine ⟨hint, ?_⟩
  intro C hC
  rw [hint] at hC
  have hpi : 0 < π := Real.pi_pos
  nlinarith
