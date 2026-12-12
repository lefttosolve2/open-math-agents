import OMAStatements.S_mse_5102549

/-!
# mse-5102549: an inscribed square on a centrally symmetric radial curve

Let `g t = ρ (t + π/2) - ρ t`. By `π`-periodicity, `g (π/2) = -g 0`, so the intermediate value theorem
gives `t ∈ [0, π/2]` with `ρ (t + π/2) = ρ t`; periodicity then gives `ρ (t + π) = ρ (t + 3π/2) = ρ t`.
With one radius `ρ t` at the four angles `t + kπ/2`, each point is the quarter turn of the previous
one, and the squared side is `ρ(t)² ((cos t + sin t)² + (sin t - cos t)²) = 2 ρ(t)² ≥ 2 r²`.
-/

-- Problem: Math.SE 5102549 (inscribed square on a centrally symmetric radial curve)
-- Credit: @SulkBash

open OMA.S_mse_5102549 Real

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hperiod r hr hmin
  set g : ℝ → ℝ := fun t => rho (t + π / 2) - rho t with hgdef
  have hg : Continuous g := (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hg2 : g (π / 2) = - g 0 := by
    simp only [hgdef, zero_add]
    rw [show π / 2 + π / 2 = 0 + π by ring, hperiod]
    ring
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  obtain ⟨t, -, ht⟩ : ∃ t ∈ Set.Icc 0 (π / 2), g t = 0 := by
    rcases le_total (g 0) 0 with h | h
    · exact intermediate_value_Icc hpi hg.continuousOn ⟨h, by rw [hg2]; linarith⟩
    · exact intermediate_value_Icc' hpi hg.continuousOn ⟨by rw [hg2]; linarith, h⟩
  have h1 : rho (t + π / 2) = rho t := by
    simp only [hgdef] at ht
    linarith
  have h2 : rho (t + π) = rho t := hperiod t
  have h3 : rho (t + π / 2 + π) = rho t := by rw [hperiod, h1]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simp only [point, quarterTurn]
    rw [h1, cos_add_pi_div_two, sin_add_pi_div_two]
    ext <;> simp only <;> ring
  · simp only [point, quarterTurn]
    rw [h1, h2, cos_add_pi_div_two, sin_add_pi_div_two, cos_add_pi, sin_add_pi]
    ext <;> simp only <;> ring
  · simp only [point, quarterTurn]
    rw [show t + 3 * π / 2 = t + π / 2 + π by ring, h3, h2, cos_add_pi, sin_add_pi,
      cos_add_pi_div_two, sin_add_pi_div_two, cos_add_pi, sin_add_pi]
    ext <;> simp only <;> ring
  · simp only [sqDist, point]
    rw [h1, cos_add_pi_div_two, sin_add_pi_div_two]
    have hs := sin_sq_add_cos_sq t
    have hm := hmin t
    have e : (rho t * cos t - rho t * -sin t) ^ 2 + (rho t * sin t - rho t * cos t) ^ 2 =
        2 * rho t ^ 2 * (sin t ^ 2 + cos t ^ 2) := by ring
    rw [e, hs, mul_one]
    nlinarith
