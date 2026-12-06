import OMAStatements.S_mse_5102549
import Mathlib

/-!
# Inscribed square on a centrally symmetric radial curve (MSE 5102549)

Applies the Intermediate Value Theorem to `g(t) = rho(t + π / 2) - rho(t)` on `[0, π / 2]`
using `g(π / 2) = -g(0)` to find `t` with equal radii at `t, t + π / 2, t + π, t + 3π / 2`,
yielding an inscribed square of squared side `2 * (rho t)^2 ≥ 2 * r^2`.
-/

theorem OMA.solution : type_of% @OMA.S_mse_5102549.main := by
  intro rho hcont hper r hr_pos hr_le
  let g : ℝ → ℝ := fun t => rho (t + Real.pi / 2) - rho t
  have hg_cont : Continuous g := (hcont.comp (continuous_id.add continuous_const)).sub hcont
  have hpi2 : 0 ≤ Real.pi / 2 := by positivity
  have hg_opp : g (Real.pi / 2) = -g 0 := by
    have h1 : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    dsimp [g]
    rw [h1, zero_add, show Real.pi = 0 + Real.pi by ring, hper 0]
    ring
  have hex : ∃ t ∈ Set.Icc 0 (Real.pi / 2), g t = 0 := by
    by_cases h0 : 0 ≤ g 0
    · have hle : g (Real.pi / 2) ≤ 0 := by linarith
      exact intermediate_value_Icc' hpi2 hg_cont.continuousOn ⟨hle, h0⟩
    · have hle : g 0 ≤ 0 := le_of_not_ge h0
      have hge : 0 ≤ g (Real.pi / 2) := by linarith
      exact intermediate_value_Icc hpi2 hg_cont.continuousOn ⟨hle, hge⟩
  obtain ⟨t, _, ht⟩ := hex
  have hrad1 : rho (t + Real.pi / 2) = rho t := sub_eq_zero.mp ht
  have hrad2 : rho (t + Real.pi) = rho t := hper t
  have hrad3 : rho (t + 3 * Real.pi / 2) = rho t := by
    rw [show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring, hper, hrad1]
  refine ⟨t, ?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_mse_5102549.point, OMA.S_mse_5102549.quarterTurn, hrad1,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext <;> ring
  · dsimp only [OMA.S_mse_5102549.point, OMA.S_mse_5102549.quarterTurn]
    rw [hrad1, hrad2, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext <;> ring
  · dsimp only [OMA.S_mse_5102549.point, OMA.S_mse_5102549.quarterTurn]
    rw [hrad2, hrad3, show t + 3 * Real.pi / 2 = (t + Real.pi / 2) + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ext <;> ring
  · simp only [OMA.S_mse_5102549.sqDist, OMA.S_mse_5102549.point, hrad1,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    have htrig : (rho t * Real.cos t - rho t * -Real.sin t) ^ 2 +
        (rho t * Real.sin t - rho t * Real.cos t) ^ 2 =
        2 * (rho t) ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [htrig, Real.sin_sq_add_cos_sq, mul_one]
    nlinarith [hr_le t]
