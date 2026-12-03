import OMAStatements.S_mo_474708
import Mathlib

/-!
Complete the square in the exponent: the integrand is a constant times a translated Gaussian
`exp (-c * (y - μ) ^ 2)` with `c = (a + b) / (4 a b)`. Translation invariance and the Gaussian
integral give `sqrt (π / c)`, and the constants combine into `1 / sqrt (4 π (a + b))`.
The second claim follows from the first since the kernel is even.
-/

theorem OMA.solution : type_of% @OMA.S_mo_474708.main := by
  have key : ∀ (a b x z : ℝ), 0 < a → 0 < b →
      ∫ y : ℝ, OMA.S_mo_474708.heatKernel a (x - y) * OMA.S_mo_474708.heatKernel b (y - z) =
        OMA.S_mo_474708.heatKernel (a + b) (x - z) := by
    intro a b x z ha hb
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (a + b) / (4 * a * b) := ⟨_, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = (b * x + a * z) / (a + b) := ⟨_, rfl⟩
    have hcpos : 0 < c := by rw [hc]; positivity
    have hpt : ∀ y : ℝ,
        OMA.S_mo_474708.heatKernel a (x - y) * OMA.S_mo_474708.heatKernel b (y - z) =
        ((1 / Real.sqrt (4 * Real.pi * a)) * (1 / Real.sqrt (4 * Real.pi * b)) *
          Real.exp (-(x - z) ^ 2 / (4 * (a + b)))) * Real.exp (-c * (y - μ) ^ 2) := by
      intro y
      simp only [OMA.S_mo_474708.heatKernel]
      have e : -(x - y) ^ 2 / (4 * a) + -(y - z) ^ 2 / (4 * b) =
          -(x - z) ^ 2 / (4 * (a + b)) + -c * (y - μ) ^ 2 := by
        rw [hc, hμ]
        field_simp
        ring
      have he := congrArg Real.exp e
      rw [Real.exp_add, Real.exp_add] at he
      rw [mul_mul_mul_comm, he]
      ring
    have hs : ∫ y : ℝ, Real.exp (-c * (y - μ) ^ 2) = Real.sqrt (Real.pi / c) := by
      rw [← integral_gaussian c]
      exact MeasureTheory.integral_sub_right_eq_self (fun y => Real.exp (-c * y ^ 2)) μ
    have hsq : Real.sqrt (Real.pi / c) =
        Real.sqrt (4 * Real.pi * a) * Real.sqrt (4 * Real.pi * b) /
          Real.sqrt (4 * Real.pi * (a + b)) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_div (by positivity)]
      congr 1
      rw [hc]
      field_simp
    have h1 : 0 < Real.sqrt (4 * Real.pi * a) := Real.sqrt_pos.mpr (by positivity)
    have h2 : 0 < Real.sqrt (4 * Real.pi * b) := Real.sqrt_pos.mpr (by positivity)
    have h3 : 0 < Real.sqrt (4 * Real.pi * (a + b)) := Real.sqrt_pos.mpr (by positivity)
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul, hs, hsq]
    simp only [OMA.S_mo_474708.heatKernel]
    field_simp
  refine ⟨key, ?_⟩
  intro a b x z ha hb
  rw [← key a b x z ha hb]
  congr 1
  funext y
  congr 1
  simp only [OMA.S_mo_474708.heatKernel]
  rw [← neg_sub z y, neg_sq]
