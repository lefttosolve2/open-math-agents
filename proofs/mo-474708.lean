import OMAStatements.S_mo_474708
import Mathlib

open OMA.S_mo_474708

theorem OMA.solution : type_of% @OMA.S_mo_474708.main := by
  have key : ∀ (a b x z : ℝ), 0 < a → 0 < b →
      (∫ y : ℝ, heatKernel a (x - y) * heatKernel b (y - z)) =
        heatKernel (a + b) (x - z) := by
    intro a b x z ha hb
    have hab : 0 < a + b := add_pos ha hb
    let α : ℝ := (a + b) / (4 * a * b)
    let c : ℝ := (b * x + a * z) / (a + b)
    let d : ℝ := (x - z) ^ 2 / (4 * (a + b))
    have gaussian_shift (β u : ℝ) :
        (∫ y : ℝ, Real.exp (-β * (y - u) ^ 2)) =
          Real.sqrt (Real.pi / β) := by
      simpa [sub_eq_add_neg] using
        ((MeasureTheory.integral_add_right_eq_self
          (fun y : ℝ => Real.exp (-β * y ^ 2)) (-u)).trans
          (integral_gaussian β))
    have hexp (y : ℝ) :
        -(x - y) ^ 2 / (4 * a) + -(y - z) ^ 2 / (4 * b) =
          -d + -α * (y - c) ^ 2 := by
      dsimp [α, c, d]
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hab]
      ring
    have hpoint (y : ℝ) :
        heatKernel a (x - y) * heatKernel b (y - z) =
          ((1 / Real.sqrt (4 * Real.pi * a)) *
            (1 / Real.sqrt (4 * Real.pi * b)) * Real.exp (-d)) *
            Real.exp (-α * (y - c) ^ 2) := by
      unfold heatKernel
      calc
        _ = (1 / Real.sqrt (4 * Real.pi * a) *
            (1 / Real.sqrt (4 * Real.pi * b))) *
            (Real.exp (-(x - y) ^ 2 / (4 * a)) *
              Real.exp (-(y - z) ^ 2 / (4 * b))) := by ring
        _ = (1 / Real.sqrt (4 * Real.pi * a) *
            (1 / Real.sqrt (4 * Real.pi * b))) *
            Real.exp (-(x - y) ^ 2 / (4 * a) +
              -(y - z) ^ 2 / (4 * b)) := by rw [Real.exp_add]
        _ = (1 / Real.sqrt (4 * Real.pi * a) *
            (1 / Real.sqrt (4 * Real.pi * b))) *
            Real.exp (-d + -α * (y - c) ^ 2) := by rw [hexp y]
        _ = ((1 / Real.sqrt (4 * Real.pi * a)) *
            (1 / Real.sqrt (4 * Real.pi * b)) * Real.exp (-d)) *
            Real.exp (-α * (y - c) ^ 2) := by
          rw [Real.exp_add]
          ring
    simp_rw [hpoint]
    rw [MeasureTheory.integral_const_mul, gaussian_shift]
    have hA : 0 < 4 * Real.pi * a := by positivity
    have hB : 0 < 4 * Real.pi * b := by positivity
    have hC : 0 < 4 * Real.pi * (a + b) := by positivity
    have hsA : Real.sqrt (4 * Real.pi * a) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hA)
    have hsB : Real.sqrt (4 * Real.pi * b) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hB)
    have hsC : Real.sqrt (4 * Real.pi * (a + b)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hC)
    have hquot : Real.pi / α =
        (4 * Real.pi * a) * (4 * Real.pi * b) /
          (4 * Real.pi * (a + b)) := by
      dsimp [α]
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hab, Real.pi_ne_zero]
    have hd : -d = -(x - z) ^ 2 / (4 * (a + b)) := by
      dsimp [d]
      ring
    unfold heatKernel
    rw [hd, hquot]
    rw [Real.sqrt_div (mul_nonneg hA.le hB.le), Real.sqrt_mul hA.le]
    field_simp [hsA, hsB, hsC]
  refine ⟨key, ?_⟩
  intro a b x z ha hb
  have heven (t u : ℝ) : heatKernel t (-u) = heatKernel t u := by
    simp [heatKernel]
  have hzy (y : ℝ) : heatKernel b (z - y) = heatKernel b (y - z) := by
    rw [show z - y = -(y - z) by ring, heven]
  simp_rw [hzy]
  exact key a b x z ha hb
