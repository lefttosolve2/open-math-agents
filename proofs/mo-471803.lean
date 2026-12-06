import OMAStatements.S_mo_471803
import Mathlib

open OMA.S_mo_471803

theorem OMA.solution : type_of% @OMA.S_mo_471803.main := by
  refine ⟨fun x : ℝ => 1 + |x|, ?_, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub]
      using abs_abs_sub_abs_le_abs_sub x y
  · intro x
    exact le_add_of_nonneg_right (abs_nonneg x)
  · rintro ⟨m, p, hm, hp, h⟩
    have hne (x : ℝ) : m x * p x ≠ 0 := by
      intro hz
      have hx := h x
      rw [hz, zero_mul] at hx
      norm_num at hx
    have hsq : (fun x : ℝ => (1 + |x|) ^ 2) = (fun x => 2 / (m x * p x)) := by
      funext x
      apply (eq_div_iff (hne x)).2
      calc
        (1 + |x|) ^ 2 * (m x * p x) = m x * p x * (1 + |x|) ^ 2 :=
          mul_comm _ _
        _ = 2 := h x
    have hconst (c : ℝ) : DifferentiableAt ℝ (fun _ : ℝ => c) 0 :=
      differentiableAt_const c
    have hprod : DifferentiableAt ℝ (fun x => m x * p x) 0 :=
      ((hm.differentiable (by simp)) 0).mul ((hp.differentiable (by simp)) 0)
    have hdiff : DifferentiableAt ℝ (fun x : ℝ => (1 + |x|) ^ 2) 0 := by
      rw [hsq]
      exact (hconst 2).div hprod (hne 0)
    have hsqrt :
        (fun x : ℝ => Real.sqrt ((1 + |x|) ^ 2)) = (fun x => 1 + |x|) := by
      funext x
      exact Real.sqrt_sq (by positivity)
    have hsigma : DifferentiableAt ℝ (fun x : ℝ => 1 + |x|) 0 := by
      rw [← hsqrt]
      exact hdiff.sqrt (by norm_num)
    have habs : DifferentiableAt ℝ (fun x : ℝ => 1 + |x| - 1) 0 :=
      hsigma.sub (hconst 1)
    apply not_differentiableAt_abs_zero
    simpa only [add_sub_cancel_left] using habs
