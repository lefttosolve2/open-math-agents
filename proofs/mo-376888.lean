import OMAStatements.S_mo_376888
import Mathlib

/-! Take `p x = |x|` and `c = 1`. It is `1`-Lipschitz, its derivative is `±1` off the null set
`{0}`, and `p⁻¹' {0} = {0}` is compact. The level set `p⁻¹' {1} = {-1, 1}` has two points, so
there is no inverse pair of maps between it and `{0}`: `f (g 1) = 1` and `f (g (-1)) = -1` would
both be values of `f` at `0`. -/

open OMA.S_mo_376888

theorem OMA.solution : type_of% @OMA.S_mo_376888.main := by
  refine ⟨fun x => |x|, ⟨1, ?_⟩, ?_, ?_, 1, zero_le_one, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_abs_sub_abs_le_abs_sub x y
  · filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with x hx
    rw [deriv_abs]
    rcases lt_or_gt_of_ne hx with h | h <;> simp [h]
  · have : (fun x : ℝ => |x|) ⁻¹' {0} = {0} := by ext x; simp
    rw [this]
    exact isCompact_singleton
  · rintro ⟨f, g, hf, hg, -, -, -, hfg⟩
    have h1 : (1 : ℝ) ∈ (fun x : ℝ => |x|) ⁻¹' {1} := by simp
    have h2 : (-1 : ℝ) ∈ (fun x : ℝ => |x|) ⁻¹' {1} := by simp
    have g1 : g 1 = 0 := by simpa using hg h1
    have g2 : g (-1) = 0 := by simpa using hg h2
    have e1 := hfg h1
    have e2 := hfg h2
    rw [g1] at e1
    rw [g2] at e2
    rw [e1] at e2
    norm_num at e2
