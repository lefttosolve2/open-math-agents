import OMAStatements.S_mo_320767
import Mathlib

open OMA.S_mo_320767

theorem OMA.solution : type_of% @OMA.S_mo_320767.main := by
  let W : Weight := ContinuousLinearMap.id ℝ Input
  let P : Weight := (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let c : ℝ := 1/10
  let x : Input := (1,0)
  have hW : ‖W‖ = 1 := ContinuousLinearMap.norm_id
  have hx : ‖x‖ = 1 := by simp [x, Prod.norm_def]
  have hP : ‖P‖ = 1 := by
    apply le_antisymm
    · apply P.opNorm_le_bound zero_le_one
      intro z
      simp [P, Prod.norm_def]
    · have h := P.le_opNorm (0,1)
      simpa [P, Prod.norm_def] using h
  refine ⟨W, c • W, c • P, x, hW, hx, ?_, ?_, ?_, ?_⟩
  · simp [norm_smul, hW, c, Real.norm_eq_abs]
  · simp [norm_smul, hW, hP, c, Real.norm_eq_abs]
  · norm_num [symmetricError, W, x, c, relu, Prod.norm_def, Real.norm_eq_abs]
  · norm_num [symmetricError, W, P, x, c, relu, Prod.norm_def, Real.norm_eq_abs]
