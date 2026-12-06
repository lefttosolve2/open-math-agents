import OMAStatements.S_mo_469831
import Mathlib
open OMA.S_mo_469831
private def L : P →L[ℝ] P := ((ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
private def K : P →L[ℝ] P := ((ContinuousLinearMap.fst ℝ ℝ ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
theorem OMA.solution : type_of% @OMA.S_mo_469831.main := by
  refine ⟨⟨L, K, fun p => by ext <;> simp [L, K], fun p => by ext <;> simp [L, K]⟩, L.map_zero, fun n => ⟨L.contDiff, K.contDiff⟩, fun p q h t => ?_, fun p q h t => ?_, ⟨fun a p q h => ?_, fun x y => ⟨(y - x, 0), fun p h => ?_⟩⟩, ⟨fun a p q h => ?_, fun x y => ⟨(0, y - x), fun p h => ?_⟩⟩, (1, 1), ?_⟩
  rotate_right
  · simp only [Equiv.coe_fn_symm_mk, K.fderiv]
    norm_num [OMA.S_mo_469831.sq, K]
  all_goals simp [L] at h ⊢
  all_goals first | linarith | linear_combination (-t) * h | (right; linarith)
