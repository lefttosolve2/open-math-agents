import OMAStatements.S_mse_1734170
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1734170.main := by
  intro f hf h
  have h0 : f 0 = 0 := by
    have := h 0 0
    rw [add_zero] at this
    linarith
  let φ : ℝ →+ ℝ := { toFun := f, map_zero' := h0, map_add' := h }
  have hφ : Continuous φ := hf
  refine ⟨f 1, fun x => ?_⟩
  have := map_real_smul φ hφ x 1
  first
    | simpa [φ, mul_comm] using this
    | (simp [φ] at this; linarith)
