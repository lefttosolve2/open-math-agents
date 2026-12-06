import OMAStatements.S_mse_1778265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1778265.main := by
  refine ⟨fun x y hx hy h => ?_, fun x y z => by ring, ⟨by norm_num, fun x => ⟨by ring, by ring⟩⟩, fun x hx => ?_⟩
  · have hx' : 2 * x + 1 ≠ 0 := fun h' => hx (by linarith)
    have hy' : 2 * y + 1 ≠ 0 := fun h' => hy (by linarith)
    have hp : (2 * x + 1) * (2 * y + 1) = 0 := by linear_combination 2 * h
    exact mul_ne_zero hx' hy' hp
  · have hx' : 2 * x + 1 ≠ 0 := fun h' => hx (by linarith)
    have hm : -x / (2 * x + 1) * (2 * x + 1) = -x := div_mul_cancel₀ _ hx'
    refine ⟨-x / (2 * x + 1), fun h => ?_, by linear_combination hm, by linear_combination hm⟩
    rw [div_eq_iff hx'] at h
    linarith
