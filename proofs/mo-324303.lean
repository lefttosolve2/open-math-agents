import OMAStatements.S_mo_324303
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  intro E w
  have hw : ‖w‖ = 1/2 := by
    show ‖EuclideanSpace.single (0:Fin 4) (1/2:ℝ)‖ = 1/2
    rw [EuclideanSpace.norm_single]; norm_num
  refine ⟨fun y hy => ?_, fun y => (hasFDerivAt_id y).add_const w, ?_⟩
  · calc ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le _ _
      _ < 1 := by rw [hw]; linarith
  · rintro ⟨φ, h1, h2⟩
    have := (h1 0 (by simp)).symm.trans (h2 0 (by simp))
    have hw0 : w = 0 := by simpa using this.symm
    rw [hw0, norm_zero] at hw
    norm_num at hw
