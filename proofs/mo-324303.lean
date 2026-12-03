import OMAStatements.S_mo_324303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  intro E w
  have hw : ‖w‖ = 1/2 := by
    show ‖EuclideanSpace.single (0 : Fin 4) (1/2 : ℝ)‖ = 1/2
    rw [EuclideanSpace.single, PiLp.norm_single]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    calc ‖y + w‖ ≤ ‖y‖ + ‖w‖ := norm_add_le _ _
      _ < 1 := by rw [hw]; linarith
  · intro y
    exact (hasFDerivAt_id y).add_const w
  · rintro ⟨φ, h1, h2⟩
    have a := h1 0 (by simp)
    have b := h2 0 (by simp)
    rw [a, zero_add] at b
    have : ‖w‖ = 0 := by rw [← b]; simp
    rw [hw] at this
    norm_num at this

