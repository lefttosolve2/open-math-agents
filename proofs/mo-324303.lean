import OMAStatements.S_mo_324303
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324303.main := by
  intro E w
  have hw : ‖w‖ = 1 / 2 := by
    show ‖(EuclideanSpace.single 0 (1/2 : ℝ) : EuclideanSpace ℝ (Fin 4))‖ = 1 / 2
    rw [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have h := norm_add_le y w
    linarith
  · intro y
    exact (hasFDerivAt_id y).add_const w
  · rintro ⟨φ, h1, h2⟩
    have h0 : ‖(0 : E)‖ < 1 / 4 := by
      rw [norm_zero]; norm_num
    have e1 := h1 0 h0
    have e2 := h2 0 h0
    rw [e1, zero_add] at e2
    rw [← e2, norm_zero] at hw
    norm_num at hw
