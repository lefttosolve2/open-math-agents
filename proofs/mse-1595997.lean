import OMAStatements.S_mse_1595997
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1595997.main := by
  intro h
  obtain ⟨x, y, hxy, he⟩ := h (1, 0)
  simp only [Prod.mk.injEq] at he
  obtain ⟨e1, e2⟩ := he
  have hs : 1 + x + y ≠ 0 := by
    intro h0
    apply hxy
    linarith
  rw [div_eq_iff hs] at e1 e2
  linarith
