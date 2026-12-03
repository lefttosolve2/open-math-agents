import OMAStatements.S_mo_441379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨a, ha, ⟨b1, b2⟩, c, h⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0, 0), (1, 0), (0, 1), (1, 1)} : Finset (ℕ × ℕ)) C
  have e0 := h (0, 0) (by simp)
  have e1 := h (1, 0) (by simp)
  have e2 := h (0, 1) (by simp)
  have e3 := h (1, 1) (by simp)
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, zero_add] at e0 e1 e2 e3
  refine ⟨b1, b2, a, ha, ?_, ?_, ?_⟩
  · rw [e0, add_comm b1 a, e1]
  · rw [e0, add_comm b2 a, e2]
  · rw [e0, add_comm b1 a, add_comm b2 a, e3]
