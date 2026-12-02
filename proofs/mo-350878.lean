import OMAStatements.S_mo_350878
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have h1 := h ℂ (0 : ℂ →L[ℂ] ℂ)
  have hR : ∀ (z : ℂ) (v : ℂ), v ≠ 0 →
      ((0 : ℂ →L[ℂ] ℂ) + ContinuousLinearMap.adjoint (0 : ℂ →L[ℂ] ℂ)) v = z • v →
        0 ≤ z.re := by
    intro z v hv he
    simp only [map_zero, add_zero, ContinuousLinearMap.zero_apply, smul_eq_mul] at he
    rcases mul_eq_zero.1 he.symm with hz | hv'
    · rw [hz]
      simp
    · exact absurd hv' hv
  have hL := h1.2 hR 1 one_pos
  simp at hL
