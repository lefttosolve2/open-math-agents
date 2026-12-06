import OMAStatements.S_mo_327396
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_327396.main := by
  rintro c hc ⟨act, δ, h1, h2, h3⟩
  have hδ : ∀ v, δ v = (1 : ℂ) ⊗ₜ[ℂ] v := by
    intro v
    apply (TensorProduct.lid ℂ ℂ).injective
    rw [h2, TensorProduct.lid_tmul, one_smul]
  have := h3 1 1
  rw [hδ, TensorProduct.map_tmul, LinearMap.flip_apply, h1, LinearMap.id_apply] at this
  have hne : (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg (TensorProduct.lid ℂ ℂ) h0
    simp at this
  have h4 : (1 - c) • ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
    rw [sub_smul, one_smul, ← this, sub_self]
  rcases smul_eq_zero.mp h4 with h | h
  · exact hc (sub_eq_zero.mp h).symm
  · exact hne h
