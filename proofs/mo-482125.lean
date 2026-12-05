import OMAStatements.S_mo_482125
import Mathlib

/-!
# Disproof of MO 482125

We disprove `OMA.S_mo_482125.main` at `c = 1` using `L θ = (1 + θ)⁻¹`. For every `θ ≥ 0`,
`1 + θ ≠ 0`, so `L` is differentiable with `deriv L θ = -1 / (1 + θ) ^ 2`, satisfies
`L 0 = 1` and `deriv L 0 = -1`, and solves `L θ ^ 2 - (2 + θ) * L θ - θ * deriv L θ + 1 = 0`.
-/

namespace OMA.P_mo_482125

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 zero_lt_one
  have hda : ∀ θ : ℝ, 0 ≤ θ →
      HasDerivAt (fun t : ℝ => (1 + t)⁻¹) (-1 / (1 + θ) ^ 2) θ := by
    intro θ hθ
    have hne : 1 + θ ≠ 0 := by linarith
    have hlin : HasDerivAt (fun t : ℝ => 1 + t) 1 θ := (hasDerivAt_id θ).const_add 1
    exact hlin.fun_inv hne
  refine ⟨fun θ => (1 + θ)⁻¹, ?_, by norm_num, ?_⟩
  · intro θ hθ
    have hne : 1 + θ ≠ 0 := by linarith
    have hd := hda θ hθ
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    rw [inv_pow]
    field_simp
    ring
  · have h0 := (hda 0 le_rfl).deriv
    norm_num at h0
    exact h0

end OMA.P_mo_482125

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := OMA.P_mo_482125.disproof_aux
