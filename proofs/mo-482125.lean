import OMAStatements.S_mo_482125
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482125.main) := by
  intro h
  apply h 1 (by norm_num)
  let L : ℝ → ℝ := fun θ => (1 + θ)⁻¹
  have hhasDeriv : ∀ θ : ℝ, 0 ≤ θ → HasDerivAt L (-1 / (1 + θ) ^ 2) θ := by
    intro θ hθ
    have hne : 1 + θ ≠ 0 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 θ := (hasDerivAt_id θ).const_add 1
    exact h1.inv hne
  refine ⟨L, fun θ hθ => ?_, by norm_num [L], ?_⟩
  · have hd := hhasDeriv θ hθ
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hne : 1 + θ ≠ 0 := by linarith
    dsimp only [L]
    field_simp
    ring
  · have hd := hhasDeriv 0 (le_refl 0)
    rw [hd.deriv]
    norm_num
