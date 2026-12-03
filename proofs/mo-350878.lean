import OMAStatements.S_mo_350878
import Mathlib

namespace OMA.P_mo_350878

open scoped InnerProductSpace

/-- Counterexample: take `H = ℂ` and `G = 0`.
Then `G + G.adjoint = 0`, so every eigenvalue `z` satisfies `z = 0` and hence `0 ≤ z.re`,
making the right-hand side true. However, for `t = 1 > 0`,
`exp (-t • G) * exp (-t • G.adjoint) = exp 0 * exp 0 = 1`, which has operator norm `1`,
contradicting strict contractivity (`< 1`). -/
theorem disproof :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (G : H →L[ℂ] H),
      (∀ t : ℝ, 0 < t →
        ‖NormedSpace.exp ((-(t : ℂ)) • G) *
          NormedSpace.exp ((-(t : ℂ)) • G.adjoint)‖ < 1) ↔
      (∀ (z : ℂ) (v : H), v ≠ 0 → (G + G.adjoint) v = z • v → 0 ≤ z.re)) := by
  intro h
  have hiff := h ℂ (0 : ℂ →L[ℂ] ℂ)
  have hrhs : ∀ (z : ℂ) (v : ℂ), v ≠ 0 →
      ((0 : ℂ →L[ℂ] ℂ) + (0 : ℂ →L[ℂ] ℂ).adjoint) v = z • v → 0 ≤ z.re := by
    intro z v hv hzv
    simp only [map_zero, add_zero, ContinuousLinearMap.zero_apply, smul_eq_mul] at hzv
    have hz : z = 0 := (mul_eq_zero.mp hzv.symm).resolve_right hv
    simp [hz]
  have hlhs := hiff.mpr hrhs 1 one_pos
  simp only [map_zero, smul_zero, NormedSpace.exp_zero, mul_one] at hlhs
  have h1 : (1 : ℝ) ≤ ‖(1 : ℂ →L[ℂ] ℂ)‖ := by
    have := (1 : ℂ →L[ℂ] ℂ).le_opNorm (1 : ℂ)
    simpa using this
  linarith

end OMA.P_mo_350878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) :=
  OMA.P_mo_350878.disproof
