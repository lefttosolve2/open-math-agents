import OMAStatements.S_mo_250330
import Mathlib

/-!
Proof that the three explicit quadrics `Q₁, Q₂, Q₃` vanish on the twisted cubic
`[1, t, t^2, t^3]`, that the affine parametrization is injective, and that `Q₁, Q₂, Q₃`
are linearly independent over `ℂ`.
-/

open OMA.S_mo_250330

theorem OMA.solution : type_of% @OMA.S_mo_250330.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_⟩ <;> simp [Q₁, Q₂, Q₃] <;> ring
  · intro s t h
    simpa using congrArg (fun z : Fin 4 → ℂ => z 1) h
  · intro a b c h
    have h1 := h ![0, 1, 0, 0]
    have h2 := h ![1, 0, 0, 1]
    have h3 := h ![0, 0, 1, 0]
    simp [Q₁, Q₂, Q₃] at h1 h2 h3
    exact ⟨by first | exact h1 | exact neg_eq_zero.mp h1, h2,
      by first | exact h3 | exact neg_eq_zero.mp h3⟩
