import OMAStatements.S_mo_439692
import Mathlib

/-!
Take `a = 0`, left vertex `p ↦ p(0)`, edge `f ↦ f(0)` and right vertex `p ↦ p(0) + p'(0)`; the
edge relation holds by construction. If the right vertex were evaluation at a point `r`, then
`X` would give `r = 1` and `X ^ 2` would give `0 = r ^ 2 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439692.main := by
  refine ⟨0, ⟨Polynomial.leval 0,
    Polynomial.leval 0 + (Polynomial.leval 0).comp Polynomial.derivative,
    Polynomial.leval 0, fun p => ?_⟩, fun p => rfl, ?_⟩
  · show Polynomial.leval 0 (Polynomial.derivative p) =
      (Polynomial.leval 0 p + Polynomial.leval 0 (Polynomial.derivative p)) -
        Polynomial.leval 0 p
    ring
  · rintro ⟨q, _, h⟩
    have h1 : Polynomial.eval 0 (Polynomial.X : Polynomial ℚ) +
        Polynomial.eval 0 (Polynomial.derivative (Polynomial.X : Polynomial ℚ)) =
        Polynomial.eval (q.eval 1) (Polynomial.X : Polynomial ℚ) := h Polynomial.X
    have hr : Polynomial.eval 1 q = 1 := by
      simp at h1
      linarith
    have h2 : Polynomial.eval 0 ((Polynomial.X : Polynomial ℚ) ^ 2) +
        Polynomial.eval 0 (Polynomial.derivative ((Polynomial.X : Polynomial ℚ) ^ 2)) =
        Polynomial.eval (q.eval 1) ((Polynomial.X : Polynomial ℚ) ^ 2) := h (Polynomial.X ^ 2)
    rw [hr] at h2
    simp at h2
