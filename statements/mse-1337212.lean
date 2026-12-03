import Mathlib

/-!
# The span of finitely many orthonormal vectors is closed

If `e₁, …, eₙ` is an orthonormal family in a Hilbert space, then `M = span {e₁, …, eₙ}` is closed.
Formalized for any complex inner product space.

Source: https://math.stackexchange.com/questions/1337212
-/

namespace OMA.S_mse_1337212

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (n : ℕ) (e : Fin n → H), Orthonormal ℂ e →
    IsClosed ((Submodule.span ℂ (Set.range e) : Submodule ℂ H) : Set H) := by
  sorry

end OMA.S_mse_1337212
