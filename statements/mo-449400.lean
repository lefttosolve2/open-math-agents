import Mathlib

/-!
# A necessary condition for the flow map of an autonomous ODE to be conservative
Source: https://mathoverflow.net/questions/449400

The asker takes a smooth vector field `F` on `R^n` whose ODE `y' = F(y)` has a global, jointly
smooth flow `y(t, x)`, and asks which conditions on `F` make each time-`t` map `x ↦ y(t, x)` a
conservative vector field. Here conservative means that it is a gradient field (equivalently, its
line integrals over closed curves vanish).

Claim formalized: if the flow map `y(t, ·)` is a gradient field for every `t ≥ 0`, then `F` itself
has a symmetric Jacobian at every point (so `F` is a closed, hence on `R^n` conservative, field).
So `F` being conservative is a necessary condition for conservativeness of the flow.
The flow is encoded by `Y` jointly `C^2` in `(t, x)`, with `Y 0 x = x` and `∂_t Y = F ∘ Y`.
-/

namespace OMA.S_mo_449400

theorem main : ∀ (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Y : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Y p.1 p.2) →
    (∀ x, Y 0 x = x) →
    (∀ t x, HasDerivAt (fun s => Y s x) (F (Y t x)) t) →
    (∀ t : ℝ, 0 ≤ t → ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ∀ x, HasGradientAt φ (Y t x) x) →
    ∀ x u v : EuclideanSpace ℝ (Fin n),
      inner ℝ (fderiv ℝ F x u) v = inner ℝ u (fderiv ℝ F x v) := by
  sorry

end OMA.S_mo_449400
