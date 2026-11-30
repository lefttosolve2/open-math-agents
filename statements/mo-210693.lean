import Mathlib

open scoped InnerProductSpace

/-!
# Small-step gradient play in diagonally strictly concave games

https://mathoverflow.net/questions/210693
https://ntrs.nasa.gov/citations/19650010164

Rosen describes projected gradient methods for concave games. In the
variational-inequality formulation, the weighted pseudogradient is strictly
antimonotone and the Nash profile satisfies the first-order inequalities.
On the compact convex strategy set, each sufficiently small positive constant
step makes the projected iterates eventually remain within any prescribed
distance of that profile.
-/

namespace OMA.S_mo_210693

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set E} {g : E → E} {e : E},
    IsCompact s → Convex ℝ s → Continuous g → e ∈ s →
    (∀ y ∈ s, ⟪y - e, g e⟫_ℝ ≤ 0) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ⟪x - y, g x - g y⟫_ℝ < 0) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ δ →
        ∀ x : ℕ → E, (∀ n, x n ∈ s) →
        (∀ n, ‖x n + γ • g (x n) - x (n + 1)‖ =
          ⨅ y : s, ‖x n + γ • g (x n) - (y : E)‖) →
        ∃ N : ℕ, ∀ n ≥ N, ‖x n - e‖ ≤ ε := by
  sorry

end OMA.S_mo_210693
