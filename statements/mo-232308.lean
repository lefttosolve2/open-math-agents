import Mathlib

/-!
# Sums with the Legendre character over F_p and Greene's Gaussian hypergeometric function
Source: https://mathoverflow.net/questions/232308

The asker meets sums `∑_{t ∈ F_p^×} φ(t) φ(t-4) φ(A t^2 + B t + C)` (`φ` the quadratic
character) and compares them with the Gaussian hypergeometric function
`₂F₁(x) = p⁻¹ φ(-1) ∑_{y ∈ F_p^×} φ(y) φ(1-y) φ(1-x y)`.

Claim: whenever the quadratic `A t^2 + B t + C = A (t-r)(t-s)` splits over `F_p` with `r ≠ s`
and `r, s ∉ {0, 4}` (so the four branch points `0, 4, r, s` are distinct), the sum is
expressed exactly through one value of `₂F₁`:
`S = φ(A) · ( φ(r (s-4)) · φ(-1) · p · ₂F₁( s(4-r) / (r(4-s)) ) - 1 )`.
-/

namespace OMA.S_mo_232308

/-- Greene's Gaussian hypergeometric function `₂F₁(x)` over `F_p`, with the quadratic
character `φ`, normalised exactly as in the question. -/
noncomputable def gaussF (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℚ :=
  (1 / (p : ℚ)) * (quadraticChar (ZMod p) (-1) : ℚ) *
    ∑ y ∈ Finset.univ.erase (0 : ZMod p),
      (quadraticChar (ZMod p) y : ℚ) * (quadraticChar (ZMod p) (1 - y) : ℚ) *
        (quadraticChar (ZMod p) (1 - x * y) : ℚ)

theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (A B C r s : ZMod p), A ≠ 0 → r ≠ s →
    r ≠ 0 → r ≠ 4 → s ≠ 0 → s ≠ 4 → B = -(A * (r + s)) → C = A * r * s →
    ((∑ t ∈ Finset.univ.erase (0 : ZMod p),
        quadraticChar (ZMod p) t * quadraticChar (ZMod p) (t - 4) *
          quadraticChar (ZMod p) (A * t ^ 2 + B * t + C) : ℤ) : ℚ) =
      (quadraticChar (ZMod p) A : ℚ) *
        ((quadraticChar (ZMod p) (r * (s - 4)) : ℚ) * (quadraticChar (ZMod p) (-1) : ℚ) * p *
          gaussF p (s * (4 - r) / (r * (4 - s))) - 1) := by
  sorry

end OMA.S_mo_232308
