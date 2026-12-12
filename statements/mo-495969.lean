import Mathlib.Algebra.Order.Group.PosPart
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Real.Basic

/-!
# Degree-one spherical harmonics and the fractional ground state
Source: https://mathoverflow.net/questions/495969
Frank, Lenzmann & Silvestre, https://arxiv.org/abs/1302.2652,
Lemma 7.2 and Appendix C. Compare samuelmichelich's desk note.

Here is the simplicity argument without invoking simplicity as a
black box. Use real coefficients in the basis θᵢ=xᵢ/r. Each coefficient
lives in the same radial L² lattice X. Let T=exp(-t L₊,₁) for t>0.
By spectral calculus its fixed space is precisely the sector kernel.
Use the positivity improvement of Appendix C: a nonzero nonnegative
input becomes strictly positive almost everywhere, so its minimum
with any positive nonzero function is nonzero. We use exactly this
order property below. No lower bound on the bottom eigenvalue or
spectral gap is assumed.

Differentiating the ground state equation gives the fixed vector
g=-U', strictly positive by radial monotonicity. Pairing against g
is a strictly positive functional φ invariant by self-adjointness.
We prove that each of the N coefficient functions must be a scalar
multiple of g. Since ∂ᵢU=−g θᵢ the answer is the linear span of the
translations, not just the set of individual partial derivatives.
-/

namespace OMA.S_mo_495969

theorem main : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] [Lattice X]
    [IsOrderedAddMonoid X] (N : ℕ) (T : X →ₗ[ℝ] X) (φ : X →ₗ[ℝ] ℝ)
    (g : X), 0 < g → T g = g →
    (∀ x, 0 ≤ x → 0 ≤ T x) →
    (∀ x y, 0 < x → 0 < y → 0 < T x ⊓ y) →
    (∀ x, 0 < x → 0 < φ x) → (∀ x, φ (T x) = φ x) →
    ∀ v : Fin N → X, (∀ i, T (v i) = v i) ↔
      ∃ c : Fin N → ℝ, ∀ i, v i = c i • g := by
  sorry

end OMA.S_mo_495969
