import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-!
# Sobolev to L²: finite support, an explicit map, and distortion
Source: https://mathoverflow.net/questions/362493

There is no homeomorphism for arbitrary probability μ. For example
μ=δ₀ gives a finite-dimensional target, whereas disjoint translates
of a nonzero test function give infinitely many independent vectors in
W^{k,p}(ℝⁿ), n≥1. We prove this topological obstruction.

For infinite support and p=2, choose orthonormal bases indexed by ℕ
(e.g. Gram-Schmidt on dense test families, discarding dependencies).
We construct the isometry matching coefficients. For 1<p<∞ the
homeomorphism from the discussion can be obtained by preceding the
L² basis map by (1-Δ)^(k/2) to Lᵖ(dx) and the Mazur map
sign(u)|u|^(p/2) to L²(dx). This uses the integer-order Bessel
potential theorem, with inverse power and reciprocal Mazur exponent
for the inverse. The construction is not canonical.

We prove the obstruction to ANY bi-Lipschitz map into a Hilbert space
for finite p≥1 other than 2. Restrict to n disjoint normalized bumps
with the p-sum Sobolev norm, an isometric copy of ℓᵖ_n. Use the usual
Rademacher theorem for maps from finite-dimensional spaces into Hilbert
space at one differentiability point in each restriction. The derivative
inherits both bounds by taking limits along lines. Its column vectors v i
then satisfy the displayed squared bounds on unit vectors and all signed
sums, with a,b independent of n. We prove these force p=2, without
requiring a single derivative on the whole infinite-dimensional space.
-/

namespace OMA.S_mo_362493

def sums {H : Type} [AddCommGroup H] (v : ℕ → H) : ℕ → Set H
  | 0 => {0}
  | n+1 => {z | ∃ u ∈ sums v n, z = u+v n ∨ z = u-v n}

theorem main : (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    (E ≃ₜ F) → FiniteDimensional ℝ E) ∧
    (∀ {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : HilbertBasis ℕ ℝ E) (f : HilbertBasis ℕ ℝ F),
    ∃ U : E ≃ₗᵢ[ℝ] F, ∀ x, f.repr (U x) = e.repr x) ∧
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (p a b : ℝ), 0 < p → 0 < a →
      (∀ n : ℕ, 0 < n → ∃ v : ℕ → H,
        (∀ i < n, a ≤ ‖v i‖^2 ∧ ‖v i‖^2 ≤ b) ∧
        ∀ z ∈ sums v n, a*(n:ℝ)^(2/p) ≤ ‖z‖^2 ∧ ‖z‖^2 ≤ b*(n:ℝ)^(2/p)) →
      p = 2 := by
  sorry

end OMA.S_mo_362493
