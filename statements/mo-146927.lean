import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Linarith

/-!
# Fractional integrals and a single graph operator for Sobolev spaces
Source: https://mathoverflow.net/questions/146927
Use the Bessel potential convention suggested at
https://mathoverflow.net/a/301966 and Stein, Singular Integrals and
Differentiability Properties of Functions, V.3, cited by the question.

For 1 < p < ∞ work in E = tempered distributions, with L the embedded
Lᵖ subspace. D are distributional partial derivatives. Use J(s) with
Fourier symbol (1+|ξ|²)^(s/2), so J(2) is identity minus Laplacian.
The symbol identities give the first four hypotheses. The analytic
inputs on Lᵖ are boundedness of Bessel potentials J(-s), s ≥ 0, and
the first-order multipliers J(-1)Dᵢ (Mihlin's multiplier theorem).
There is no assumption about higher Sobolev spaces or their graph norms.

We obtain the graph description and integral image for all positive real
orders. The induced operators are inverse bijections. For natural orders
we prove coincidence with membership of all weak derivatives through
that order in Lᵖ. At nonintegers this gives the requested extension by
Bessel potentials, which should be distinguished from the Slobodeckij
scale when p ≠ 2.
-/

open Set

namespace OMA.S_mo_146927

variable {E ι : Type} [AddCommGroup E] [Module ℂ E]

def Weak (L : Submodule ℂ E) (D : ι → E →ₗ[ℂ] E) : ℕ → E → Prop
  | 0, x => x ∈ L
  | k + 1, x => x ∈ L ∧ ∀ i, Weak L D k (D i x)

theorem main : ∀ {E ι : Type} [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (L : Submodule ℂ E) (D : ι → E →ₗ[ℂ] E) (J : ℝ → E →ₗ[ℂ] E),
    (∀ x, J 0 x = x) →
    (∀ s t x, J (s + t) x = J s (J t x)) →
    (∀ s i x, D i (J s x) = J s (D i x)) →
    (∀ x, J 2 x = x - ∑ i, D i (D i x)) →
    (∀ s : ℝ, 0 ≤ s → ∀ x ∈ L, J (-s) x ∈ L) →
    (∀ i, ∀ x ∈ L, J (-1) (D i x) ∈ L) →
    (∀ s : ℝ, 0 < s →
      J (-s) '' (L : Set E) = {x | x ∈ L ∧ J s x ∈ L} ∧
      BijOn (J s) {x | x ∈ L ∧ J s x ∈ L} (L : Set E) ∧
      InvOn (J (-s)) (J s) {x | x ∈ L ∧ J s x ∈ L} (L : Set E)) ∧
    (∀ k : ℕ, ∀ x, Weak L D k x ↔ x ∈ L ∧ J k x ∈ L) := by
  sorry

end OMA.S_mo_146927
