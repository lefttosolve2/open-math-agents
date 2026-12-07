import Mathlib

/-!
Formal statement of the physics problem two-ququint-maximal-stabilizer-entropy:
Exact maximum stabilizer Rényi entropy of two ququints.
https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy

Source statement (rpinho, 2026): let `F = ℤ/5ℤ` and `ω = exp(2πi/5)`. A pure state of two
five-level systems is a function `ψ : F² → ℂ` with `∑_x |ψ(x)|² = 1`. For `u, v ∈ F²`, the
two-particle Weyl operator `W_{u,v}` acts on the computational basis by
`W_{u,v}|x⟩ = ω^{v·x} |x+u⟩`, with the dot product and addition taken modulo five.

The stabilizer purity is

  `P(ψ) = (1/25) ∑_{u,v ∈ F²} |∑_{x ∈ F²} conj(ψ(x+u)) ω^{v·x} ψ(x)|^4`,

and the order-two stabilizer Rényi entropy is `-log P(ψ)`.

Question: does `P(ψ) ≥ 49/625` hold for every normalized pure state `ψ`? Equivalently, is
the order-two stabilizer Rényi entropy at most `log(625/49)`? A normalized state with
strictly smaller purity disproves the bound.

Everything is finite-dimensional, so the statement below is the explicit finite sum
formula. The statement is `Prop`-valued because the format check of a Lean physics
contribution refuses a proof placeholder; a proof or disproof of `main` settles the
question.
-/

namespace OMA.Physics.two_ququint_maximal_stabilizer_entropy

/-- The field `F = ℤ/5ℤ` of a single ququint. -/
abbrev F := ZMod 5

/-- The fifth root of unity `ω = exp(2πi/5)`. -/
noncomputable def omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

/-- The dot product `v · x` on `F²`, taken modulo five. -/
def dot (v x : F × F) : F := v.1 * x.1 + v.2 * x.2

/-- The matrix element `∑_x conj(ψ(x+u)) ω^{v·x} ψ(x)` of the two-particle Weyl operator
`W_{u,v}`. The power `ω^{v·x}` is written `ω ^ (v·x).val`; it is well defined because
`ω^5 = 1`. -/
noncomputable def weylME (ψ : F × F → ℂ) (u v : F × F) : ℂ :=
  ∑ x, star (ψ (x + u)) * omega ^ (dot v x).val * ψ x

/-- The stabilizer purity `P(ψ) = (1/25) ∑_{u,v} |∑_x conj(ψ(x+u)) ω^{v·x} ψ(x)|^4`, where
`|z|^4 = (normSq z)^2`. -/
noncomputable def P (ψ : F × F → ℂ) : ℝ :=
  (1 / 25 : ℝ) * ∑ u : F × F, ∑ v : F × F, (Complex.normSq (weylME ψ u v)) ^ 2

/-- Does `P(ψ) ≥ 49/625` hold for every normalized pure state `ψ : F² → ℂ`? -/
def main : Prop :=
  ∀ ψ : F × F → ℂ, (∑ x : F × F, Complex.normSq (ψ x)) = 1 → (49 / 625 : ℝ) ≤ P ψ

end OMA.Physics.two_ququint_maximal_stabilizer_entropy
