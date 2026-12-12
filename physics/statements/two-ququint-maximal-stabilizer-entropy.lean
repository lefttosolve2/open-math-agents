import Mathlib

/-!
Formal statement of the physics problem two-ququint-maximal-stabilizer-entropy: Does P(ψ) ≥ 49/625 hold for every normalized pure state ψ (two ququints)?
https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* The state is `ψ : Fin 5 × Fin 5 → ℂ` (the ququint register is `F = Z_5`, so `F^2` is
  `Fin 5 × Fin 5`).
* `ω = exp(2πi/5)` is `Complex.exp (2 * π * I / 5)`.
* `v · x` is the dot product `v.1 * x.1 + v.2 * x.2` in `Z_5`, as `Fin 5` arithmetic.
* `P(ψ) = (1/25) ∑_{u,v ∈ F^2} |∑_{x ∈ F^2} conj(ψ(x+u)) ω^{v·x} ψ(x)|^4`.
* The question: `P(ψ) ≥ 49/625` for every normalized state `ψ` (`∑ x, |ψ x|^2 = 1`).
-/

namespace OMA.Physics.two_ququint_maximal_stabilizer_entropy

open scoped BigOperators

/-- The fifth root of unity `ω = exp(2πi/5)`. -/
noncomputable def ω : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

/-- Addition in `F^2 = (Z_5)^2`. -/
def add (x u : Fin 5 × Fin 5) : Fin 5 × Fin 5 := (x.1 + u.1, x.2 + u.2)

/-- The dot product `v · x` in `Z_5`. -/
def dot (v x : Fin 5 × Fin 5) : Fin 5 := v.1 * x.1 + v.2 * x.2

/-- The stabilizer purity `P(ψ) = (1/25) ∑_{u,v} |∑_x conj(ψ(x+u)) ω^{v·x} ψ(x)|^4`. -/
noncomputable def purity (ψ : Fin 5 × Fin 5 → ℂ) : ℝ :=
  (1 / 25) * ∑ u : Fin 5 × Fin 5, ∑ v : Fin 5 × Fin 5,
    Complex.normSq (∑ x : Fin 5 × Fin 5, starRingEnd ℂ (ψ (add x u)) *
      ω ^ (dot v x).val * ψ x) ^ 2

/-- The order-two stabilizer Rényi entropy `-log P(ψ)`. -/
noncomputable def stabilizerEntropy (ψ : Fin 5 × Fin 5 → ℂ) : ℝ := -Real.log (purity ψ)

/-- The question: `P(ψ) ≥ 49/625` for every normalized pure state `ψ`. -/
theorem main : (∀ ψ : Fin 5 × Fin 5 → ℂ, (∑ x, Complex.normSq (ψ x)) = 1 →
      49 / 625 ≤ purity ψ) ∨
    ¬ (∀ ψ : Fin 5 × Fin 5 → ℂ, (∑ x, Complex.normSq (ψ x)) = 1 → 49 / 625 ≤ purity ψ) := by
  sorry

end OMA.Physics.two_ququint_maximal_stabilizer_entropy
