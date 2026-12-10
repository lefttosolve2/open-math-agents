import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.ZMod.Basic

/-!
# Exact Maximum Stabilizer Rényi Entropy of Two Ququints

Formal statement for `physics/statements/two-ququint-maximal-stabilizer-entropy.lean`.
Problem: https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy
-/

open scoped BigOperators

namespace OMA.Physics.two_ququint_maximal_stabilizer_entropy

/-- Local five-level alphabet `F = ℤ / 5ℤ`. -/
abbrev F5 : Type := ZMod 5

/-- Fifth root of unity `ω = exp(2π i / 5)`. -/
noncomputable def omega5 : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)

/-- Modulo-five dot product `v · x ∈ {0, 1, 2, 3, 4}` for `v, x ∈ F²`. -/
def dotMod5 (v x : F5 × F5) : ℕ :=
  (v.1 * x.1 + v.2 * x.2).val

/-- Normalization condition `∑_{x ∈ F²} |ψ(x)|² = 1` for a two-ququint pure state. -/
def IsNormalizedTwoQuquintState (ψ : F5 × F5 → ℂ) : Prop :=
  (∑ x : F5 × F5, Complex.normSq (ψ x)) = 1

/-- Two-ququint stabilizer purity
`P(ψ) = (1 / 25) ∑_{u, v ∈ F²} |∑_{x ∈ F²} conj(ψ(x + u)) ω^{v · x} ψ(x)|⁴`. -/
noncomputable def twoQuquintStabilizerPurity (ψ : F5 × F5 → ℂ) : ℝ :=
  (1 / 25 : ℝ) *
    ∑ u : F5 × F5, ∑ v : F5 × F5,
      (Complex.normSq
        (∑ x : F5 × F5, star (ψ (x + u)) * (omega5 ^ dotMod5 v x) * ψ x)) ^ 2

/-- Every normalized pure state `ψ : (ℤ / 5ℤ)² → ℂ` satisfies `P(ψ) ≥ 49 / 625`
(equivalently, order-two stabilizer Rényi entropy `-log P(ψ) ≤ log(625 / 49)`). -/
theorem main :
    ∀ (ψ : F5 × F5 → ℂ), IsNormalizedTwoQuquintState ψ →
      (49 / 625 : ℝ) ≤ twoQuquintStabilizerPurity ψ := by
  sorry

end OMA.Physics.two_ququint_maximal_stabilizer_entropy
