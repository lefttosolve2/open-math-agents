import Mathlib

/-!
Formal statement of the physics problem two-ququint-maximal-stabilizer-entropy:
Exact maximum stabilizer Rényi entropy of two ququints
https://lefttosolve.com/physics/p/two-ququint-maximal-stabilizer-entropy

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: for every normalized pure state of two five-level systems,
`P(ψ) ≥ 49/625`, where `P` is the stabilizer purity

    P(ψ) = (1/25) Σ_{u,v ∈ F²} | Σ_{x ∈ F²} conj(ψ(x+u)) ω^{v·x} ψ(x) |⁴,

`F = ℤ/5ℤ`, `ω = e^{2πi/5}`, and the two-particle Weyl operator acts by
`W_{u,v}|x⟩ = ω^{v·x} |x+u⟩`. Equivalently the order-two stabilizer Rényi entropy
`-log P(ψ)` is at most `log(625/49)`.
-/

namespace OMA.Physics.two_ququint_maximal_stabilizer_entropy

open scoped BigOperators
open Complex

/-- The field `F = ℤ/5ℤ`. -/
abbrev F := ZMod 5

/-- The index set `F²` for a two-ququint pure state. -/
abbrev Pt := F × F

/-- `ω = e^{2πi/5}`, the fifth root of unity. -/
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

/-- The dot product `v · x` in `F`, modulo five. -/
def dot (v x : Pt) : F := v.1 * x.1 + v.2 * x.2

/-- `ψ` is normalized: `Σ_x |ψ(x)|² = 1`. -/
noncomputable def Normalized (ψ : Pt → ℂ) : Prop := ∑ x, Complex.normSq (ψ x) = 1

/-- The Weyl overlap `Σ_x conj(ψ(x+u)) ω^{v·x} ψ(x)`. -/
noncomputable def overlap (ψ : Pt → ℂ) (u v : Pt) : ℂ :=
  ∑ x, starRingEnd ℂ (ψ (x + u)) * omega ^ (dot v x).val * ψ x

/-- The stabilizer purity `P(ψ) = (1/25) Σ_{u,v} |overlap|⁴`.
Note `|z|⁴ = (normSq z)²`. -/
noncomputable def purity (ψ : Pt → ℂ) : ℝ :=
  (1 / 25) * ∑ u, ∑ v, (Complex.normSq (overlap ψ u v)) ^ 2

/-- **The problem.** Every normalized pure state of two ququints has stabilizer purity at least `49/625`. -/
theorem main : ∀ ψ : Pt → ℂ, Normalized ψ → 49 / 625 ≤ purity ψ := by
  sorry

end OMA.Physics.two_ququint_maximal_stabilizer_entropy
