import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Lifting weakly null sequences to the bidual

Source: https://mathoverflow.net/questions/221485 (MathOverflow question 221485)
Credit: @deepqntm
-/

namespace OMA.S_mo_221485

open Filter Topology

abbrev Bidual (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  StrongDual 𝕜 (StrongDual 𝕜 X)

/-- The annihilator of the canonical image of `X` is the dual of the quotient
`X**/X`. Thus the hypothesis says that the cosets of `u n` are weakly null.
Every lift is obtained by adding a sequence in the canonical image of `X`. -/
theorem main :
    ∀ (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
      [NormedSpace 𝕜 X] [CompleteSpace X] (u : ℕ → Bidual 𝕜 X),
      (∀ φ : StrongDual 𝕜 (Bidual 𝕜 X),
        (∀ x : X, φ (NormedSpace.inclusionInDoubleDual 𝕜 X x) = 0) →
        Tendsto (fun n => φ (u n)) atTop (𝓝 0)) →
      ∃ x : ℕ → X, ∀ ψ : StrongDual 𝕜 (Bidual 𝕜 X),
        CauchySeq (fun n => ψ (u n + NormedSpace.inclusionInDoubleDual 𝕜 X (x n))) := by
  sorry

end OMA.S_mo_221485
