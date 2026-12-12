import OMAStatements.S_mo_383216

-- Reduction mo-383216.R1 of Dense subalgebra that is closed under unbounded derivation on noncommutative torus
-- Credit: @experimental-penguin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_383216_R1

open Complex
open OMA.S_mo_383216

/-- The three canonical subalgebras `A_θ^alg ⊂ A_θ^hol ⊂ A_θ^∞` of the noncommutative torus
are all `ℓ¹`-dense `*-`subalgebras closed under the canonical unbounded `*-`derivations
`δ₁` and `δ₂`. -/
def H1 : Prop :=
  ∀ θ : ℝ,
    IsClosedDenseStarSubalg θ A_smooth ∧
    IsClosedDenseStarSubalg θ A_hol ∧
    IsClosedDenseStarSubalg θ A_alg

/-- On the smooth subalgebra `A_θ^∞`, the derivations `δ₁` and `δ₂` satisfy the Leibniz rule
for the twisted product and commute with the twisted involution. -/
def H2 : Prop :=
  ∀ θ : ℝ,
    (∀ a ∈ A_smooth, ∀ b ∈ A_smooth,
      delta1 (twistedMul θ a b) = twistedMul θ (delta1 a) b + twistedMul θ a (delta1 b) ∧
      delta2 (twistedMul θ a b) = twistedMul θ (delta2 a) b + twistedMul θ a (delta2 b)) ∧
    (∀ a ∈ A_smooth,
      delta1 (twistedStar θ a) = twistedStar θ (delta1 a) ∧
      delta2 (twistedStar θ a) = twistedStar θ (delta2 a))

/-- The chain `A_θ^alg ⊊ A_θ^hol ⊊ A_θ^∞` is strict. -/
def H3 : Prop :=
  A_alg ⊂ A_hol ∧ A_hol ⊂ A_smooth

/-- Every `ℓ¹`-dense subalgebra remains dense under any contractive linear representation
into a normed space: for any 1-Lipschitz `Φ` and any `ℓ¹`-dense `S`, every `ℓ¹` element
can be approximated by elements of `S`. -/
def H4 : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
      (Φ : (ℤ × ℤ → ℂ) → B),
    (∀ a b : ℤ × ℤ → ℂ, IsL1 a → IsL1 b → ‖Φ a - Φ b‖ ≤ l1Norm (a - b)) →
    ∀ S : Set (ℤ × ℤ → ℂ), IsL1Dense S →
    ∀ a : ℤ × ℤ → ℂ, IsL1 a → ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, ‖Φ a - Φ s‖ < ε

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_383216.main := by
  intro h1 h2 h3 h4 θ
  exact ⟨(h1 θ).1, (h1 θ).2.1, (h1 θ).2.2, (h2 θ).1, (h2 θ).2, h3.1, h3.2, h4⟩

end OMA.R_mo_383216_R1
