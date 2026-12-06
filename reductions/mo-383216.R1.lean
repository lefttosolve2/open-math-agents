import OMAStatements.S_mo_383216

-- Reduction mo-383216.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_383216_R1

open OMA.S_mo_383216

def H1 : Prop := ∀ θ : ℝ, IsClosedDenseStarSubalg θ A_smooth

def H2 : Prop := ∀ θ : ℝ, IsClosedDenseStarSubalg θ A_hol

def H3 : Prop := ∀ θ : ℝ, IsClosedDenseStarSubalg θ A_alg

def H4 : Prop := ∀ θ : ℝ, (∀ a ∈ A_smooth, ∀ b ∈ A_smooth,
        delta1 (twistedMul θ a b) = twistedMul θ (delta1 a) b + twistedMul θ a (delta1 b) ∧
        delta2 (twistedMul θ a b) = twistedMul θ (delta2 a) b + twistedMul θ a (delta2 b)) ∧ (∀ a ∈ A_smooth,
        delta1 (twistedStar θ a) = twistedStar θ (delta1 a) ∧
        delta2 (twistedStar θ a) = twistedStar θ (delta2 a)) ∧ A_alg ⊂ A_hol ∧ A_hol ⊂ A_smooth ∧ (∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
          (Φ : (ℤ × ℤ → ℂ) → B),
        (∀ a b : ℤ × ℤ → ℂ, IsL1 a → IsL1 b → ‖Φ a - Φ b‖ ≤ l1Norm (a - b)) →
        ∀ S : Set (ℤ × ℤ → ℂ), IsL1Dense S →
        ∀ a : ℤ × ℤ → ℂ, IsL1 a → ∀ ε : ℝ, 0 < ε → ∃ s ∈ S, ‖Φ a - Φ s‖ < ε)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_383216.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_383216_R1
