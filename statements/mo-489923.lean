import Mathlib

/-!
# Analytic properties of periodic groups

Source: https://mathoverflow.net/questions/489923
Credit: @para1lel

The two questions concern infinite discrete groups. Periodicity in the first question means
a common finite exponent. For the second question we use the fixed-point characterization
of property (T) for finitely generated discrete groups: its failure is witnessed by an
affine isometric action on a real Hilbert space without a global fixed point.
-/

namespace OMA.S_mo_489923

/-- The orbit map of zero for some affine isometric Hilbert action is metrically proper. -/
def HasHaagerupProperty (G : Type) [Group G] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), ∀ R : ℝ, {g : G | ‖ρ g 0‖ ≤ R}.Finite

/-- An affine isometric Hilbert action witnessing the failure of the fixed-point property. -/
def HasFixedPointFreeAction (G : Type) [Group G] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)), ¬ ∃ x : E, ∀ g : G, ρ g x = x

theorem main :
    (∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧
      (∃ e : ℕ, 0 < e ∧ ∀ g : G, g ^ e = 1) ∧ HasHaagerupProperty G) ∧
    (∃ (G : Type) (_ : Group G) (p : ℕ), p.Prime ∧ Infinite G ∧
      (∀ H : Subgroup G, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = p) ∧
      HasFixedPointFreeAction G) := by
  sorry

end OMA.S_mo_489923

