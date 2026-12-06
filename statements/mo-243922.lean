import Mathlib
/-! # Nonzero restriction of the Schur multiplier
https://mathoverflow.net/questions/243922

A sufficient condition is that the elementary abelian subgroup is a proper retract.
We express nonvanishing in the inhomogeneous cocycle model with additive circle coefficients.
-/
namespace OMA.S_mo_243922
abbrev E (p : ℕ) := Multiplicative (ZMod p × ZMod p)
abbrev T := AddCircle (1 : ℝ)
def Cocycle {G : Type*} [Group G] (c : G → G → T) : Prop :=
  ∀ x y z, c x y + c (x*y) z = c y z + c x (y*z)
def Boundary {G : Type*} [Group G] (c : G → G → T) : Prop :=
  ∃ b : G → T, ∀ x y, c x y = b x + b y - b (x*y)
theorem main : ∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (i : E p →* G) (r : G →* E p), Function.LeftInverse r i → ¬ Function.Surjective i →
    ∃ c : G → G → T, Cocycle c ∧ ¬ Boundary (fun x y => c (i x) (i y)) := by sorry
end OMA.S_mo_243922
