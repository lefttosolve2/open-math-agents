import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.UnitaryGroup

open Polynomial

/-!
# Infinitesimal rigidity of SU(2) representations of Dehn fillings on the figure-eight knot

MathOverflow question 62389 (Julien Marché) considers a Dehn filling `M` of the figure-eight knot
with coprime integer parameters `(p, q)` and asks whether every non-central representation
`ρ : π₁(M) → SU(2)` is infinitesimally isolated, i.e., `H¹(M, Ad_ρ) = 0`, together with his
reduction for `|p / q| > √20` to checking that the polynomial
`Φ_{p,q}(X) = X^{2p} - X^{p+4q} + X^{p+2q} + 2 X^p + X^{p-2q} - X^{p-4q} + 1`
has only simple roots apart from `-1` when `p` is odd and `±i` when `4 ∣ p`. (For the longitudinal
filling `p = 0, q = ±1`, `H₁(M; ℤ) ≅ ℤ` carries a one-parameter circle of abelian representations,
whereas non-abelian representations are still covered.)
-/

namespace OMA.S_mo_62389

/-- The special unitary group `SU(2)`. -/
abbrev SU2 : Type :=
  Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Membership in the Lie algebra `𝔰𝔲(2)` of traceless skew-Hermitian `2 × 2` complex matrices. -/
def IsInLieSU2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  X.conjTranspose = -X ∧ X.trace = 0

/-- The adjoint action `Ad_U(X) = U X U⁻¹ = U X Uᴴ` of `SU(2)` on `𝔰𝔲(2)`. -/
def adjointAction (U : SU2) (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U.1 * X * U.1.conjTranspose

/-- A `1`-cocycle `ξ ∈ Z¹(G, Ad_ρ)` with values in `𝔰𝔲(2)` twisted by `Ad ∘ ρ`. -/
def IsOneCocycle {G : Type} [Group G] (ρ : G →* SU2)
    (ξ : G → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ g : G, IsInLieSU2 (ξ g)) ∧
  ∀ g h : G, ξ (g * h) = ξ g + adjointAction (ρ g) (ξ h)

/-- A `1`-coboundary `ξ ∈ B¹(G, Ad_ρ)` with values in `𝔰𝔲(2)` twisted by `Ad ∘ ρ`. -/
def IsOneCoboundary {G : Type} [Group G] (ρ : G →* SU2)
    (ξ : G → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∃ X : Matrix (Fin 2) (Fin 2) ℂ, IsInLieSU2 X ∧
    ∀ g : G, ξ g = adjointAction (ρ g) X - X

/-- Vanishing of the adjoint-twisted first cohomology `H¹(G, Ad_ρ) = 0`. -/
def HasZeroAdjointH1 {G : Type} [Group G] (ρ : G →* SU2) : Prop :=
  ∀ ξ : G → Matrix (Fin 2) (Fin 2) ℂ, IsOneCocycle ρ ξ → IsOneCoboundary ρ ξ

/-- A representation `ρ : G → SU(2)` is central if its image lies in the center of `SU(2)`. -/
def IsCentralRep {G : Type} [Group G] (ρ : G →* SU2) : Prop :=
  ∀ (g : G) (U : SU2), ρ g * U = U * ρ g

/-- A representation `ρ : G → SU(2)` is abelian if its image is commutative. -/
def IsAbelianRep {G : Type} [Group G] (ρ : G →* SU2) : Prop :=
  ∀ g h : G, ρ g * ρ h = ρ h * ρ g

/-- First Wirtinger meridian generator `a` of the figure-eight knot group. -/
def meridian : FreeGroup (Fin 2) :=
  FreeGroup.of 0

/-- Second Wirtinger meridian generator `b` of the figure-eight knot group. -/
def secondGen : FreeGroup (Fin 2) :=
  FreeGroup.of 1

/-- The conjugating word `W = b⁻¹ a b a⁻¹` in the presentation `⟨a, b | a W = W b⟩` of the
figure-eight knot group. -/
def figureEightWord : FreeGroup (Fin 2) :=
  secondGen⁻¹ * meridian * secondGen * meridian⁻¹

/-- The figure-eight knot group relator `a W (W b)⁻¹` (equivalently `a W = W b`). -/
def figureEightKnotRel : FreeGroup (Fin 2) :=
  meridian * figureEightWord * (figureEightWord * secondGen)⁻¹

/-- The canonical null-homologous peripheral longitude `λ = b⁻¹ a b a⁻² b a b⁻¹` of the
figure-eight knot, commuting with `meridian`. -/
def canonicalLongitude : FreeGroup (Fin 2) :=
  secondGen⁻¹ * meridian * secondGen * (meridian⁻¹) ^ (2 : ℕ) *
    secondGen * meridian * secondGen⁻¹

/-- Fundamental group `π₁(M_{p/q}) = ⟨a, b | a W = W b, a^p λ^q = 1⟩` of the Dehn filling of the
figure-eight knot with coprime slope parameters `(p, q)`. -/
abbrev FigureEightFillingGroup (p q : ℤ) : Type :=
  PresentedGroup ({figureEightKnotRel, meridian ^ p * canonicalLongitude ^ q} :
    Set (FreeGroup (Fin 2)))

/-- Marché's polynomial `Φ_{p,q}(X) = X^{2p} - X^{p+4q} + X^{p+2q} + 2X^p + X^{p-2q} - X^{p-4q} + 1`
(defined for `p > 4q`). -/
noncomputable def marchePoly (p q : ℕ) : ℂ[X] :=
  X ^ (2 * p) - X ^ (p + 4 * q) + X ^ (p + 2 * q) + 2 * X ^ p +
    X ^ (p - 2 * q) - X ^ (p - 4 * q) + 1

/-- For every Dehn filling `M_{p/q}` of the figure-eight knot with coprime `(p, q)`, every
non-central representation `ρ : π₁(M_{p/q}) → SU(2)` (with `p ≠ 0`, or `ρ` non-abelian when
`p = 0`) satisfies `H¹(π₁(M_{p/q}), Ad_ρ) = 0`; and for all coprime positive integers `(p, q)` with
`p² > 20 q²`, the polynomial `Φ_{p,q}` has only simple complex roots except `-1` when `p` is odd
and `±i` when `4 ∣ p`. -/
theorem main :
    (∀ (p q : ℤ), IsCoprime p q →
      ∀ ρ : FigureEightFillingGroup p q →* SU2,
        ¬ IsCentralRep ρ → (p ≠ 0 ∨ ¬ IsAbelianRep ρ) → HasZeroAdjointH1 ρ) ∧
    (∀ (p q : ℕ), Nat.Coprime p q → 0 < q → 20 * q ^ 2 < p ^ 2 →
      ∀ z : ℂ, (marchePoly p q).IsRoot z →
        (Polynomial.derivative (marchePoly p q)).IsRoot z →
        (Odd p ∧ z = -1) ∨ (4 ∣ p ∧ (z = Complex.I ∨ z = -Complex.I))) := by
  sorry

end OMA.S_mo_62389
