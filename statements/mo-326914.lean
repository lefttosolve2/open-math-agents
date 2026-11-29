import Mathlib

/-! Source: https://mathoverflow.net/questions/326914.
In a Delone–Faddeev normal basis `1, ω, θ` of a cubic order, the binary
cubic form represents a positive natural `m` exactly when there is a
monogenic suborder of additive index `m`. There is no primality restriction.
-/
namespace OMA.S_mo_326914

open Module

noncomputable def form (a b c d x y : ℤ) : ℤ :=
  a*x^3 + b*x^2*y + c*x*y^2 + d*y^3

theorem main : ∀ {R : Type} [CommRing R], ∀ (B : Basis (Fin 3) ℤ R) (h₁ : B 0 = 1),
    ∀    (a b c d : ℤ),
    ∀    (hωθ : B 1 * B 2 = ((-a*d : ℤ) : R))
    (hω : B 1 ^ 2 = ((-a*c : ℤ) : R) + b • B 1 - a • B 2)
    (hθ : B 2 ^ 2 = ((-b*d : ℤ) : R) + d • B 1 - c • B 2),
    ∀    (m : ℕ), 0 < m →
    ((∃ α : R, (Algebra.adjoin ℤ {α}).toSubring.toAddSubgroup.index = m) ↔
      ∃ x y : ℤ, form a b c d x y = m) := by
  sorry
end OMA.S_mo_326914
