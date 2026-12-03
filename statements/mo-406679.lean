import Mathlib

/-!
# Restricted plane partitions and the Hilbert scheme of a thickened line

Source: https://mathoverflow.net/questions/406679/enumerative-geometry-and-restricted-plane-partitions
Credit: @kent234535

An N by M restricted plane partition is the finite down-set of its boxes
in ℕ³, with the first two coordinates strictly below their bounds when
present. An absent bound permits an unbounded side. The desired geometric
model is the point Hilbert scheme of Spec ℂ[x,y,z]/(x^N,y^M), omitting
the corresponding generator when a bound is absent. Its torus-fixed
ideals are the monomial ideals of ℂ[x,y,z] containing the prescribed
truncating monomials, with finite colength. Indeed the diagonal
torus has distinct character weights on the monomials, so an invariant
ideal is a sum of its monomial weight spaces.

The Lean statement formalizes the ideal correspondence, including the
colength equality. It uses the weight-space condition on ideals directly,
without constructing the Hilbert scheme or asserting a virtual count.
-/

namespace OMA.S_mo_406679

open Set MvPolynomial

abbrev Exponent := Fin 3 →₀ ℕ
abbrev Ring := MvPolynomial (Fin 3) ℂ

noncomputable def pureMonomial (e : Exponent) : Ring := monomial e 1

structure RestrictedPartition (N M : Option ℕ) where
  cells : Set Exponent
  finite : cells.Finite
  lower : ∀ ⦃a b⦄, a ≤ b → b ∈ cells → a ∈ cells
  bounded : ∀ ⦃a⦄, a ∈ cells →
    (∀ k, N = some k → a 0 < k) ∧ (∀ k, M = some k → a 1 < k)

def standardExponents (I : Ideal Ring) : Set Exponent :=
  {e | pureMonomial e ∉ I}

def RectangularIdeals (N M : Option ℕ) := {I : Ideal Ring //
  (∀ p : Ring, p ∈ I ↔ ∀ e ∈ p.support, pureMonomial e ∈ I) ∧
  (∀ k, N = some k → pureMonomial (Finsupp.single 0 k) ∈ I) ∧
  (∀ k, M = some k → pureMonomial (Finsupp.single 1 k) ∈ I) ∧
  (standardExponents I).Finite}

noncomputable def colength (I : Ideal Ring) : ℕ :=
  Module.finrank ℂ (Ring ⧸ (I.restrictScalars ℂ))

theorem main : ∀ N M : Option ℕ,
    ∃ e : RestrictedPartition N M ≃ RectangularIdeals N M,
      ∀ D, colength (e D).val = Nat.card D.cells := by
  sorry

end OMA.S_mo_406679
