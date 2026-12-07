import Mathlib

/-!
# Finiteness dimension of local cohomology in a polynomial-ring example

Source: https://mathoverflow.net/questions/198158
Credit: @xstreck1
-/

namespace OMA.S_mo_198158

/-- Local cohomology of a local ring as a module over itself, supported at
its maximal ideal. -/
noncomputable abbrev Cohom (R : Type) [CommRing R] [IsLocalRing R] (i : ℕ) :=
  ((localCohomology (IsLocalRing.maximalIdeal R) i).obj (ModuleCat.of R R)).carrier

/-- For a nonzero finite module over a Noetherian local ring, depth is the
first nonvanishing degree of maximal-ideal local cohomology. Here the module
is the local ring itself. -/
def HasDepth (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ) : Prop :=
  Nontrivial (Cohom R d) ∧ ∀ i < d, Subsingleton (Cohom R i)

/-- The first index at which local cohomology fails to be finitely generated. -/
def HasFinitenessDimension (R : Type) [CommRing R] [IsLocalRing R] (f : ℕ) : Prop :=
  ¬ Module.Finite R (Cohom R f) ∧ ∀ i < f, Module.Finite R (Cohom R i)

/-- Take the polynomial-ring quotient at its chosen maximal ideal, as in the
local setting of the question. The second strict inequality retains the +1 in
the original question. -/
theorem main :
    ∃ (k : Type) (_ : Field k) (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k))
      (m : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ I)),
      m.asIdeal.IsMaximal ∧
      let R := Localization.AtPrime m.asIdeal
      ∃ d f t : ℕ, HasDepth R d ∧ HasFinitenessDimension R f ∧
        ringKrullDim R = (t : WithBot ℕ∞) ∧ d + 2 < t ∧ d + 1 < f ∧ f < t + 1 := by
  sorry

end OMA.S_mo_198158
