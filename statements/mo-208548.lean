import Mathlib

/-! # Is $K^{ur}K^{\pi}=L$?
https://mathoverflow.net/questions/208548

Finite local reciprocity formulation. For a finite extension K of Q_p with
integer ring R, use uniformizer coordinates Kˣ = Rˣ × ℤ. A finite abelian
reciprocity quotient is specified by its unit character c and the image t of
the chosen uniformizer. The conductor condition below says c kills a principal
unit group, i.e. the quotient is continuous. By the local existence theorem
these surjective quotients correspond to actual finite abelian extensions.
Inertia is c.range; by Galois correspondence the compositum in the question
is all of L precisely when the indicated intersection is trivial. -/
namespace OMA.S_mo_208548

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (R : Type) [CommRing R] [IsDomain R]
    [Algebra ℤ_[p] R] [Algebra R K] [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
    [IsScalarTower ℤ_[p] R K] [IsFractionRing R K] [IsIntegralClosure R ℤ_[p] K]
    [IsDiscreteValuationRing R] (G : Type) [CommGroup G] [Fintype G]
    (c : Rˣ →* G) (t : G),
    (∃ n : ℕ, 0 < n ∧ ∀ u : Rˣ, (u : R) - 1 ∈ IsLocalRing.maximalIdeal R ^ n → c u = 1) →
    (∀ g : G, ∃ u : Rˣ, ∃ k : ℤ, g = c u * t ^ k) →
    c.range ⊓ Subgroup.zpowers t = ⊥ := by sorry

end OMA.S_mo_208548
