import OMAStatements.S_mo_264064

-- Reduction mo-264064.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_264064_R1

open OMA.S_mo_264064

def H1 : Prop := (∀ (K : Type) [Field K] (e : Kˣ), ∃ f : LaurentPolynomial ℤ →+* K, f (T 1) = e)

def H2 : Prop := (∀ e : ℂˣ, ∃ f : LaurentPolynomial ℚ →ₐ[ℚ] ℂ, f (T 1) = e)

def H3 : Prop := (∀ (K : Type) [Field K] (p : ℕ) [CharP K p], p ≠ 0 → IsEmpty (ℚ →+* K))

def H4 : Prop := (∀ (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra S ℂ] [Algebra R ℂ] [IsScalarTower R S ℂ] (U : Type) [Ring U] [Algebra R U], Nonempty ((ℂ ⊗[S] (S ⊗[R] U)) ≃ₐ[ℂ] (ℂ ⊗[R] U))) ∧ (∀ (R : Type) [CommRing R] [Algebra R ℂ] (U : Type) [Ring U] [Algebra R U] (q : R) (e : ℂ), algebraMap R ℂ q = e → algebraMap R (ℂ ⊗[R] U) q = algebraMap ℂ _ e)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_264064.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_264064_R1
