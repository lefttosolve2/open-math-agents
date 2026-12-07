import OMAStatements.S_mo_440616

-- Reduction mo-440616.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_440616_R1

open OMA.S_mo_440616

def H1 : Prop := (∀ {k : Type*} [CommRing k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
      Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
        ∀ φ : I.Cotangent →ₗ[MvPolynomial (Fin n) k ⧸ I] MvPolynomial (Fin n) k ⧸ I,
          ∃ v : Fin n → MvPolynomial (Fin n) k ⧸ I,
            ∀ (f : MvPolynomial (Fin n) k) (hf : f ∈ I),
              φ (I.toCotangent ⟨f, hf⟩) =
                ∑ i : Fin n, v i * Ideal.Quotient.mk I (MvPolynomial.pderiv i f))

def H2 : Prop := (∀ {k : Type*} [CommRing k] (n : ℕ) (f : MvPolynomial (Fin n) k),
      (∀ g : MvPolynomial (Fin n) k, g * f = 0 → g = 0) →
      let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {f}
      Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I) ↔
        I ⊔ Ideal.span (Set.range (fun i : Fin n => MvPolynomial.pderiv i f)) = ⊤)

def H3 : Prop := (∃ (R_loc : Type) (_ : CommRing R_loc) (_ : IsRegularLocalRing R_loc) (_ : Algebra ℚ R_loc)
      (a : R_loc),
      RingTheory.Sequence.IsRegular R_loc [a] ∧
        ¬ Function.Surjective (derivationToCotangentHom ℤ R_loc (Ideal.span {a})) ∧
        ¬ Function.Surjective (derivationToCotangentHom ℚ R_loc (Ideal.span {a})))

def H4 : Prop := (∀ {k : Type*} [CommRing k] (n : ℕ) (S : Set (Fin n)),
      let I : Ideal (MvPolynomial (Fin n) k) :=
        Ideal.span ((fun i : Fin n => MvPolynomial.X i) '' S)
      Function.Surjective (derivationToCotangentHom k (MvPolynomial (Fin n) k) I))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_440616.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_440616_R1
