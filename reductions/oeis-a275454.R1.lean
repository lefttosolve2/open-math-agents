import OMAStatements.S_oeis_a275454

-- Reduction oeis-a275454.R1 of A275454: G.f.: 3F2([1/9, 4/9, 8/9], [2/3, 1], 729 x).
-- Credit: @para1lel
-- A single polynomial family must work for arbitrary prefix lengths and arbitrarily large primes.

namespace OMA.R_oeis_a275454_R1

/-- The modular construction problem for the given hypergeometric sequence. -/
def H1 : Prop :=
  ∃ d k : ℕ, ∃ P Q : MvPolynomial (Fin d) (MvPolynomial (Fin k) ℤ),
    MvPolynomial.constantCoeff Q = 1 ∧ ∀ N B : ℕ, ∃ p > B, ∃ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    ∃ f : MvPolynomial (Fin k) ℤ →+* ZMod p, ∀ n < N,
      (OMA.S_oeis_a275454.a n).den * MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((MvPolynomial.map f P : MvPowerSeries (Fin d) (ZMod p)) * (MvPolynomial.map f Q : MvPowerSeries (Fin d) (ZMod p))⁻¹) = (OMA.S_oeis_a275454.a n).num

/-- Finite-characteristic lifting and rational field descent for normalized polynomial families. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℚ) (d k : ℕ) (P Q : MvPolynomial (Fin d) (MvPolynomial (Fin k) ℤ)),
    MvPolynomial.constantCoeff Q = 1 → (∀ N B : ℕ, ∃ p > B, ∃ hp : p.Prime,
    letI : Fact p.Prime := ⟨hp⟩
    ∃ f : MvPolynomial (Fin k) ℤ →+* ZMod p, ∀ n < N,
      (a n).den * MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((MvPolynomial.map f P : MvPowerSeries (Fin d) (ZMod p)) * (MvPolynomial.map f Q : MvPowerSeries (Fin d) (ZMod p))⁻¹) = (a n).num) →
    ∃ A D : MvPolynomial (Fin d) ℚ, MvPolynomial.constantCoeff D ≠ 0 ∧
      ∀ n, MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d => n)
        ((A : MvPowerSeries (Fin d) ℚ) * (D : MvPowerSeries (Fin d) ℚ)⁻¹) = a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275454.main := by
  rintro ⟨d,k,P,Q,hQ,h⟩ lift
  exact ⟨d,lift _ d k P Q hQ h⟩

end OMA.R_oeis_a275454_R1
