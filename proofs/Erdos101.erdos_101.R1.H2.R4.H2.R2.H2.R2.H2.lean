import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
Step `Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R2.H2` (hypothesis H2 of reduction
`Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R2`).

**Degree additivity for two non-associated irreducible components of a common
polynomial.**  If `A` and `B` are irreducible, non-associated, and both divide a
nonzero `C`, then `deg A + deg B ≤ deg C`.

This is the standard "the union of two distinct irreducible curves has degree the
sum of the degrees" bound: in the bivariate polynomial ring over a field, distinct
irreducibles are prime and coprime, so `A * B ∣ C`; total degree is additive on
nonzero products (`MvPolynomial.totalDegree_mul_of_isDomain`), whence
`deg C = deg A + deg B + deg (C / (A * B)) ≥ deg A + deg B`.

The only ingredients used are Mathlib's unique-factorisation instance for
`MvPolynomial (Fin 2) ℝ` (hence irreducible = prime), Euclid's lemma for primes,
and the additivity of `totalDegree` over an integral domain.
-/

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2.H2 := by
  intro A B C hA hB hC hAC hBC hnotassoc
  -- In the unique factorisation monoid `ℝ[X₀,X₁]`, irreducible elements are prime.
  have hAp : Prime A := UniqueFactorizationMonoid.irreducible_iff_prime.mp hA
  have hBp : Prime B := UniqueFactorizationMonoid.irreducible_iff_prime.mp hB
  -- `B ∤ A`, otherwise the two irreducibles would be associated.
  have hBndvdA : ¬ B ∣ A :=
    fun h => hnotassoc ((hB.dvd_irreducible_iff_associated hA).mp h).symm
  -- Write `C = A * C₁` and peel off the `B` factor using primality of `B`.
  obtain ⟨C₁, hC₁⟩ := hAC
  have hBdvdAC₁ : B ∣ A * C₁ := by rw [← hC₁]; exact hBC
  have hBdvdC₁ : B ∣ C₁ := by
    rcases hBp.dvd_or_dvd hBdvdAC₁ with h | h
    · exact absurd h hBndvdA
    · exact h
  obtain ⟨C₂, hC₂⟩ := hBdvdC₁
  -- Hence `C = A * B * C₂` with `C₂ ≠ 0`.
  have hCeq : C = A * B * C₂ := by rw [hC₁, hC₂, mul_assoc]
  have hC₂ne : C₂ ≠ 0 := by
    rintro rfl
    rw [hCeq, mul_zero] at hC
    exact hC rfl
  have hABne : A * B ≠ 0 := mul_ne_zero hA.ne_zero hB.ne_zero
  -- Total degree is additive on nonzero products.
  have hdeg : C.totalDegree = A.totalDegree + B.totalDegree + C₂.totalDegree := by
    rw [hCeq, totalDegree_mul_of_isDomain hABne hC₂ne,
      totalDegree_mul_of_isDomain hA.ne_zero hB.ne_zero]
  rw [hdeg]
  omega
