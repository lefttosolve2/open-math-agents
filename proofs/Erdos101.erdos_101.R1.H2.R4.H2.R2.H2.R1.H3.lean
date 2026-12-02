import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
Step `Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1.H3` (hypothesis H3 of reduction
`Erdos101.erdos_101.R1.H2.R4.H2.R2.H2.R1`).

**Two irreducible components of degree `≥ 2` of a curve of degree `≤ 3` coincide.**
If `F` and `G` are irreducible bivariate polynomials of total degree at least `2`
over `ℝ`, and both divide a nonzero `C` with `deg C ≤ 3`, then `F` and `G` are
associated, i.e. they cut out the same curve.

The proof is the standard degree count: irreducible elements of `ℝ[X₀,X₁]` are
prime, so two non-associated irreducibles dividing a common `C` satisfy
`deg F + deg G ≤ deg C` (Euclid's lemma gives `F * G ∣ C`, and `totalDegree` is
additive on nonzero products).  Together with `deg F, deg G ≥ 2` and `deg C ≤ 3`
this is impossible, so `F` and `G` must be associated.
-/

open MvPolynomial

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R1.H3 := by
  intro F G C hF hG hFdeg hGdeg hC hCdeg hFC hGC
  -- Suppose `F` and `G` are not associated.  Then `G ∤ F`, since a division of
  -- irreducibles forces associatedness.
  by_contra hnotassoc
  have hGndvdF : ¬ G ∣ F := fun h => hnotassoc ((hG.dvd_irreducible_iff_associated hF).mp h)
  -- Euclid's lemma: the two primes `F` and `G` give `F * G ∣ C`.
  have hGp : Prime G := UniqueFactorizationMonoid.irreducible_iff_prime.mp hG
  obtain ⟨C₁, hC₁⟩ := hFC
  have hGdvdFC₁ : G ∣ F * C₁ := by rw [← hC₁]; exact hGC
  have hGdvdC₁ : G ∣ C₁ := by
    rcases hGp.dvd_or_dvd hGdvdFC₁ with h | h
    · exact absurd h hGndvdF
    · exact h
  obtain ⟨C₂, hC₂⟩ := hGdvdC₁
  have hCeq : C = F * G * C₂ := by rw [hC₁, hC₂, mul_assoc]
  have hC₂ne : C₂ ≠ 0 := by
    rintro rfl
    rw [hCeq, mul_zero] at hC
    exact hC rfl
  have hFGne : F * G ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  -- Degree count: `deg C = deg F + deg G + deg C₂ ≥ 2 + 2 = 4 > 3`.
  have hdeg : C.totalDegree = F.totalDegree + G.totalDegree + C₂.totalDegree := by
    rw [hCeq, totalDegree_mul_of_isDomain hFGne hC₂ne,
      totalDegree_mul_of_isDomain hF.ne_zero hG.ne_zero]
  omega
