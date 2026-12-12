import OMAReductions.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1

/-!
Separate local reciprocal-polynomial structure from global automorphy.
At every unramified place an automorphic product has a common denominator
degree and normalized constant and leading coefficient. The unit-circle
condition expresses the Ramanujan bound for these polynomial factors.
The conclusion remains the exact original Euler-factor agreement.
-/

namespace OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H1_R1

open NumberField IsDedekindDomain
open OMA.S_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions
open scoped BigOperators

/-- Extract a uniform-degree polynomial recurrence at all but finitely many places. -/
def H1 : Prop :=
  ∀ a : ℕ → ℂ, IsSelbergClass a → (∃ n : ℕ, 2 ≤ n ∧ a n ≠ 0) →
    ∃ (D : ℕ) (S : Finset (HeightOneSpectrum (𝓞 ℚ))), ∀ v ∉ S, ∃ P : Polynomial ℂ,
      P.coeff 0 = 1 ∧ P.natDegree = D ∧ ‖P.leadingCoeff‖ = 1 ∧
      (∀ k : ℕ, (∑ j ∈ Finset.range (k+1),
        P.coeff j * a ((Ideal.absNorm v.asIdeal)^(k-j))) = if k = 0 then 1 else 0) ∧
      ∀ z, P.IsRoot z → ‖z‖ = 1

/-- Show automorphy once these reciprocal-polynomial factors are known. -/
def H2 : Prop :=
  ∀ a : ℕ → ℂ, IsSelbergClass a → (∃ n : ℕ, 2 ≤ n ∧ a n ≠ 0) →
    (∃ (D : ℕ) (S : Finset (HeightOneSpectrum (𝓞 ℚ))), ∀ v ∉ S, ∃ P : Polynomial ℂ,
      P.coeff 0 = 1 ∧ P.natDegree = D ∧ ‖P.leadingCoeff‖ = 1 ∧
      (∀ k : ℕ, (∑ j ∈ Finset.range (k+1),
        P.coeff j * a ((Ideal.absNorm v.asIdeal)^(k-j))) = if k = 0 then 1 else 0) ∧
      ∀ z, P.IsRoot z → ‖z‖ = 1) →
    ∃ (m : ℕ) (n : Fin m → ℕ) (φ : (i : Fin m) → GLA ℚ (n i) → ℂ)
      (ω : Fin m → (Adeles ℚ)ˣ → ℂ) (S : Finset (HeightOneSpectrum (𝓞 ℚ)))
      (c : Fin m → HeightOneSpectrum (𝓞 ℚ) → ℕ → ℂ),
      (∀ i, IsAutomorphicFactor (n i) (φ i) (ω i)) ∧
      (∀ i v, v ∉ S → IsSphericalHeckeEigenformAt (φ i) v (c i v)) ∧
      EulerFactorsAgree a n c S

theorem main : H1 → H2 → OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1.H1 := by
  intro localFactors automorphic a ha nontrivial
  exact automorphic a ha nontrivial (localFactors a ha nontrivial)

end OMA.R_wp_is_selberg_class_of_dirichlet_series_equal_to_class_of_automorphic_l_functions_R1_H1_R1
