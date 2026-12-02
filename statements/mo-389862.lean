import Mathlib

/-!
# Weak-type inequality for the partial Fourier sum operator

For any `N : ℕ`, let `S_N` denote the partial Fourier sum operator
`S_N f θ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), fourierCoeff f n * Complex.exp (2 * Real.pi * Complex.I * n * θ)`,
where `fourierCoeff f n = ∫ t in Set.Icc (0 : ℝ) 1, f t * Complex.exp (-2 * Real.pi * Complex.I * n * t)`.

We prove that there exists an absolute constant `C > 0` such that for every
`f ∈ L¹([0, 1], ℂ)`, every `lam > 0`, and every `N : ℕ`,
`(MeasureTheory.volume {θ ∈ Set.Icc (0 : ℝ) 1 | lam < ‖partialFourierSum N f θ‖}).toReal ≤ (C / lam) * ∫ t in Set.Icc (0 : ℝ) 1, ‖f t‖`.

Source: https://mathoverflow.net/questions/389862
Credit: @thechendev-tech
-/

namespace OMA.S_mo_389862

noncomputable def fourierCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ℝ) 1, f t * Complex.exp (-2 * Real.pi * Complex.I * n * t)

noncomputable def partialFourierSum (N : ℕ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    fourierCoeff f n * Complex.exp (2 * Real.pi * Complex.I * n * θ)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℝ → ℂ), MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1) →
      ∀ (lam : ℝ), 0 < lam →
      ∀ (N : ℕ),
        (MeasureTheory.volume
          {θ ∈ Set.Icc (0 : ℝ) 1 | lam < ‖partialFourierSum N f θ‖}).toReal ≤
          (C / lam) * ∫ t in Set.Icc (0 : ℝ) 1, ‖f t‖ := by
  sorry

end OMA.S_mo_389862
