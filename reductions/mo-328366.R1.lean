import OMAStatements.S_mo_328366

-- Reduction mo-328366.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_328366_R1

open OMA.S_mo_328366

def H1 : Prop := (∀ {n : ℕ}, 2 ≤ n → ∀ ν : Fin n → ℝ, norm2 ν = 1 →
      ∫ g, |∑ i : Fin n, ν i * unitDir g i| ∂stdGaussianPi n =
        Real.Gamma ((n : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2)))

def H2 : Prop := (∀ ν : Fin 2 → ℝ, norm2 ν = 1 →
      ∫ g, |∑ i : Fin 2, ν i * unitDir g i| ∂stdGaussianPi 2 = 2 / Real.pi)

def H3 : Prop := (∀ ν : Fin 3 → ℝ, norm2 ν = 1 →
      ∫ g, |∑ i : Fin 3, ν i * unitDir g i| ∂stdGaussianPi 3 = 1 / 2)

def H4 : Prop := (∀ {n : ℕ}, 2 ≤ n → ∀ (σ : Measure (Fin n → ℝ)) [IsFiniteMeasure σ],
      σ {ν | norm2 ν ≠ 1} = 0 →
      ∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi n =
        (Real.Gamma ((n : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
          (σ Set.univ).toReal) ∧ (∀ (σ : Measure (Fin 3 → ℝ)) [IsFiniteMeasure σ],
      σ {ν | norm2 ν ≠ 1} = 0 →
      ∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi 3 = (1 / 4) * (σ Set.univ).toReal) ∧ (∀ (σ : Measure (Fin 2 → ℝ)) [IsFiniteMeasure σ],
      σ {ν | norm2 ν ≠ 1} = 0 →
      ∫ g, shadowVol σ (unitDir g) ∂stdGaussianPi 2 = (1 / Real.pi) * (σ Set.univ).toReal) ∧ (∀ {n m : ℕ}, 2 ≤ n → ∀ (A : Fin m → ℝ) (ν : Fin m → Fin n → ℝ),
      (∀ k, 0 ≤ A k) → (∀ k, norm2 (ν k) = 1) → (∀ i, ∑ k, A k * ν k i = 0) →
      (∀ u : Fin n → ℝ, polytopeShadow A ν u = (1 / 2) * ∑ k, A k * |∑ i, ν k i * u i|) ∧
      ∫ g, polytopeShadow A ν (unitDir g) ∂stdGaussianPi n =
        (Real.Gamma ((n : ℝ) / 2) / (2 * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))) *
          polytopeSurfaceArea A) ∧ (∀ {m : ℕ} (A : Fin m → ℝ) (ν : Fin m → Fin 3 → ℝ),
      (∀ k, 0 ≤ A k) → (∀ k, norm2 (ν k) = 1) → (∀ i, ∑ k, A k * ν k i = 0) →
      ∫ g, polytopeShadow A ν (unitDir g) ∂stdGaussianPi 3 =
        (1 / 4) * polytopeSurfaceArea A) ∧ ((1 / (4 * Real.pi)) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ∫ θ in (0 : ℝ)..Real.pi,
          |∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i * uSph θ φ i| * Real.sin θ = 1 / 2) ∧ (polytopeSurfaceArea unitCubeAreas = 6 ∧
      ∫ g, polytopeShadow unitCubeAreas unitCubeNormals (unitDir g) ∂stdGaussianPi 3 = 3 / 2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_328366.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_328366_R1
