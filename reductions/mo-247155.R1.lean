import OMAStatements.S_mo_247155

-- Reduction mo-247155.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_247155_R1

open OMA.S_mo_247155

def H1 : Prop := (∀ (K : Type) [Field K] (n : ℕ) (x y : Fin n → K), (∀ i j, x i + y j ≠ 0) →
      (cauchyMatrix x y).det =
        pairProduct (fun i j => x j - x i) * pairProduct (fun i j => y j - y i) /
          (∏ i, ∏ j, (x i + y j)))

def H2 : Prop := (∀ (n : ℕ) (μ ν : Fin n → ℝ),
      hyperbolicRatio μ ν = ((Matrix.of (fun i j => hyperbolicKernel (μ i) (ν j))).det) ^ 2)

def H3 : Prop := (∀ μ ν : ℂ, Complex.sinh ((μ - (ν + (Real.pi : ℂ) * Complex.I)) / 2) =
      -Complex.I * Complex.cosh ((μ - ν) / 2))

def H4 : Prop := (∀ (n : ℕ) (ε k : ℝ), 0 < ε →
      dampedGaussian n ε k =
        ((((4 * Real.pi * Real.sqrt (ε ^ 2 + (k / (4 * Real.pi)) ^ 2))⁻¹) ^ n : ℝ) : ℂ)) ∧ (∀ (n : ℕ) (k : ℝ), k ≠ 0 →
      Tendsto (fun ε => dampedGaussian n ε k) (𝓝[Set.Ioi 0] 0)
        (𝓝 (((|k|⁻¹) ^ n : ℝ) : ℂ)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_247155.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_247155_R1
