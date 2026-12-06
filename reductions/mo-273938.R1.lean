import OMAStatements.S_mo_273938

-- Reduction mo-273938.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_273938_R1

open OMA.S_mo_273938

def H1 : Prop := (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef)
        (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian),
        (∀ (k : Fin M) (j : Fin N),
          hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ) < 1) →
        (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          ∏ k : Fin M, ∏ j : Fin N,
            (1 - hA.isHermitian.eigenvalues k * hT.eigenvalues j / (M : ℝ))⁻¹) ∧
        (∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          (∏ k : Fin M,
            ((1 - ((hA.isHermitian.eigenvalues k / (M : ℝ) : ℝ) : ℂ) • T).det).re)⁻¹))

def H2 : Prop := (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef) (c : ℝ),
        0 < c → A * A = (c : ℂ) • A →
        ∀ (T : Matrix (Fin N) (Fin N) ℂ) (hT : T.IsHermitian),
          (∀ j : Fin N, c * hT.eigenvalues j / (M : ℝ) < 1) →
          ∫ ω, Real.exp ((T * quadForm A ω).trace.re) ∂stdRealGaussian M N =
            (∏ j : Fin N, (1 - c * hT.eigenvalues j / (M : ℝ))⁻¹) ^
              (Finset.univ.filter (fun k : Fin M => hA.isHermitian.eigenvalues k ≠ 0)).card)

def H3 : Prop := (∀ (M N : ℕ), 0 < M → 0 < N →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ), A.PosSemidef →
        (∀ r s : Fin N,
          ∫ ω, quadForm A ω r s ∂stdRealGaussian M N =
            if r = s then A.trace / (M : ℂ) else 0) ∧
        (∫ ω, ((quadForm A ω * quadForm A ω).trace.re) ∂stdRealGaussian M N =
          ((N : ℝ) * (A.trace.re) ^ 2 + (N : ℝ) ^ 2 * ((A * A).trace.re)) / ((M : ℝ) ^ 2)))

def H4 : Prop := (∀ (M : ℕ), 0 < M →
      ∀ (A : Matrix (Fin M) (Fin M) ℂ) (hA : A.PosSemidef),
        (∃ k₁ k₂ : Fin M,
          0 < hA.isHermitian.eigenvalues k₁ ∧
          0 < hA.isHermitian.eigenvalues k₂ ∧
          hA.isHermitian.eigenvalues k₁ ≠ hA.isHermitian.eigenvalues k₂) →
        ¬ ∃ (σ r δ : ℝ), 0 < σ ∧ 0 < r ∧ 0 < δ ∧
          ∀ t : ℝ, |t| < δ →
            (∏ k : Fin M, (1 - hA.isHermitian.eigenvalues k * t / (M : ℝ))⁻¹) =
              (1 - σ * t) ^ (-r))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_273938.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_273938_R1
