import OMAStatements.S_mo_295479

-- Reduction mo-295479.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_295479_R1

open OMA.S_mo_295479

def H1 : Prop := (∀ (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
        (r s : Fin p),
      ∫ ω, ncWishart n p M A ω r s ∂stdGaussianPi n p =
        (n : ℝ) * (A * Aᵀ) r s + (Mᵀ * M) r s)

def H2 : Prop := (∀ (n p : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) (A T : Matrix (Fin p) (Fin p) ℝ),
      Tᵀ = T →
      (1 - 2 • (Aᵀ * T * A)).PosDef →
      ∫ ω, Real.exp (Matrix.trace (T * ncWishart n p M A ω)) ∂stdGaussianPi n p =
        ncWishartMGF (A * Aᵀ) (Mᵀ * M) (n : ℝ) T)

def H3 : Prop := (∀ (n σ lam t : ℝ),
      0 < σ → 0 ≤ lam → 2 * σ * t < 1 →
      (∀ k : ℕ, 0 ≤ Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) ∧
      HasSum (fun k : ℕ =>
        Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) 1 ∧
      HasSum (fun k : ℕ =>
        (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
          (1 - 2 * σ * t) ^ (-(n + 2 * (k : ℝ)) / 2))
        ((1 - 2 * σ * t) ^ (-n / 2) * Real.exp (lam * t / (1 - 2 * σ * t))) ∧
      HasSum (fun k : ℕ =>
        (Real.exp (-lam / (2 * σ)) * (lam / (2 * σ)) ^ k / (k.factorial : ℝ)) *
          centralWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ) (n + 2 * (k : ℝ))
            (Matrix.of fun (_ _ : Fin 1) => t))
        (ncWishartMGF (Matrix.of fun (_ _ : Fin 1) => σ) (Matrix.of fun (_ _ : Fin 1) => lam) n
          (Matrix.of fun (_ _ : Fin 1) => t)))

def H4 : Prop := (∀ (p : ℕ), 2 ≤ p →
      ∀ (n : ℝ) (S Ω : Matrix (Fin p) (Fin p) ℝ),
      S.PosDef → Ω.PosSemidef → Ω ≠ 0 →
      ∀ (δ : ℝ), 0 < δ →
      (¬ ∃ F : ℝ → ℝ, ∀ T : Matrix (Fin p) (Fin p) ℝ,
        Tᵀ = T → (∀ i j, |T i j| < δ) → (S⁻¹ - 2 • T).PosDef →
        ncWishartMGF S Ω n T = F (Matrix.det (1 - 2 • (S * T)))) ∧
      (¬ ∃ (c m : ℕ → ℝ), ∀ T : Matrix (Fin p) (Fin p) ℝ,
        Tᵀ = T → (∀ i j, |T i j| < δ) → (S⁻¹ - 2 • T).PosDef →
        ncWishartMGF S Ω n T = ∑' k, c k * centralWishartMGF S (m k) T))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_295479.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_295479_R1
