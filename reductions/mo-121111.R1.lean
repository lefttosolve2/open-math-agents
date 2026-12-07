import OMAStatements.S_mo_121111

-- Reduction mo-121111.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_121111_R1

open OMA.S_mo_121111

def H1 : Prop := (∀ {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
      (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
      (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε lam : ℂ),
      IsUnit (B + ε • D - lam • 1).det →
      (perturbed B A U V D ε - lam • 1).det =
        (B + ε • D - lam • 1).det *
          (ε • A - lam • 1 - (ε ^ 2) • (U * (B + ε • D - lam • 1)⁻¹ * V)).det)

def H2 : Prop := (∀ {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
      (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
      (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (ε μ : ℂ),
      ε ≠ 0 → IsUnit (B + ε • (D - μ • 1)).det →
      ((perturbed B A U V D ε - (ε * μ) • 1).det = 0 ↔
        (A - μ • 1 - ε • (U * (B + ε • (D - μ • 1))⁻¹ * V)).det = 0))

def H3 : Prop := (∀ {k m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ)
      (A : Matrix (Fin k) (Fin k) ℂ) (U : Matrix (Fin k) (Fin m) ℂ)
      (V : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin m) (Fin m) ℂ),
      IsUnit B.det →
      ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧
        ∃ (P : ℂ → Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℂ)
          (H_eff : ℂ → Matrix (Fin k) (Fin k) ℂ),
          ∀ ε : ℂ, ‖ε‖ < δ →
            P ε * P ε = P ε ∧
            P ε * perturbed B A U V D ε = perturbed B A U V D ε * P ε ∧
            (P ε).trace = (k : ℂ) ∧
            (∀ i j, ‖(P ε - (katoP0 k m + ε • katoP1 B U V)) i j‖ ≤ C * ‖ε‖ ^ 2) ∧
            (∀ lam : ℂ, (H_eff ε - lam • 1).det = 0 →
              (perturbed B A U V D ε - lam • 1).det = 0) ∧
            (∀ i j, ‖(H_eff ε - (ε • A - (ε ^ 2) • (U * B⁻¹ * V))) i j‖ ≤ C * ‖ε‖ ^ 3))

def H4 : Prop := (∀ (a : ℂ), a ≠ 0 →
      let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![a, -a]
      ∀ (A U V D : Matrix (Fin 2) (Fin 2) ℂ) (μ₁ μ₂ : ℂ)
        (u₁ u₂ w₁ w₂ : Fin 2 → ℂ),
        μ₁ ≠ μ₂ →
        A *ᵥ u₁ = μ₁ • u₁ → A *ᵥ u₂ = μ₂ • u₂ →
        w₁ ᵥ* A = μ₁ • w₁ → w₂ ᵥ* A = μ₂ • w₂ →
        w₁ ⬝ᵥ u₁ = 1 → w₂ ⬝ᵥ u₂ = 1 →
        ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∃ (lam₁ lam₂ : ℂ → ℂ),
          ∀ ε : ℂ, ‖ε‖ < δ →
            (perturbed B A U V D ε - lam₁ ε • 1).det = 0 ∧
            (perturbed B A U V D ε - lam₂ ε • 1).det = 0 ∧
            ‖lam₁ ε - (ε * μ₁ - ε ^ 2 * (w₁ ⬝ᵥ ((U * B⁻¹ * V) *ᵥ u₁)))‖ ≤ C * ‖ε‖ ^ 3 ∧
            ‖lam₂ ε - (ε * μ₂ - ε ^ 2 * (w₂ ⬝ᵥ ((U * B⁻¹ * V) *ᵥ u₂)))‖ ≤ C * ‖ε‖ ^ 3) ∧ (∀ (a : ℂ), a ≠ 0 →
      let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![a, -a]
      ∀ (U V D : Matrix (Fin 2) (Fin 2) ℂ) (ν₁ ν₂ : ℂ),
        ν₁ ≠ ν₂ →
        (-(U * B⁻¹ * V)).trace = ν₁ + ν₂ →
        (-(U * B⁻¹ * V)).det = ν₁ * ν₂ →
        ∃ (δ C : ℝ), 0 < δ ∧ 0 < C ∧ ∃ (lam₁ lam₂ : ℂ → ℂ),
          ∀ ε : ℂ, ‖ε‖ < δ →
            (perturbed B 0 U V D ε - lam₁ ε • 1).det = 0 ∧
            (perturbed B 0 U V D ε - lam₂ ε • 1).det = 0 ∧
            ‖lam₁ ε - ε ^ 2 * ν₁‖ ≤ C * ‖ε‖ ^ 3 ∧
            ‖lam₂ ε - ε ^ 2 * ν₂‖ ≤ C * ‖ε‖ ^ 3)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_121111.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_121111_R1
