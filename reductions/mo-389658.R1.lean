import OMAStatements.S_mo_389658

-- Reduction mo-389658.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_389658_R1

open OMA.S_mo_389658

def H1 : Prop := (∀ (t s : ℝ≥0) (x y : ℝ), 0 < t → 0 < s →
      gaussianPDFReal 0 t x * gaussianPDFReal 0 s (y-x) =
        gaussianPDFReal 0 (t+s) y * gaussianPDFReal (componentMean t s y) (componentVar t s) x)

def H2 : Prop := (∀ (n : ℕ) (t : Fin n → ℝ≥0) (w : Fin n → ℝ) (s : ℝ≥0) (y : ℝ),
      (∀ i, 0 < t i) → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → 0 < s →
      0 < evidence t w s y ∧
      (∀ i, 0 ≤ hyperWeight t w s y i) ∧ (∑ i, hyperWeight t w s y i) = 1 ∧
      (∀ x, posteriorDensity t w s y x =
        ∑ i, hyperWeight t w s y i * gaussianPDFReal (componentMean (t i) s y) (componentVar (t i) s) x) ∧
      (∫ x, posteriorDensity t w s y x) = 1)

def H3 : Prop := (∀ (n : ℕ) (w m v : Fin n → ℝ), (∑ i, w i) = 1 →
      let μ := ∑ i, w i*m i;
      (∑ i, w i*(v i+(m i)^2)) - μ^2 =
        (∑ i, w i*v i) + ∑ i, w i*(m i-μ)^2)

def H4 : Prop := (∀ (t₁ t₂ s : ℝ≥0) (q : ℝ), 0 < t₁ → t₁ < t₂ → 0 < s → q < 1 →
      gaussianPDFReal 0 (t₂+s) 0 < gaussianPDFReal 0 (t₁+s) 0 ∧
      (componentVar t₁ s : ℝ) <
        q*(componentVar t₁ s : ℝ) + (1-q)*(componentVar t₂ s : ℝ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_389658.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_389658_R1
