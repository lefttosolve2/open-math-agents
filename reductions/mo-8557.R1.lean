import OMAStatements.S_mo_8557

-- Reduction mo-8557.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_8557_R1

open OMA.S_mo_8557

def H1 : Prop := -- (1) Completion of squares, Joseph form, PSD preservation, and monotonicity
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
        Q.PosSemidef → R.PosDef →
        (∀ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef →
          (C * P * Cᵀ + R).PosDef ∧
          (∀ L : Matrix (Fin n) (Fin p) ℝ,
            (A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q =
              riccatiOp A C Q R P +
                (L - kalmanGain A C R P) * (C * P * Cᵀ + R) * (L - kalmanGain A C R P)ᵀ) ∧
          riccatiOp A C Q R P =
            closedLoop A C R P * P * (closedLoop A C R P)ᵀ +
              kalmanGain A C R P * R * (kalmanGain A C R P)ᵀ + Q ∧
          (riccatiOp A C Q R P - Q).PosSemidef ∧
          (riccatiOp A C Q R P).PosSemidef ∧
          (∀ L : Matrix (Fin n) (Fin p) ℝ,
            ((A - L * C) * P * (A - L * C)ᵀ + L * R * Lᵀ + Q -
              riccatiOp A C Q R P).PosSemidef)) ∧
        (∀ P₁ P₂ : Matrix (Fin n) (Fin n) ℝ,
          P₁.PosSemidef → P₂.PosSemidef → (P₂ - P₁).PosSemidef →
          (riccatiOp A C Q R P₂ - riccatiOp A C Q R P₁).PosSemidef))

def H2 : Prop := -- (2a) Discrete Lyapunov stability lemma
    (∀ {n : ℕ} (F P : Matrix (Fin n) (Fin n) ℝ),
        P.PosDef → (P - F * P * Fᵀ).PosDef →
        IsSchurStable F ∧
        Tendsto (fun k : ℕ => F ^ k) atTop (nhds 0) ∧
        ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (k : ℕ) (v : Fin n → ℝ),
          dotProduct v (((F ^ k)ᵀ * P⁻¹ * (F ^ k)) *ᵥ v) ≤ ρ ^ k * dotProduct v (P⁻¹ *ᵥ v))

def H3 : Prop := -- (2b) Bitmead-Gevers-Petersen-Kaye monotone-decreasing transient stability theorem
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
        (P₀ : Matrix (Fin n) (Fin n) ℝ),
        P₀.PosSemidef → Q.PosDef → R.PosDef →
        (P₀ - riccatiOp A C Q R P₀).PosSemidef →
        ∀ t : ℕ,
          let Pt := riccatiIter A C Q R P₀ t
          let Ft := closedLoop A C R Pt
          (Pt - riccatiIter A C Q R P₀ (t + 1)).PosSemidef ∧
          (Pt - Q).PosSemidef ∧
          Pt.PosDef ∧
          (Pt - Ft * Pt * Ftᵀ - Q).PosSemidef ∧
          (Pt - Ft * Pt * Ftᵀ).PosDef ∧
          IsSchurStable Ft ∧
          Tendsto (fun k : ℕ => Ft ^ k) atTop (nhds 0))

def H4 : Prop := -- (3) Constructive initial-condition criterion via linear Lyapunov inequality
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
        (P₀ : Matrix (Fin n) (Fin n) ℝ),
        P₀.PosSemidef → Q.PosDef → R.PosDef →
        (∃ L : Matrix (Fin n) (Fin p) ℝ,
          (P₀ - ((A - L * C) * P₀ * (A - L * C)ᵀ + L * R * Lᵀ + Q)).PosSemidef) →
        (P₀ - riccatiOp A C Q R P₀).PosSemidef ∧
        ∀ t : ℕ,
          (riccatiIter A C Q R P₀ t - riccatiIter A C Q R P₀ (t + 1)).PosSemidef ∧
          IsSchurStable (closedLoop A C R (riccatiIter A C Q R P₀ t))) ∧ -- (4) Convergence of monotone decreasing transient to a stabilizing DARE fixed point
    (∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
        (P₀ : Matrix (Fin n) (Fin n) ℝ),
        P₀.PosSemidef → Q.PosDef → R.PosDef →
        (P₀ - riccatiOp A C Q R P₀).PosSemidef →
        ∃ P_inf : Matrix (Fin n) (Fin n) ℝ,
          Tendsto (riccatiIter A C Q R P₀) atTop (nhds P_inf) ∧
          (P_inf - Q).PosSemidef ∧
          P_inf.PosDef ∧
          riccatiOp A C Q R P_inf = P_inf ∧
          IsSchurStable (closedLoop A C R P_inf)) ∧ -- (5) Monotone increasing from 0 and 1x1 sharpness counterexample
    ((∀ {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
        (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ),
        Q.PosSemidef → R.PosDef →
        ∀ t : ℕ, (riccatiIter A C Q R 0 (t + 1) - riccatiIter A C Q R 0 t).PosSemidef) ∧
      let A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
      let C₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
      let Q₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
      let R₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
      (∀ p₀ : ℝ, 0 ≤ p₀ → p₀ < 1 →
        (!![p₀] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
        ¬ IsSchurStable (closedLoop A₁ C₁ R₁ !![p₀])) ∧
      ((!![(5 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
        (!![(5 : ℝ)] - riccatiOp A₁ C₁ Q₁ R₁ !![(5 : ℝ)]).PosSemidef ∧
        ∀ t : ℕ, IsSchurStable (closedLoop A₁ C₁ R₁ (riccatiIter A₁ C₁ Q₁ R₁ !![(5 : ℝ)] t))))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_8557.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_8557_R1
