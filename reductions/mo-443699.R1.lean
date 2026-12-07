import OMAStatements.S_mo_443699

-- Reduction mo-443699.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_443699_R1

open OMA.S_mo_443699

def H1 : Prop := -- 1. Rayleigh-Quotient Characterization, Attainment, and Constant-Weight Case
    (∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ j, 0 < a j) →
        ∀ (K : Submodule ℝ (Fin n → ℝ)), 1 ≤ Module.finrank ℝ K →
          (lambdaA a K = sSup {r : ℝ | ∃ u ∈ K, u ≠ 0 ∧ r = rayleigh a u}) ∧
          ((lambdaA a K)⁻¹ =
            sInf {r : ℝ | ∃ u ∈ K, euclidNormSq u = 1 ∧ r = ellipsoidQuad a u}) ∧
          (∃ u ∈ (K : Set (Fin n → ℝ)) ∩ ellipsoid a, euclidNormSq u = lambdaA a K) ∧
          (∀ α : ℝ, (∀ j, a j = α) → lambdaA a K = α))

def H2 : Prop := -- 2. Exact Deterministic Sharp Range (Courant–Fischer) & Symmetries
    (∀ (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (∀ (σ : Equiv.Perm (Fin n)) (K : Submodule ℝ (Fin n → ℝ)),
          lambdaA (a ∘ σ) (K.map (LinearEquiv.funCongrLeft ℝ ℝ σ).toLinearMap) =
            lambdaA a K) ∧
        (∀ K₁ K₂ : Submodule ℝ (Fin n → ℝ), K₁ ≤ K₂ → lambdaA a K₁ ≤ lambdaA a K₂) ∧
        (Monotone a → ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n),
          (∀ K : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ K = d →
            a ⟨d - 1, by omega⟩ ≤ lambdaA a K ∧ lambdaA a K ≤ a ⟨n - 1, by omega⟩) ∧
          (∃ K : Submodule ℝ (Fin n → ℝ),
            Module.finrank ℝ K = d ∧ lambdaA a K = a ⟨d - 1, by omega⟩) ∧
          (∃ K : Submodule ℝ (Fin n → ℝ),
            Module.finrank ℝ K = d ∧ lambdaA a K = a ⟨n - 1, by omega⟩)))

def H3 : Prop := -- 3. Exact d = 1 Random-Subspace Expectation & Two-Sided Harmonic/Arithmetic Mean Bounds
    (∀ (n : ℕ), 0 < n →
      ∀ (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹ ≤ mu1 a) ∧
        (mu1 a ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, a j) ∧
        (muD 1 a = mu1 a))

def H4 : Prop := -- 4. Exact Closed Form for n = 2, d = 1 (Geometric Mean √(a₀ * a₁))
    (∀ (a₀ a₁ : ℝ), 0 < a₀ → 0 < a₁ →
        ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ ^ 2 / a₀ + Real.sin θ ^ 2 / a₁)⁻¹ =
          Real.sqrt (a₀ * a₁)) ∧
        (mu1 ![a₀, a₁] = Real.sqrt (a₀ * a₁))) ∧ -- 5. General 1 ≤ d ≤ n Random-Subspace Bounds & Dimension Monotonicity
    (∀ (n : ℕ) (hn : 0 < n) (a : Fin n → ℝ), (∀ j, 0 < a j) →
        (∀ d : ℕ, 1 ≤ d → d < n → muD d a ≤ muD (d + 1) a) ∧
        (Monotone a →
          (muD n a = a ⟨n - 1, by omega⟩) ∧
          ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n),
            max (a ⟨d - 1, by omega⟩) (((n : ℝ)⁻¹ * ∑ j : Fin n, (a j)⁻¹)⁻¹) ≤ muD d a ∧
            muD d a ≤ a ⟨n - 1, by omega⟩))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_443699.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_443699_R1
