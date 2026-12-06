import OMAStatements.S_mo_417827

-- Reduction mo-417827.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_417827_R1

open OMA.S_mo_417827

def H1 : Prop := -- (1) Exact non-autonomous limiting ODE & time-reparameterization equivalence
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (β : ℝ),
      0 < β → β < 1 → Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      Y (phi β 0) = x₀ ∧
      ∀ s : ℝ, 0 < s →
        HasDerivAt (fun t => Y (phi β t)) (-(s ^ (-β) • g (Y (phi β s)))) s)

def H2 : Prop := -- (2) Global discrete Grönwall convergence to Y(cumTime α β k): O(α) on (0, 1) & O(α²) on (1/2, 1)
    (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ),
      0 < β → β < 1 → 0 < α → 0 ≤ L → 0 ≤ M → 0 ≤ T →
      (∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) →
      Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M) →
      ∀ k : ℕ, cumTime α β k ≤ T →
        ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
          (L * M / 2) * Real.exp (L * T) * T * α ∧
        (1 / 2 < β →
          ‖gdIter g α β x₀ k - Y (cumTime α β k)‖ ≤
            (L * M / 2) * Real.exp (L * T) * (1 + 1 / (2 * β - 1)) * α ^ 2))

def H3 : Prop := -- (3) Time-discrepancy bound & global convergence to the non-autonomous limiting ODE X(s_k)
    (∀ (α β : ℝ) (k : ℕ), 0 < β → β < 1 → 0 < α →
      |cumTime α β k - phi β (timeGrid α β k)| ≤ α / (1 - β))

def H4 : Prop := (∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : E → E) (x₀ : E) (Y : ℝ → E) (α β L M T : ℝ),
      0 < β → β < 1 → 0 < α → 0 ≤ L → 0 ≤ M → 0 ≤ T →
      (∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) →
      Y 0 = x₀ →
      (∀ τ : ℝ, 0 ≤ τ → HasDerivAt Y (-g (Y τ)) τ) →
      (∀ τ : ℝ, 0 ≤ τ → τ ≤ T → ‖g (Y τ)‖ ≤ M) →
      ∀ k : ℕ, cumTime α β k ≤ T → phi β (timeGrid α β k) ≤ T →
        ‖gdIter g α β x₀ k - Y (phi β (timeGrid α β k))‖ ≤
          ((L * M / 2) * Real.exp (L * T) * T + M / (1 - β)) * α) ∧ -- (4) Exact quadratic benchmark & stretched-exponential convergence rate for β ∈ (0, 1)
    (∀ (μ α β x₀ : ℝ), 0 < β → β < 1 → 0 < α → 0 < μ → μ * α ≤ 1 →
      (∀ s : ℝ, 0 < s →
        HasDerivAt (fun t => x₀ * Real.exp (-(μ / (1 - β)) * t ^ (1 - β)))
          (-(s ^ (-β) * (μ * (x₀ * Real.exp (-(μ / (1 - β)) * s ^ (1 - β)))))) s) ∧
      (∀ k : ℕ,
        gdIter (fun x : ℝ => μ * x) α β x₀ k =
          x₀ * ∏ j ∈ Finset.range k, (1 - μ * stepSize α β j)) ∧
      (∀ k : ℕ,
        |gdIter (fun x : ℝ => μ * x) α β x₀ k| ≤
          |x₀| * Real.exp (-(μ * α / (1 - β)) * (((k : ℝ) + 1) ^ (1 - β) - 1))) ∧
      Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0)) ∧ -- (5) Phase transition across β = 1 (polynomial decay) vs β > 1 (freezing away from 0)
    (∀ (μ α x₀ : ℝ), 0 < α → 0 < μ → μ * α ≤ 1 →
      (∀ k : ℕ,
        |gdIter (fun x : ℝ => μ * x) α 1 x₀ k| ≤ |x₀| * ((k : ℝ) + 1) ^ (-(μ * α))) ∧
      Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α 1 x₀) Filter.atTop (nhds 0)) ∧ (∀ (μ α β x₀ : ℝ), 1 < β → 0 < α → 0 < μ → μ * α ≤ 1 / 2 → 0 < x₀ →
      (∀ k : ℕ,
        x₀ * Real.exp (-2 * μ * α * (1 + 1 / (β - 1))) ≤
          gdIter (fun x : ℝ => μ * x) α β x₀ k) ∧
      ¬ Filter.Tendsto (gdIter (fun x : ℝ => μ * x) α β x₀) Filter.atTop (nhds 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_417827.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_417827_R1
