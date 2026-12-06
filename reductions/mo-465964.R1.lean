import OMAStatements.S_mo_465964

-- Reduction mo-465964.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_465964_R1

open OMA.S_mo_465964

def H1 : Prop := -- Part 1: Exact boundary curve on I₁ = (0, π/4) × (0, π/2)
    (∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ∀ y ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sin y * |Real.sin x| ≤ Real.sin y * |Real.cos x| ∧
      (Real.cos y ≥ Real.sin y * Real.cos x ↔ y ≤ Real.arctan (1 / Real.cos x)) ∧
      Real.arctan (1 / Real.cos x) = Real.pi / 2 - Real.arctan (Real.cos x))

def H2 : Prop := -- Part 2: Exact reduction via octahedral symmetry to a smooth 1D integral
    (∀ κ : ℝ, expTrigIntegral κ =
      48 * ∫ x in (0 : ℝ)..(Real.pi / 4),
        ∫ u in (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))..(1 : ℝ), Real.exp (κ * u))

def H3 : Prop := (∀ κ : ℝ, κ ≠ 0 →
      expTrigIntegral κ =
        (48 / κ) * ∫ x in (0 : ℝ)..(Real.pi / 4),
          (Real.exp κ - Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))) ∧
      expTrigIntegral κ =
        (12 * Real.pi / κ) * Real.exp κ -
          (48 / κ) * ∫ x in (0 : ℝ)..(Real.pi / 4),
            Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2)))

def H4 : Prop := -- Part 3: Exact Fubini / u-slice representation
    (∀ κ : ℝ, expTrigIntegral κ =
      12 * Real.pi * (∫ u in (1 / Real.sqrt 2)..(1 : ℝ), Real.exp (κ * u)) +
      48 * (∫ u in (1 / Real.sqrt 3)..(1 / Real.sqrt 2),
        (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u))) ∧ -- Part 4: Convergent power series and exact closed-form first three moments
    (∀ κ : ℝ, HasSum (fun n : ℕ => seriesCoeff n / (n.factorial : ℝ) * κ ^ n)
      (expTrigIntegral κ)) ∧ seriesCoeff 0 = 4 * Real.pi ∧ expTrigIntegral 0 = 4 * Real.pi ∧ seriesCoeff 1 = 12 * Real.sqrt 2 * Real.arctan (1 / Real.sqrt 2) ∧ seriesCoeff 2 = 4 * Real.pi / 3 + 8 / Real.sqrt 3 ∧ -- Part 5: Sharp elementary two-sided bounds for κ ≥ 0
    (∀ κ : ℝ, 0 ≤ κ →
      4 * Real.pi * Real.exp (κ / Real.sqrt 3) ≤ expTrigIntegral κ ∧
      expTrigIntegral κ ≤ 4 * Real.pi * Real.exp κ)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_465964.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_465964_R1
