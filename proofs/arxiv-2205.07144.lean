import OMAStatements.S_arxiv_2205_07144
import Mathlib

/-!
From `exp (-α) ≥ 1 - α` and `q₀ ≥ 0` we get `q₁ - q₀ ≥ -α q₀`, so
`(q₁ - q₀) ρ / 2 ≥ -(α ρ) q₀ / 2 ≥ -q₀ / 4`, and `q₀ - q₀ / 4 ≥ q₀ / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144.main := by
  intro α ρ q₀ q₁ _ _ hρ0 _ hαρ hq₀ hlow _
  have hexp : 1 - α ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    linarith
  have h1 : (1 - α) * q₀ ≤ q₁ := le_trans (mul_le_mul_of_nonneg_right hexp hq₀) hlow
  have h2 : -(α * q₀) ≤ q₁ - q₀ := by linarith
  have h3 : -(α * q₀) * ρ ≤ (q₁ - q₀) * ρ := mul_le_mul_of_nonneg_right h2 hρ0
  have h4 : α * ρ * q₀ ≤ 1 / 2 * q₀ := mul_le_mul_of_nonneg_right hαρ hq₀
  have h5 : -(α * q₀) * ρ = -(α * ρ * q₀) := by ring
  show q₀ / 2 ≤ (q₁ - q₀) * ρ / 2 + q₀
  linarith
