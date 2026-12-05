import OMAStatements.S_arxiv_2205_07144
import Mathlib

/-!
Since `exp (-α) ≥ 1 - α` we get `q₁ ≥ (1 - α) q₀`, so `(q₁ - q₀) ρ ≥ -α ρ q₀ ≥ -q₀ / 2`, and the
left-hand side is at least `3 q₀ / 4 ≥ q₀ / 2`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_07144.main := by
  intro α ρ q₀ q₁ _ _ hρ _ hαρ hq hlow _
  have h1 : 1 - α ≤ Real.exp (-α) := by
    have h := Real.add_one_le_exp (-α)
    linarith
  have h2 : (1 - α) * q₀ ≤ q₁ := le_trans (mul_le_mul_of_nonneg_right h1 hq) hlow
  have h3 : 0 ≤ (q₁ - (1 - α) * q₀) * ρ := mul_nonneg (by linarith) hρ
  have h4 : α * ρ * q₀ ≤ 1 / 2 * q₀ := mul_le_mul_of_nonneg_right hαρ hq
  have h5 : (q₁ - (1 - α) * q₀) * ρ = (q₁ - q₀) * ρ + α * ρ * q₀ := by ring
  rw [h5] at h3
  have h6 : (q₁ - q₀) * ρ / 2 = (q₁ - q₀) * ρ * (1 / 2) := by ring
  rw [ge_iff_le, h6]
  linarith
