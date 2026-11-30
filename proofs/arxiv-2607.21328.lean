import OMAStatements.S_arxiv_2607_21328
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_21328.main := by
  intro R _ Δ δ p q h1 h2 L K M₁ M₂ L₁ L₂
  have e1 : Δ * (δ * (p + q)) = p + q := by rw [← mul_assoc, h1, one_mul]
  have e2 : (p - q) * δ * Δ = p - q := by rw [mul_assoc, h2, mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L, K, M₁, M₂, L₁, L₂, OMA.S_arxiv_2607_21328.linearization,
      OMA.S_arxiv_2607_21328.correction, Matrix.mul_apply, Fin.sum_univ_two, e1, e2] <;>
    noncomm_ring
