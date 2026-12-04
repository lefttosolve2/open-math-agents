import OMAStatements.S_arxiv_2610_27814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_27814.main := by
  intro a b rLeft r rRight z l k _ _ h1 h2 t
  simp only [OMA.S_arxiv_2610_27814.companion, OMA.S_arxiv_2610_27814.cubic]
  linear_combination
    (a⁻¹ * rLeft * t ^ 2 + 2 * a⁻¹ * r * t ^ 2 - 2 * b⁻¹ * r * t ^ 2 - b⁻¹ * rRight * t ^ 2
      + r * t - 2 * z * t + (1 / 2) * l * t ^ 2 + (1 / 2) * k * t ^ 2) * h1
    + (3 * r * t ^ 2 + 3 * z * t ^ 2) * h2
