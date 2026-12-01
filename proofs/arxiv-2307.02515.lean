import OMAStatements.S_arxiv_2307_02515
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hw hx hy hz ε hε
  have hδ : 0 < ε / (3 * C) := by positivity
  have hxy := Order.Ideal.sup_mem (hx _ hδ) (hy _ hδ)
  have hxyz := Order.Ideal.sup_mem hxy (hz _ hδ)
  refine I.lower ?_ hxyz
  intro n hn
  have hn' : ε < ‖w n - w₀‖ := hn
  by_contra hcon
  have h1 : ‖x n - x₀‖ ≤ ε / (3 * C) := not_lt.mp fun h => hcon (Or.inl (Or.inl h))
  have h2 : ‖y n - y₀‖ ≤ ε / (3 * C) := not_lt.mp fun h => hcon (Or.inl (Or.inr h))
  have h3 : ‖z n - z₀‖ ≤ ε / (3 * C) := not_lt.mp fun h => hcon (Or.inr h)
  have h := hw n
  have hle : C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖) ≤ C * (3 * (ε / (3 * C))) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith
  have e : C * (3 * (ε / (3 * C))) = ε := by
    field_simp
  linarith
