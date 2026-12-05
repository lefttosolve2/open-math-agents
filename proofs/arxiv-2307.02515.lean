import OMAStatements.S_arxiv_2307_02515
import Mathlib

/-!
Fix `ε > 0` and put `δ = ε / (3 * C)`. If `ε < ‖w n - w₀‖` then one of `‖x n - x₀‖`, `‖y n - y₀‖`,
`‖z n - z₀‖` exceeds `δ`, otherwise the bound gives `‖w n - w₀‖ ≤ C * (3 * δ) = ε`. So the exceptional set
of `w` is contained in the union of three sets of the ideal, hence belongs to it.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_02515.main := by
  intro X _ I _ w x y z w₀ x₀ y₀ z₀ C hC hw hx hy hz ε hε
  have hC0 : C ≠ 0 := hC.ne'
  have hδ : 0 < ε / (3 * C) := by positivity
  refine I.lower ?_ (I.sup_mem (I.sup_mem (hx _ hδ) (hy _ hδ)) (hz _ hδ))
  intro n hn
  have hn' : ε < ‖w n - w₀‖ := hn
  by_contra hcon
  have hx' : ‖x n - x₀‖ ≤ ε / (3 * C) := by
    by_contra h
    exact hcon (Or.inl (Or.inl (not_le.mp h)))
  have hy' : ‖y n - y₀‖ ≤ ε / (3 * C) := by
    by_contra h
    exact hcon (Or.inl (Or.inr (not_le.mp h)))
  have hz' : ‖z n - z₀‖ ≤ ε / (3 * C) := by
    by_contra h
    exact hcon (Or.inr (not_le.mp h))
  have hb := hw n
  have h1 : C * (‖x n - x₀‖ + ‖y n - y₀‖ + ‖z n - z₀‖) ≤ C * (3 * (ε / (3 * C))) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    linarith
  have he : C * (3 * (ε / (3 * C))) = ε := by field_simp
  linarith
