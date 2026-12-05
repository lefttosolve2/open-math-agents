import OMAStatements.S_arxiv_2302_01156
import Mathlib

/-! The diagonal covariance calculation in A. P. Todino, equation (2.2). -/
open OMA.S_arxiv_2302_01156 MeasureTheory
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_01156.main := by
  classical
  intro Ω _ μ _ T a n _ hint hcov x y
  let B := Finset.Icc a n
  have expand (ω : Ω) :
      bandField T a n x ω * bandField T a n y ω =
        normalization a n ^ 2 * ∑ i ∈ B, ∑ j ∈ B, T i x ω * T j y ω := by
    simp only [bandField, B, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  simp_rw [expand]
  rw [integral_const_mul, integral_finsetSum B (fun i _ =>
    integrable_finsetSum B (fun j _ => hint i j x y))]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum B (fun j _ => hint i j x y)]
  simp [hcov, hi]
