import OMAStatements.S_arxiv_2503_04255
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  simp only [OMA.S_arxiv_2503_04255.starPair, OMA.S_arxiv_2503_04255.separable,
    Matrix.hadamard_apply]
  have h := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ)) (fun x => (f i : ℝ → ℝ) x * (r j : ℝ → ℝ) x)
    (fun y => (g i : ℝ → ℝ) y * (u j : ℝ → ℝ) y)
  rw [← h]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  ring
