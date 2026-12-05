import OMAStatements.S_arxiv_2503_04255

open OMA.S_arxiv_2503_04255

namespace OMA.P_arxiv_2503_04255
end OMA.P_arxiv_2503_04255

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  simp only [starPair, separable, Matrix.hadamard_apply]
  have key := MeasureTheory.integral_prod_mul (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (ν := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fun x => f i x * r j x) (fun x => g i x * u j x)
  refine Eq.trans ?_ key
  rw [MeasureTheory.Measure.volume_eq_prod]
  congr 1
  funext z
  ring
