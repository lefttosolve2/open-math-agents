import OMAStatements.S_arxiv_2503_04255

open OMA.S_arxiv_2503_04255 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  change (∫ z : ℝ × ℝ, (f i z.1 * g i z.2) * (r j z.1 * u j z.2)) = _
  calc
    _ = ∫ z : ℝ × ℝ, (f i z.1 * r j z.1) * (g i z.2 * u j z.2) := by
      congr 1
      funext z
      ring
    _ = _ := integral_prod_mul (fun x => f i x * r j x) (fun y => g i y * u j y)
