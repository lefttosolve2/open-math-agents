import OMAStatements.S_arxiv_2503_04255

open MeasureTheory OMA.S_arxiv_2503_04255

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_04255.main := by
  intro f g r u
  ext i j
  simp only [Matrix.hadamard_apply, starPair, separable]
  calc
    (∫ z : ℝ × ℝ, (f i z.1 * g i z.2) * (r j z.1 * u j z.2)) =
        ∫ z : ℝ × ℝ, (f i z.1 * r j z.1) * (g i z.2 * u j z.2) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z => mul_mul_mul_comm _ _ _ _
    _ = (∫ x, f i x * r j x) * (∫ y, g i y * u j y) := by
      rw [Measure.volume_eq_prod]
      exact integral_prod_mul (fun x => f i x * r j x) (fun y => g i y * u j y)
