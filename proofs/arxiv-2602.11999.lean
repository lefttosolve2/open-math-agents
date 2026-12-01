import OMAStatements.S_arxiv_2602_11999

open MeasureTheory OMA.S_arxiv_2602_11999

private theorem swappedIntegral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (k : X × Y → ℝ) (l : Y × X → ℝ) (h : ∀ z, k z = -l z.swap) :
    (∫ z, k z ∂μ.prod ν) = -(∫ z, l z ∂ν.prod μ) := by
  simp_rw [h, integral_neg, integral_prod_swap]

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_11999.main := by
  intro I _ X _ μ μ' _ _ k h _
  let a i j := differencePairing (μ i) (μ' i) (μ j) (μ' j) (k i j)
  have ha (i j : I) : a i j = -a j i := by
    dsimp [a, differencePairing]
    rw [swappedIntegral (μ i) (μ j) _ _ (h i j),
        swappedIntegral (μ i) (μ' j) _ _ (h i j),
        swappedIntegral (μ' i) (μ j) _ _ (h i j),
        swappedIntegral (μ' i) (μ' j) _ _ (h i j)]
    ring
  change (∑ i, ∑ j, a i j) = 0
  have heq : (∑ i, ∑ j, a i j) = -(∑ i, ∑ j, a i j) := by
    calc
      (∑ i, ∑ j, a i j) = ∑ i, ∑ j, -a j i :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ha i j
      _ = ∑ i, ∑ j, -a i j := Finset.sum_comm
      _ = -(∑ i, ∑ j, a i j) := by simp only [Finset.sum_neg_distrib]
  linarith
