import OMAStatements.S_mo_218884

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcover
  -- Project the covering onto the horizontal diameter.
  have hsub : Set.Icc (-r) r ⊆ ⋃ i, Set.Icc (a i) (b i) := by
    intro x hx
    have hdisk : x ^ 2 + (0 : ℝ) ^ 2 ≤ r ^ 2 := by
      have hleft : 0 ≤ r + x := by linarith [hx.1]
      have h := mul_nonneg (sub_nonneg.mpr hx.2) hleft
      nlinarith
    rcases hcover x 0 hdisk with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hw : ∀ i, 0 ≤ b i - a i := fun i => sub_nonneg.mpr (hab i)
  have hμ := (measure_mono (μ := volume) hsub).trans
    (measure_iUnion_fintype_le (μ := volume) (fun i => Set.Icc (a i) (b i)))
  simp only [Real.volume_Icc] at hμ
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i)] at hμ
  have h := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hw i)).mp hμ
  linarith
