import OMAStatements.S_mo_218884

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcov
  have hsub : Set.Icc (-r) r ⊆ ⋃ i : Fin n, Set.Icc (a i) (b i) := by
    intro x hx
    have hxy : x ^ 2 + (0 : ℝ) ^ 2 ≤ r ^ 2 := by nlinarith [hx.1, hx.2]
    obtain ⟨i, hi1, hi2⟩ := hcov x 0 hxy
    exact Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩
  have hvol : MeasureTheory.volume (Set.Icc (-r) r) ≤
      ∑ i : Fin n, MeasureTheory.volume (Set.Icc (a i) (b i)) := by
    calc
      MeasureTheory.volume (Set.Icc (-r) r)
          ≤ MeasureTheory.volume (⋃ i : Fin n, Set.Icc (a i) (b i)) :=
        MeasureTheory.measure_mono hsub
      _ ≤ ∑' i : Fin n, MeasureTheory.volume (Set.Icc (a i) (b i)) :=
        MeasureTheory.measure_iUnion_le _
      _ = ∑ i : Fin n, MeasureTheory.volume (Set.Icc (a i) (b i)) := tsum_fintype _
  simp only [Real.volume_Icc] at hvol
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))] at hvol
  have hle := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hab i))).mp hvol
  linarith
