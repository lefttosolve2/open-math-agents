import OMAStatements.S_mo_218884

-- Credit: @Oceanswave
/-! Direct proof of `mo-218884`: parallel-plank disk covering inequality via subadditivity of Lebesgue measure on `[-r, r]`. -/

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b _ hab hcov
  have hsub : Set.Icc (-r) r ⊆ ⋃ i, Set.Icc (a i) (b i) := fun x hx => by
    rcases hcov x 0 (by nlinarith [hx.1, hx.2]) with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hvol : ENNReal.ofReal (2 * r) ≤ ENNReal.ofReal (∑ i, (b i - a i)) := by
    calc ENNReal.ofReal (2 * r)
        = MeasureTheory.volume (Set.Icc (-r) r) := by rw [Real.volume_Icc]; congr 1; ring
      _ ≤ MeasureTheory.volume (⋃ i, Set.Icc (a i) (b i)) := MeasureTheory.measure_mono hsub
      _ ≤ ∑ i, MeasureTheory.volume (Set.Icc (a i) (b i)) := MeasureTheory.measure_iUnion_fintype_le _ _
      _ = ∑ i, ENNReal.ofReal (b i - a i) := by simp_rw [Real.volume_Icc]
      _ = ENNReal.ofReal (∑ i, (b i - a i)) := (ENNReal.ofReal_sum_of_nonneg fun i _ => sub_nonneg.mpr (hab i)).symm
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hab i))).mp hvol
