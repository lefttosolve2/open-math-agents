import OMAStatements.S_mo_218884

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b hr hab hcov
  have hsub : Set.Icc (-r) r ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), Set.Icc (a i) (b i) := by
    intro x hx
    have hxy : x ^ 2 + (0 : ℝ) ^ 2 ≤ r ^ 2 := by
      have : x ^ 2 ≤ r ^ 2 := by nlinarith [hx.1, hx.2]
      linarith
    obtain ⟨i, hi1, hi2⟩ := hcov x 0 hxy
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi1, hi2⟩
  have hmeas : volume (Set.Icc (-r) r) ≤ ∑ i : Fin n, volume (Set.Icc (a i) (b i)) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  rw [Real.volume_Icc] at hmeas
  simp_rw [Real.volume_Icc] at hmeas
  have hsum : (∑ i : Fin n, ENNReal.ofReal (b i - a i)) = ENNReal.ofReal (∑ i : Fin n, (b i - a i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro i _
    linarith [hab i]
  rw [hsum, ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => by linarith [hab i])] at hmeas
  linarith
