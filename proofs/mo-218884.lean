import OMAStatements.S_mo_218884

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_218884.main := by
  intro n r a b _ hab hcover
  have hsubset : Set.Icc (-r) r ⊆ ⋃ i : Fin n, Set.Icc (a i) (b i) := by
    intro x hx
    have h₁ : 0 ≤ x+r := by linarith [hx.1]
    have h₂ : 0 ≤ r-x := by linarith [hx.2]
    obtain ⟨i,hi⟩ := hcover x 0 (by nlinarith [mul_nonneg h₁ h₂])
    exact Set.mem_iUnion.2 ⟨i,hi⟩
  have hmeasure := (measure_mono (μ := volume) hsubset).trans
    (measure_iUnion_le (μ := volume) (fun i : Fin n => Set.Icc (a i) (b i)))
  simp only [Real.volume_Icc, tsum_fintype] at hmeasure
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hab i))] at hmeasure
  have hsum : 0 ≤ ∑ i, (b i - a i) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hab i)
  have ht := (ENNReal.ofReal_le_ofReal_iff hsum).mp hmeasure
  linarith