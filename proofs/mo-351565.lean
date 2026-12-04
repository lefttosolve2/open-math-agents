import OMAStatements.S_mo_351565

open MeasureTheory Set OMA.S_mo_351565
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351565.main) := by
  intro h
  let d : ℕ → ℝ := TopologicalSpace.denseSeq ℝ
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq ℝ
  have hnull : (volume : Measure ℝ) (range d) = 0 := (countable_range d).measure_zero _
  obtain ⟨U, hUsub, hUo, hUm⟩ := Set.exists_isOpen_lt_of_lt (μ := (volume : Measure ℝ))
    (range d) 1 (by rw [hnull]; exact zero_lt_one)
  have hUd : Dense U := hd.mono hUsub
  let f : ℝ → ℝ := U.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hUo.measurableSet
  obtain ⟨A, hA, hleft⟩ := h 1 zero_lt_one f hf
  have hnot : ¬ Ioc (0 : ℝ) 1 ⊆ U ∪ (A ∩ Icc 0 1) := by
    intro hs
    have hle := (measure_mono (μ := (volume : Measure ℝ)) hs).trans
      (measure_union_le U (A ∩ Icc 0 1))
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, hA, add_zero] at hle
    exact (not_le_of_gt hUm) hle
  obtain ⟨t, ht, hto⟩ := Set.not_subset.mp hnot
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have htu : t ∉ U := fun ht' => hto (Or.inl ht')
  have htA : t ∉ A := fun ht' => hto (Or.inr ⟨ht', hti⟩)
  obtain ⟨δ, hδ, N, hN, hclose⟩ := hleft t hti htA (1/2) (by norm_num)
  let I := Ioo (max 0 (t - δ)) t
  have hI : I.Nonempty := nonempty_Ioo.mpr (max_lt_iff.mpr ⟨ht.1, by linarith⟩)
  have hIo : IsOpen I := isOpen_Ioo
  have hIU : (I ∩ U).Nonempty := hUd.inter_open_nonempty I hIo hI
  have hp := (hIo.inter hUo).measure_pos (volume : Measure ℝ) hIU
  have hnsub : ¬ I ∩ U ⊆ N ∩ Icc 0 1 := by
    intro hs
    exact (not_le_of_gt hp) ((measure_mono hs).trans_eq hN)
  obtain ⟨s, hs, hso⟩ := Set.not_subset.mp hnsub
  have hsi : s ∈ Icc (0 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans hs.1.1.le, hs.1.2.le.trans ht.2⟩
  have hsN : s ∉ N := fun hs' => hso ⟨hs', hsi⟩
  have hlt := hclose s hsi ((le_max_right _ _).trans_lt hs.1.1) hs.1.2.le hsN
  change |U.indicator (fun _ => (1 : ℝ)) t - U.indicator (fun _ => (1 : ℝ)) s| < 1/2 at hlt
  rw [indicator_of_notMem htu, indicator_of_mem hs.2] at hlt
  norm_num at hlt
