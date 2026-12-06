import OMAStatements.S_mo_164751

-- Problem: mo-164751
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_164751.main := by
  intro Y X _ _ _ _ ν _ μ _ κ _
  have hid : μ.map (fun x : Y × X => (x.1, x.2)) = μ := by
    have h0 : (fun x : Y × X => (x.1, x.2)) = id := rfl
    rw [h0, MeasureTheory.Measure.map_id]
  have key := ProbabilityTheory.condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ)
    (Prod.fst : Y × X → Y) (Y := (Prod.snd : Y × X → X)) measurable_snd.aemeasurable κ
  rw [hid] at key
  refine ⟨MeasureTheory.Measure.fst_compProd ν κ, ?_⟩
  constructor
  · intro h
    have hfst : μ.fst = ν := by rw [← h, MeasureTheory.Measure.fst_compProd]
    refine ⟨hfst, ?_⟩
    have hm : μ.map Prod.fst = ν := hfst
    rw [hm] at key
    exact key.2 h.symm
  · rintro ⟨hfst, hc⟩
    have hm : μ.map Prod.fst = ν := hfst
    rw [hm] at key
    exact (key.1 hc).symm
