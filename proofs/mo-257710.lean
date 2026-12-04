import OMAStatements.S_mo_257710

open OMA.S_mo_257710 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_257710.main := by
  classical
  intro X Y m f hf
  letI : MeasurableSpace Y := m
  letI : MeasurableSpace X := m.comap f
  let Q := Quotient (fiberRelation f)
  let q : X → Q := Quotient.mk _
  letI : MeasurableSpace Q := (m.comap f).map q
  have hmf : Measurable f := comap_measurable _
  have hbij : Function.Bijective (fiberMap f) := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact fun h => Quotient.sound h
    · intro y
      obtain ⟨x, hx⟩ := hf y
      exact ⟨q x, hx⟩
  let e := Equiv.ofBijective (fiberMap f) hbij
  refine ⟨?_, ?_, ?_⟩
  · have hem : Measurable e := by
      intro s hs
      change MeasurableSet (f ⁻¹' s)
      exact hmf hs
    have hem' : Measurable e.symm := by
      intro s hs
      change MeasurableSet (q ⁻¹' s) at hs
      obtain ⟨t, ht, hts⟩ := MeasurableSpace.measurableSet_comap.mp hs
      have heq : e.symm ⁻¹' s = t := by
        ext y
        obtain ⟨x, rfl⟩ := hf y
        change e.symm (e (q x)) ∈ s ↔ f x ∈ t
        rw [e.symm_apply_apply]
        exact (Set.ext_iff.mp hts x).symm
      rwa [heq]
    exact ⟨{ toEquiv := e, measurable_toFun := hem, measurable_invFun := hem' }, rfl⟩
  · intro μ ν
    constructor
    · intro h s hs
      rw [← Measure.map_apply hmf hs, h]
    · intro h
      apply Measure.ext
      intro s hs
      rw [Measure.map_apply hmf hs, h s hs]
  · intro ν
    let g : Y → X := fun y => (hf y).choose
    have hfg : f ∘ g = id := funext fun y => (hf y).choose_spec
    have hmg : Measurable g := measurable_comap_iff.mpr (hfg.symm ▸ measurable_id)
    refine ⟨ν.map g, ?_, ?_⟩
    · change (ν.map g).map f = ν
      rw [Measure.map_map hmf hmg, hfg, Measure.map_id]
    · intro μ hμ
      change μ.map f = ν at hμ
      apply Measure.ext
      intro s hs
      obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
      rw [← Measure.map_apply hmf ht, hμ, Measure.map_apply hmg hs]
      have heq : g ⁻¹' (f ⁻¹' t) = t := by
        rw [← Set.preimage_comp, hfg, Set.preimage_id]
      rw [heq]
