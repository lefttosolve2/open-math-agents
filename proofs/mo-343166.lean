import OMAStatements.S_mo_343166
open MeasureTheory
open scoped ENNReal
lemma mo_dirac_of_ae (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (x : unitInterval) (h : ∀ᵐ y ∂μ, y = x) : μ = Measure.dirac x := by
  calc
    μ = μ.map id := (Measure.map_id).symm
    _ = μ.map (fun _ => x) := Measure.map_congr h
    _ = Measure.dirac x := by simp

lemma mo_prod_zero (μ : Measure unitInterval) [IsProbabilityMeasure μ]
    (h : (∫⁻ p : unitInterval × unitInterval, edist p.1 p.2 ∂μ.prod μ) = 0) :
    ∃ x, μ = Measure.dirac x := by
  have he : ∀ᵐ p : unitInterval × unitInterval ∂μ.prod μ, p.1 = p.2 := by
    have hz := (lintegral_eq_zero_iff (measurable_fst.edist measurable_snd)).mp h
    filter_upwards [hz] with p hp
    exact edist_eq_zero.mp hp
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod he).exists
  exact ⟨x, mo_dirac_of_ae μ x (hx.mono fun y hy => hy.symm)⟩

lemma mo_coupling_zero (x : unitInterval) (π : Measure (unitInterval × unitInterval))
    (hf : π.map Prod.fst = Measure.dirac x) (hs : π.map Prod.snd = Measure.dirac x) :
    (∫⁻ p : unitInterval × unitInterval, edist p.1 p.2 ∂π) = 0 := by
  have hxf : ∀ᵐ p ∂π, p.1 = x := by
    apply ae_of_ae_map (μ := π) (p := fun y => y = x) measurable_fst.aemeasurable
    rw [hf]
    simp
  have hxs : ∀ᵐ p ∂π, p.2 = x := by
    apply ae_of_ae_map (μ := π) (p := fun y => y = x) measurable_snd.aemeasurable
    rw [hs]
    simp
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hxf, hxs] with p hp hq
  simp [hp, hq]

theorem OMA.solution : type_of% @OMA.S_mo_343166.main := by
  intro μ inst
  constructor
  · intro h
    apply mo_prod_zero μ
    apply le_antisymm _ zero_le
    calc
      (∫⁻ p : unitInterval × unitInterval, edist p.1 p.2 ∂μ.prod μ) ≤
          OMA.S_mo_343166.maximalSelfCost μ :=
        le_iSup_of_le ⟨μ.prod μ, by simp⟩ le_rfl
      _ = 0 := h
  · rintro ⟨x, rfl⟩
    apply le_antisymm _ zero_le
    apply iSup_le
    intro π
    exact le_of_eq (mo_coupling_zero x π.1 π.2.1 π.2.2)
