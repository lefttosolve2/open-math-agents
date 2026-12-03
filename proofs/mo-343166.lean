import OMAStatements.S_mo_343166

open MeasureTheory OMA.S_mo_343166
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_343166.main := by
  intro μ _
  constructor
  · intro hzero
    let coupling : {π : Measure (unitInterval × unitInterval) //
        π.map Prod.fst = μ ∧ π.map Prod.snd = μ} := ⟨μ.prod μ, by simp, by simp⟩
    have hcost : ∫⁻ p, edist p.1 p.2 ∂(μ.prod μ) = 0 := by
      apply le_antisymm _ bot_le
      calc
        ∫⁻ p, edist p.1 p.2 ∂(μ.prod μ) ≤ maximalSelfCost μ :=
          le_iSup (fun π => ∫⁻ p, edist p.1 p.2 ∂π.1) coupling
        _ = 0 := hzero
    have hdiag : ∀ᵐ p ∂(μ.prod μ), p.1 = p.2 :=
      ((lintegral_eq_zero_iff measurable_edist).mp hcost).mono fun _ h => edist_eq_zero.mp h
    have halmost : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x = y := Measure.ae_ae_of_ae_prod hdiag
    obtain ⟨x, hx⟩ := halmost.exists
    have hmem : ∀ᵐ y ∂μ, y ∈ ({x} : Set unitInterval) :=
      hx.mono fun _ hy => Set.mem_singleton_iff.mpr hy.symm
    have hrestrict := Measure.restrict_eq_self_of_ae_mem hmem
    have hmass : μ {x} = 1 := by
      rw [← Measure.restrict_apply_univ, hrestrict, measure_univ]
    refine ⟨x, ?_⟩
    calc
      μ = μ.restrict {x} := hrestrict.symm
      _ = μ {x} • Measure.dirac x := Measure.restrict_singleton μ x
      _ = Measure.dirac x := by rw [hmass, one_smul]
  · rintro ⟨x, rfl⟩
    unfold maximalSelfCost
    apply le_antisymm _ bot_le
    refine iSup_le fun π => le_of_eq ((lintegral_eq_zero_iff measurable_edist).mpr ?_)
    have hx : ∀ᵐ y ∂Measure.dirac x, y = x := by simp
    have hfst : ∀ᵐ p ∂π.1, p.1 = x := by
      apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton x)).mp
      rw [π.2.1]
      exact hx
    have hsnd : ∀ᵐ p ∂π.1, p.2 = x := by
      apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton x)).mp
      rw [π.2.2]
      exact hx
    filter_upwards [hfst, hsnd] with p h1 h2
    simp [h1, h2]
