import OMAStatements.S_mo_343166

open OMA.S_mo_343166 MeasureTheory Set Filter
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_343166.main := by
  intro μ hμ
  have hm : Measurable (fun p : unitInterval × unitInterval => edist p.1 p.2) := by fun_prop
  constructor
  · intro hz
    let π := μ.prod μ
    have hp : π.map Prod.fst = μ ∧ π.map Prod.snd = μ := by simp [π]
    have hle : (∫⁻ z, edist z.1 z.2 ∂π) ≤ maximalSelfCost μ :=
      le_iSup (fun π : {π : Measure (unitInterval × unitInterval) //
          π.map Prod.fst = μ ∧ π.map Prod.snd = μ} => ∫⁻ z, edist z.1 z.2 ∂π.1) ⟨π,hp⟩
    have h0 : (∫⁻ z, edist z.1 z.2 ∂π) = 0 := by
      rw [hz] at hle
      exact le_antisymm hle bot_le
    have hae := (lintegral_eq_zero_iff hm).mp h0
    have hprod : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x = y := by
      filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
      filter_upwards [hx] with y hy
      exact edist_eq_zero.mp hy
    obtain ⟨x,hx⟩ := hprod.exists
    have hmem : ∀ᵐ y ∂μ, y ∈ ({x}:Set unitInterval) := by
      filter_upwards [hx] with y hy
      exact hy.symm
    have hres := Measure.restrict_eq_self_of_ae_mem hmem
    have hmass : μ {x} = 1 := by
      have he := congrArg (fun ν : Measure unitInterval => ν univ) hres
      simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter, measure_univ] using he
    refine ⟨x,?_⟩
    rw [← hres, Measure.restrict_singleton, hmass, one_smul]
  · rintro ⟨x,rfl⟩
    refine le_antisymm ?_ bot_le
    refine iSup_le fun ⟨π,hfst,hsnd⟩ => ?_
    have h₁ : ∀ᵐ z ∂π, z.1 = x := by
      apply (ae_map_iff measurable_fst.aemeasurable (measurableSet_singleton x)).mp
      rw [hfst]
      exact ae_eq_dirac id
    have h₂ : ∀ᵐ z ∂π, z.2 = x := by
      apply (ae_map_iff measurable_snd.aemeasurable (measurableSet_singleton x)).mp
      rw [hsnd]
      exact ae_eq_dirac id
    apply le_of_eq
    apply (lintegral_eq_zero_iff hm).mpr
    filter_upwards [h₁,h₂] with z hz hz'
    simp [hz,hz']
