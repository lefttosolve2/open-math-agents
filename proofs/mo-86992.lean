import OMAStatements.S_mo_86992

open Set MeasureTheory ProbabilityTheory Cardinal OMA.S_mo_86992
open scoped Cardinal

namespace OMA.X_mo_86992

theorem nonborel : ∃ S : Set I, ¬ MeasurableSet S := by
  by_contra! h
  obtain ⟨B, hB, _, hb⟩ := TopologicalSpace.exists_countable_basis I
  have hmc : #{S : Set I | MeasurableSet S} ≤ 𝔠 := by
    have hbe : (inferInstance : MeasurableSpace I) = MeasurableSpace.generateFrom B := calc
      _ = borel I := BorelSpace.measurable_eq
      _ = _ := hb.borel_eq_generateFrom
    have hc := MeasurableSpace.cardinal_measurableSet_le_continuum
      ((le_aleph0_iff_set_countable.mpr hB).trans aleph0_le_continuum)
    exact Eq.mp (congrArg (fun m : MeasurableSpace I => #{S : Set I | @MeasurableSet I m S} ≤ 𝔠)
      hbe.symm) hc
  have he : {S : Set I | MeasurableSet S} = Set.univ := eq_univ_of_forall h
  rw [he, mk_univ, mk_set] at hmc
  have hi : #I = 𝔠 := mk_Ioo_real (by norm_num)
  exact (not_le_of_gt (cantor (#I))) (hi ▸ hmc)

theorem leb_eq (S : Set I) (hS : MeasurableSet S) : leb S = volume (Subtype.val '' S) :=
  Measure.comap_apply _ Subtype.val_injective
    (fun s hs => (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.mpr hs)
    _ hS

end OMA.X_mo_86992

open OMA.X_mo_86992

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86992.main) := by
  intro h
  classical
  obtain ⟨S, hS⟩ := nonborel
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  let ρ (y x : I) : ℝ := if x = t ∧ y ∈ S then 2 else 1
  letI : IsProbabilityMeasure leb := ⟨by
    rw [leb_eq univ MeasurableSet.univ, image_univ, Subtype.range_coe, Real.volume_Ioo]
    norm_num⟩
  let κ : Kernel I I := Kernel.const I leb
  have hmeas (y : I) : Measurable (ρ y) := by
    by_cases hy : y ∈ S
    · have he : ρ y = ({t} : Set I).piecewise (fun _ => 2) (fun _ => 1) := by
        funext x
        simp [ρ, hy, Set.piecewise]
      rw [he]
      exact Measurable.piecewise (measurableSet_singleton _) measurable_const measurable_const
    · simpa [ρ, hy] using (measurable_const (a := (1 : ℝ)) : Measurable (fun _ : I => (1 : ℝ)))
  have hden (y : I) : κ y = leb.withDensity (fun x => ENNReal.ofReal (ρ y x)) := by
    change leb = _
    have ht : leb {t} = 0 := by
      rw [leb_eq _ (measurableSet_singleton _), image_singleton, measure_singleton]
    have hae : (fun x => ENNReal.ofReal (ρ y x)) =ᵐ[leb] fun _ => 1 := by
      have hne : ∀ᵐ x ∂leb, x ≠ t := by
        change leb {x | ¬ x ≠ t} = 0
        simpa using ht
      filter_upwards [hne] with x hx
      simp [ρ, hx]
    rw [withDensity_congr_ae hae]
    exact (withDensity_one (μ := leb)).symm
  have hρ := h leb (leb.compProd κ) κ ρ inferInstance inferInstance inferInstance rfl
    (fun y => ⟨hmeas y, fun x => by unfold ρ; split <;> norm_num, hden y⟩)
  have hslice : Measurable (fun y => ρ y t) :=
    hρ.comp (measurable_id.prodMk measurable_const)
  have he : S = (fun y => ρ y t) ⁻¹' ({(2 : ℝ)} : Set ℝ) := by
    ext y
    by_cases hy : y ∈ S <;> norm_num [ρ, hy]
  exact hS (he ▸ hslice (measurableSet_singleton _))
