import OMAStatements.S_mo_69590

/-!
# Proof of OMA.S_mo_69590.main

Take `μ = Measure.dirac 0`. Any `AEMeasurable` map `f : ℝ → Icc 0 1` pushes `dirac 0` forward
to a measure `ν` giving mass at least `1` to `{f 0}` (`0 ∈ f ⁻¹' {f 0}`), whereas the restricted
Lebesgue measure `(volume : Measure ℝ).comap Subtype.val` assigns mass `0` to `{f 0}`,
contradicting `ν ≪ (volume : Measure ℝ).comap Subtype.val`.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨Measure.dirac (0 : ℝ), inferInstance, ?_⟩
  rintro ⟨f, ν, hmeas, hll, hmap⟩
  let y : Set.Icc (0 : ℝ) 1 := f 0
  have hvol0 : ((volume : Measure ℝ).comap Subtype.val) {y} = 0 := by
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs => (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      _ (measurableSet_singleton y)]
    simp
  have hν0 : ν {y} = 0 := hll hvol0
  have hν1 : 1 ≤ ν {y} := by
    rw [← hmap, Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton y)]
    calc (1 : ENNReal) = Measure.dirac (0 : ℝ) {0} := by simp
      _ ≤ Measure.dirac (0 : ℝ) (f ⁻¹' {y}) :=
        measure_mono (Set.singleton_subset_iff.mpr rfl)
  rw [hν0] at hν1
  simp at hν1
