import OMAStatements.S_mo_69590
import Mathlib

-- Credit: @Oceanswave

/-!
The Dirac probability measure `Measure.dirac (0 : ℝ)` on `ℝ` cannot be pushed
forward by any `AEMeasurable` map `f : ℝ → Set.Icc (0 : ℝ) 1` to a measure
absolutely continuous with respect to `volume.comap Subtype.val`: the singleton
`{f 0}` has measure `0` under `volume.comap Subtype.val`, hence measure `0`
under `ν`, whereas `(Measure.dirac 0).map f {f 0} = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_69590.main := by
  refine ⟨MeasureTheory.Measure.dirac (0 : ℝ), inferInstance, ?_⟩
  rintro ⟨f, ν, hf, habs, hmap⟩
  have hIcc : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hzero : ((MeasureTheory.volume : MeasureTheory.Measure ℝ).comap Subtype.val) {f 0} = 0 :=
    (comap_subtype_coe_apply hIcc MeasureTheory.volume {f 0}).trans <| by
      rw [Set.image_singleton, Real.volume_singleton]
  have hν : ν {f 0} = 0 := habs hzero
  have hdirac : (MeasureTheory.Measure.dirac (0 : ℝ)).map f {f 0} = 1 := by
    rw [MeasureTheory.Measure.map_apply_of_aemeasurable hf (measurableSet_singleton (f 0))]
    exact MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_preimage.mpr (Set.mem_singleton (f 0)))
  rw [hmap, hν] at hdirac
  exact zero_ne_one hdirac
