import OMAStatements.S_mo_241862
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_241862.main := by
  intro Ω _ P Q _ X hX t ht Y hY Pt Qt PY QY hac hex
  obtain ⟨f, hf, hfP⟩ := hex
  obtain ⟨g, hg, rfl⟩ := hf.exists_eq_measurable_comp
  have hm := hY.comap_le
  have hPt : ∀ B, MeasurableSet B → Pt (Y ⁻¹' B) = P (Y ⁻¹' B) := fun B hB =>
    trim_measurableSet_eq hm ⟨B, hB, rfl⟩
  have hPY : PY = QY.withDensity g := by
    ext B hB
    have hs : MeasurableSet[MeasurableSpace.comap Y inferInstance] (Y ⁻¹' B) := ⟨B, hB, rfl⟩
    rw [Measure.map_apply hY hB, ← hPt B hB, ← hfP, withDensity_apply _ hs,
      setLIntegral_trim hm hf hs, withDensity_apply _ hB, setLIntegral_map hB hg hY]
    rfl
  have hac2 : PY ≪ QY := by rw [hPY]; exact withDensity_absolutelyContinuous _ _
  have hdec : PY.HaveLebesgueDecomposition QY := by
    rw [hPY]; exact Measure.haveLebesgueDecomposition_withDensity QY hg
  have h3 : QY.withDensity (PY.rnDeriv QY) = PY := Measure.withDensity_rnDeriv_eq PY QY hac2
  refine ⟨fun B hB => ⟨Measure.map_apply hY hB, Measure.map_apply hY hB⟩, hac2, h3, ?_⟩
  have hPYfin : PY Set.univ ≠ ⊤ := by
    simp only [PY]; rw [Measure.map_apply hY MeasurableSet.univ]; exact measure_ne_top _ _
  have hfin1 : ∫⁻ x, g x ∂QY ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hPY]; exact hPYfin
  have h1 : g =ᵐ[QY] PY.rnDeriv QY :=
    (withDensity_eq_iff hg.aemeasurable (Measure.measurable_rnDeriv _ _).aemeasurable hfin1).1
      (hPY.symm.trans h3.symm)
  have h1' : ∀ᵐ ω ∂Q, g (Y ω) = PY.rnDeriv QY (Y ω) := ae_of_ae_map hY.aemeasurable h1
  have hdec2 : Pt.HaveLebesgueDecomposition Qt := by
    rw [← hfP]; exact Measure.haveLebesgueDecomposition_withDensity Qt hf
  have h4 : Qt.withDensity (Pt.rnDeriv Qt) = Pt := Measure.withDensity_rnDeriv_eq Pt Qt hac
  have hfin2 : ∫⁻ x, (g ∘ Y) x ∂Qt ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hfP]
    have := hPt Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ] at this
    rw [this]; exact measure_ne_top _ _
  have h2 : g ∘ Y =ᵐ[Qt] Pt.rnDeriv Qt :=
    (withDensity_eq_iff hf.aemeasurable (Measure.measurable_rnDeriv _ _).aemeasurable hfin2).1
      (hfP.trans h4.symm)
  have h2' := ae_eq_of_ae_eq_trim h2
  filter_upwards [h2', h1'] with ω hω1 hω2
  rw [← hω1]; exact hω2
