import OMAStatements.S_mo_419275
import Mathlib
open MeasureTheory ProbabilityTheory in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hW _ _
  refine ⟨fun t => stronglyMeasurable_const, fun t ω => rfl, ?_⟩
  intro h
  have h1 := h 1
  have hle : (Filtration.natural (m := inferInstance) (OMA.S_mo_419275.zeroProcess Ω)
      (fun _ => stronglyMeasurable_const)) 1 ≤ ⊥ := by
    refine iSup₂_le ?_
    intro j _
    show MeasurableSpace.comap (fun _ : Ω => (0:ℝ)) _ ≤ ⊥
    rw [MeasurableSpace.comap_const]
  have h2 : StronglyMeasurable[⊥] (W 1) := h1.mono hle
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.1 h2
  have hlaw := (hW.hasLaw_eval 1).map_eq
  rw [hc, Measure.map_const, measure_univ, one_smul] at hlaw
  have hac := gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
  have h0 : gaussianReal 0 1 {c} = 0 := hac (Real.volume_singleton)
  rw [← hlaw] at h0
  simp at h0
