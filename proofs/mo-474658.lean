import OMAStatements.S_mo_474658
import Mathlib

open OMA.S_mo_474658 Set Filter MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_474658.main := by
  intro _ _ _ _ hm μ₀ K
  refine ⟨fun n => measurable_const, Eventually.of_forall fun s => tendsto_const_nhds, ?_⟩
  rintro ⟨Ω, m, Q, hQ, Y, B, Kstar, hY, hB, hKm, hK, hconv⟩
  let _ : MeasurableSpace (ProbabilityMeasure Paths) := borel _
  have _ : BorelSpace (ProbabilityMeasure Paths) := ⟨rfl⟩
  have hX : ∀ n, ∀ᵐ ω ∂Q, Kstar n (fun i => Y ω i.val) = μ₀ := fun n => by
    have hms : MeasurableSet {x : ProbabilityMeasure Paths | x ≠ μ₀} :=
      (measurableSet_singleton μ₀).compl
    have h1 := (hK n).measure_eq hms
    rw [Measure.map_apply measurable_const hms] at h1
    have h2 : (fun s : ℕ → unitInterval => K n (fun i => s i.val)) ⁻¹' {x | x ≠ μ₀} = ∅ := by
      ext s; simp [K]
    rw [h2, measure_empty] at h1
    rw [ae_iff]
    simpa using h1
  obtain ⟨ω, hω1, hω2⟩ := ((ae_all_iff.2 hX).and (ae_all_iff.2 fun k : ℕ => hconv (1 / ((k : ℝ) + 1)) (by positivity))).exists
  have hz : ∀ k : ℕ, (μ₀ : Measure Paths) {f | 1 / ((k : ℝ) + 1) < dist f (B ω)} = 0 := fun k =>
    tendsto_nhds_unique tendsto_const_nhds (by simpa only [hω1] using hω2 k)
  have hne : ∀ᵐ f ∂(μ₀ : Measure Paths), f = B ω := by
    filter_upwards [ae_all_iff.2 fun k : ℕ => measure_eq_zero_iff_ae_notMem.1 (hz k)] with f hf
    exact eq_of_forall_dist_le fun ε hε => let ⟨k, hk⟩ := exists_nat_one_div_lt hε; (not_lt.1 (hf k)).trans hk.le
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1 / 4) (by norm_num)
  obtain ⟨z, h6, h7⟩ := ((Set.Subsingleton.measure_zero (s := {z | bridgePath z = B ω}) (fun a ha b hb => by
      simpa [bridgePath] using congrArg (fun p : Paths => p.1 0) (ha.trans hb.symm)) (gaussianReal 0 (1 / 4)) |> measure_eq_zero_iff_ae_notMem.1).and
    ((ae_map_iff hm.aemeasurable (measurableSet_singleton (B ω))).1 hne)).exists
  exact h6 h7
