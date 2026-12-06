import OMAStatements.S_mo_489163

/-!
# Equality of samples from the max vs convex-subcombination law

We prove `OMA.S_mo_489163.main`: when `0 < a, b`, `a + b ≤ 1`, and `X, Y ≥ 0` a.e.,
we have `a * X + b * Y ≤ max X Y` a.e.; equal distributions on a probability space
force `a * X + b * Y = max X Y` a.e., from which `X = Y` a.e. (and `X = 0` a.e. if
`a + b < 1`) follows pointwise.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_489163

private lemma ae_eq_of_le_of_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {U V : Ω → ℝ}
    (hle : V ≤ᵐ[μ] U) (hID : IdentDistrib U V μ μ) : V =ᵐ[μ] U := by
  let U' := hID.aemeasurable_fst.mk U
  let V' := hID.aemeasurable_snd.mk V
  have hUU' : U =ᵐ[μ] U' := hID.aemeasurable_fst.ae_eq_mk
  have hVV' : V =ᵐ[μ] V' := hID.aemeasurable_snd.ae_eq_mk
  have hle' : V' ≤ᵐ[μ] U' := by
    filter_upwards [hVV', hle, hUU'] with ω h1 h2 h3
    linarith
  have hmap : Measure.map U' μ = Measure.map V' μ := by
    rw [← Measure.map_congr hUU', ← Measure.map_congr hVV', hID.map_eq]
  have hnull : ∀ q : ℚ, μ {ω | V' ω ≤ (q : ℝ) ∧ (q : ℝ) < U' ω} = 0 := by
    intro q
    let A : Set Ω := U' ⁻¹' Set.Ioi (q : ℝ)
    let B : Set Ω := V' ⁻¹' Set.Ioi (q : ℝ)
    have hAm : MeasurableSet A := measurableSet_Ioi.preimage hID.aemeasurable_fst.measurable_mk
    have hBm : MeasurableSet B := measurableSet_Ioi.preimage hID.aemeasurable_snd.measurable_mk
    have hAB_eq : μ A = μ B := by
      change μ (U' ⁻¹' Set.Ioi (q : ℝ)) = μ (V' ⁻¹' Set.Ioi (q : ℝ))
      rw [← Measure.map_apply hID.aemeasurable_fst.measurable_mk measurableSet_Ioi,
        ← Measure.map_apply hID.aemeasurable_snd.measurable_mk measurableSet_Ioi, hmap]
    have hBA_null : μ (B \ A) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hle')
      simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_Ioi, not_lt, B, A] at hω
      simp only [Set.mem_ofPred_eq, not_le]
      linarith
    have hB_eq : μ B = μ (A ∩ B) := by
      have h1 : μ (B ∩ A) + μ (B \ A) = μ B := measure_inter_add_sdiff B hAm
      rw [Set.inter_comm] at h1
      rw [hBA_null, add_zero] at h1
      exact h1.symm
    have hAB_null : μ (A \ B) = 0 := by
      have h1 : μ (A ∩ B) + μ (A \ B) = μ A := measure_inter_add_sdiff A hBm
      rw [← hB_eq, hAB_eq] at h1
      have h1r := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (measure_ne_top μ B) (measure_ne_top μ (A \ B))] at h1r
      have hz : (μ (A \ B)).toReal = 0 := by linarith
      exact ((ENNReal.toReal_eq_zero_iff (μ (A \ B))).mp hz).resolve_right
        (measure_ne_top μ (A \ B))
    convert hAB_null using 2
    ext ω
    simp [A, B, and_comm]
  have hlt_null : μ {ω | V' ω < U' ω} = 0 := by
    have hsub : {ω | V' ω < U' ω} ⊆ ⋃ q : ℚ, {ω | V' ω ≤ (q : ℝ) ∧ (q : ℝ) < U' ω} := by
      intro ω hω
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (Set.mem_ofPred_eq.mp hω)
      exact Set.mem_iUnion.mpr ⟨q, le_of_lt hq1, hq2⟩
    exact measure_mono_null hsub (measure_iUnion_null hnull)
  have hge' : U' ≤ᵐ[μ] V' := by
    change μ {ω | ¬ U' ω ≤ V' ω} = 0
    convert hlt_null using 2
    ext ω
    simp [not_le]
  have heq' : V' =ᵐ[μ] U' := hle'.antisymm hge'
  exact (hVV'.trans heq').trans hUU'.symm

end OMA.P_mo_489163

/-- Proof of `OMA.S_mo_489163.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_489163.main := by
  intro Ω _ μ _ X Y a b ha hb hnn hID hab
  have hle : (fun ω => a * X ω + b * Y ω) ≤ᵐ[μ] (fun ω => max (X ω) (Y ω)) := by
    filter_upwards [hnn] with ω ⟨hx, hy⟩
    calc
      a * X ω + b * Y ω ≤ a * max (X ω) (Y ω) + b * max (X ω) (Y ω) := by
        gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = (a + b) * max (X ω) (Y ω) := by ring
      _ ≤ 1 * max (X ω) (Y ω) := by gcongr
      _ = max (X ω) (Y ω) := one_mul _
  have heq : (fun ω => a * X ω + b * Y ω) =ᵐ[μ] (fun ω => max (X ω) (Y ω)) :=
    OMA.P_mo_489163.ae_eq_of_le_of_identDistrib hle hID
  refine ⟨?_, ?_⟩
  · filter_upwards [hnn, heq] with ω ⟨hx, hy⟩ hω
    rcases le_total (X ω) (Y ω) with hxy | hyx
    · rw [max_eq_right hxy] at hω
      nlinarith
    · rw [max_eq_left hyx] at hω
      nlinarith
  · intro hab_lt
    filter_upwards [hnn, heq] with ω ⟨hx, hy⟩ hω
    change X ω = 0
    rcases le_total (X ω) (Y ω) with hxy | hyx
    · rw [max_eq_right hxy] at hω
      nlinarith
    · rw [max_eq_left hyx] at hω
      nlinarith
