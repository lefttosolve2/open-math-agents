import OMAStatements.S_mo_140950
import Mathlib

namespace OMA.P_mo_140950

open MeasureTheory TopologicalSpace Set

/-- Equivalence between a.e. vanishing of `R t (v t)` for every `L²` test function `v`
and existence of a single common null set `N` outside which `R t = 0`, assuming either
separability of `V` or Bochner (`AEStronglyMeasurable`) measurability of `R`. -/
theorem solution :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
      (T : ℝ) (R : ℝ → (V →L[ℝ] ℝ)),
      let μ := volume.restrict (Set.Icc 0 T)
      (SeparableSpace V ∨ AEStronglyMeasurable R μ) →
      ((∀ v : ℝ → V, MemLp v 2 μ → ∀ᵐ t ∂μ, R t (v t) = 0) ↔
        ∃ N : Set ℝ, MeasurableSet N ∧ μ N = 0 ∧ ∀ t ∉ N, ∀ v : V, R t v = 0) := by
  intro V _ _ T R μ hhyp
  haveI : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  constructor
  · intro htest
    have hconst : ∀ v : V, ∀ᵐ t ∂μ, R t v = 0 := fun v => htest (fun _ => v) (memLp_const v)
    suffices hae : ∀ᵐ t ∂μ, ∀ v : V, R t v = 0 by
      let S : Set ℝ := {t | ¬ ∀ v : V, R t v = 0}
      let N : Set ℝ := toMeasurable μ S
      refine ⟨N, measurableSet_toMeasurable μ S, ?_, fun t ht => ?_⟩
      · rw [measure_toMeasurable]
        exact hae
      · by_contra hnot
        exact ht (subset_toMeasurable μ S hnot)
    rcases hhyp with hsep | hmeas
    · -- Case 1: `V` is separable.
      haveI : SeparableSpace V := hsep
      obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
      haveI : Countable D := hD_count.to_subtype
      have hall : ∀ᵐ t ∂μ, ∀ d : D, R t d.val = 0 := ae_all_iff.mpr fun d => hconst d.val
      filter_upwards [hall] with t ht v
      have hzero : EqOn (R t) (0 : V →L[ℝ] ℝ) D := fun d hd => ht ⟨d, hd⟩
      exact congrFun (Continuous.ext_on hD_dense (R t).continuous continuous_const hzero) v
    · -- Case 2: `R` is `AEStronglyMeasurable μ`.
      let R' : ℝ → (V →L[ℝ] ℝ) := hmeas.mk R
      have hR'_sm : StronglyMeasurable R' := hmeas.stronglyMeasurable_mk
      have hR_eq : R =ᵐ[μ] R' := hmeas.ae_eq_mk
      obtain ⟨S, hS_count, hS_dense⟩ := hR'_sm.isSeparable_range
      -- For each `L ∈ S`, choose `v L : V` with `‖v L‖ ≤ 1` and `‖L‖ / 2 ≤ ‖L (v L)‖`.
      have hpick : ∀ L : S, ∃ v : V, ‖v‖ ≤ 1 ∧ ‖(L : V →L[ℝ] ℝ)‖ / 2 ≤ ‖(L : V →L[ℝ] ℝ) v‖ := by
        intro L
        by_cases hL : (L : V →L[ℝ] ℝ) = 0
        · exact ⟨0, by simp, by simp [hL]⟩
        · have hpos : 0 < ‖(L : V →L[ℝ] ℝ)‖ := norm_pos_iff.mpr hL
          have hlt : ‖(L : V →L[ℝ] ℝ)‖ / 2 < ‖(L : V →L[ℝ] ℝ)‖ := half_lt_self hpos
          by_contra hno
          push_neg at hno
          have hbound : ‖(L : V →L[ℝ] ℝ)‖ ≤ ‖(L : V →L[ℝ] ℝ)‖ / 2 := by
            apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
            intro x
            by_cases hx : x = 0
            · simp [hx]
            · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
              let u : V := (‖x‖⁻¹ : ℝ) • x
              have hu : ‖u‖ ≤ 1 := by
                dsimp only [u]
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
                  inv_mul_cancel₀ (ne_of_gt hxpos)]
              have hLu := hno u hu
              have hmap : (L : V →L[ℝ] ℝ) u = ‖x‖⁻¹ • (L : V →L[ℝ] ℝ) x := map_smul _ _ _
              rw [hmap, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)] at hLu
              have hmul := mul_le_mul_of_nonneg_left (le_of_lt hLu) (le_of_lt hxpos)
              rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hxpos), one_mul] at hmul
              linarith
          linarith
      choose v hv_norm hv_val using hpick
      haveI : Countable S := hS_count.to_subtype
      have hall : ∀ᵐ t ∂μ, ∀ L : S, R t (v L) = 0 := ae_all_iff.mpr fun L => hconst (v L)
      filter_upwards [hR_eq, hall] with t ht_eq ht_zero
      -- Show `‖R' t‖ = 0`, hence `R t = R' t = 0`.
      have hRt_zero : R' t = 0 := by
        rw [← norm_eq_zero]
        have hmem : R' t ∈ closure S := hS_dense ⟨t, rfl⟩
        rw [Metric.mem_closure_iff] at hmem
        by_contra hne
        have hpos : 0 < ‖R' t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        obtain ⟨L, hLS, hdist⟩ := hmem (‖R' t‖ / 4) (by linarith)
        rw [dist_eq_norm] at hdist
        have hR'v : R' t (v ⟨L, hLS⟩) = 0 := by rw [← ht_eq]; exact ht_zero ⟨L, hLS⟩
        have h1 : ‖L‖ / 2 ≤ ‖L (v ⟨L, hLS⟩)‖ := hv_val ⟨L, hLS⟩
        have h2 : L (v ⟨L, hLS⟩) = (L - R' t) (v ⟨L, hLS⟩) := by
          simp [hR'v]
        rw [h2] at h1
        have h3 : ‖(L - R' t) (v ⟨L, hLS⟩)‖ ≤ ‖L - R' t‖ * ‖v ⟨L, hLS⟩‖ :=
          ContinuousLinearMap.le_opNorm _ _
        have h4 : ‖L - R' t‖ * ‖v ⟨L, hLS⟩‖ ≤ ‖L - R' t‖ * 1 :=
          mul_le_mul_of_nonneg_left (hv_norm ⟨L, hLS⟩) (norm_nonneg _)
        have h5 : ‖R' t‖ - ‖L‖ ≤ ‖R' t - L‖ := norm_sub_norm_le (R' t) L
        have h6 : ‖L - R' t‖ = ‖R' t - L‖ := norm_sub_rev L (R' t)
        linarith
      intro x
      rw [ht_eq, hRt_zero]
      rfl
  · rintro ⟨N, _, hN_zero, hN_out⟩ v _
    filter_upwards [compl_mem_ae_iff.mpr hN_zero] with t ht
    exact hN_out t ht (v t)

end OMA.P_mo_140950

theorem OMA.solution : type_of% @OMA.S_mo_140950.main :=
  OMA.P_mo_140950.solution
