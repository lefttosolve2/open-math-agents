import OMAStatements.S_mo_140950
import Mathlib

open MeasureTheory Filter TopologicalSpace
open scoped Topology
open OMA.S_mo_140950

namespace Mo140950Proof

private lemma null_set_of_forall_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : ℝ) (R : ℝ → (V →L[ℝ] ℝ))
    (hsep : SeparableSpace V ∨ AEStronglyMeasurable R (volume.restrict (Set.Icc 0 T)))
    (hconst : ∀ w : V, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), R t w = 0) :
    ∃ N : Set ℝ, MeasurableSet N ∧ (volume.restrict (Set.Icc 0 T)) N = 0 ∧
      ∀ t ∉ N, ∀ v : V, R t v = 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  rcases hsep with hV | hR
  · obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
    have hall : ∀ᵐ t ∂μ, ∀ w ∈ D, R t w = 0 :=
      (ae_ball_iff hD_cnt).mpr fun w _ => hconst w
    let S : Set ℝ := {t | ¬ ∀ w ∈ D, R t w = 0}
    have hS0 : μ S = 0 := ae_iff.mp hall
    obtain ⟨N, hSN, hN_meas, hN0⟩ := exists_measurable_superset_of_null hS0
    refine ⟨N, hN_meas, hN0, fun t ht => ?_⟩
    have htD : ∀ w ∈ D, R t w = 0 := by
      by_contra h
      exact ht (hSN h)
    have hcl : IsClosed {w : V | R t w = 0} := isClosed_eq (R t).continuous continuous_const
    have hsub : D ⊆ {w : V | R t w = 0} := fun w hw => htD w hw
    intro v
    exact hcl.closure_subset_iff.mpr hsub (hD_dense v)
  · let R' : ℝ → (V →L[ℝ] ℝ) := hR.mk R
    have hR'_sm : StronglyMeasurable R' := hR.stronglyMeasurable_mk
    have hR_ae : ∀ᵐ t ∂μ, R t = R' t := hR.ae_eq_mk
    have hrange_sep : TopologicalSpace.IsSeparable (Set.range R') := hR'_sm.isSeparable_range
    obtain ⟨D, hD_cnt, hD_cl⟩ := hrange_sep
    have hchoose : ∀ L : V →L[ℝ] ℝ, ∃ w : V, ‖w‖ ≤ 1 ∧ (1 / 2 : ℝ) * ‖L‖ ≤ |L w| := by
      intro L
      by_cases hL0 : ‖L‖ = 0
      · exact ⟨0, by simp, by simp [hL0]⟩
      · have hLpos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL0)
        have hex : ∃ x : V, (1 / 2 : ℝ) * ‖L‖ * ‖x‖ < ‖L x‖ := by
          by_contra hall
          push Not at hall
          have hle : ‖L‖ ≤ (1 / 2 : ℝ) * ‖L‖ :=
            ContinuousLinearMap.opNorm_le_bound L (by positivity) hall
          linarith
        obtain ⟨x, hx⟩ := hex
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, map_zero, norm_zero, norm_zero, mul_zero] at hx
          exact lt_irrefl 0 hx
        have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        refine ⟨(‖x‖⁻¹) • x, ?_, ?_⟩
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
        · rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxn)]
          have h1 : (1 / 2 : ℝ) * ‖L‖ * ‖x‖ < |L x| := by
            simpa [Real.norm_eq_abs] using hx
          rw [inv_mul_eq_div, le_div_iff₀ hxn]
          linarith
    choose w hw_norm hw_lb using hchoose
    have hallD : ∀ᵐ t ∂μ, ∀ L ∈ D, R t (w L) = 0 :=
      (ae_ball_iff hD_cnt).mpr fun L _ => hconst (w L)
    have hall : ∀ᵐ t ∂μ, R t = R' t ∧ ∀ L ∈ D, R t (w L) = 0 :=
      hR_ae.and hallD
    let S : Set ℝ := {t | ¬ (R t = R' t ∧ ∀ L ∈ D, R t (w L) = 0)}
    have hS0 : μ S = 0 := ae_iff.mp hall
    obtain ⟨N, hSN, hN_meas, hN0⟩ := exists_measurable_superset_of_null hS0
    refine ⟨N, hN_meas, hN0, fun t ht => ?_⟩
    have ht_ok : R t = R' t ∧ ∀ L ∈ D, R t (w L) = 0 := by
      by_contra h
      exact ht (hSN h)
    have hRt_zero : R t = 0 := by
      by_contra hne
      have hpos : 0 < ‖R t‖ := norm_pos_iff.mpr hne
      have hmem : R t ∈ closure D := by
        rw [ht_ok.1]
        exact hD_cl ⟨t, rfl⟩
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨L, hLD, hdist⟩ := hmem ((1 / 4 : ℝ) * ‖R t‖) (by positivity)
      rw [dist_eq_norm] at hdist
      have hL_ge : (3 / 4 : ℝ) * ‖R t‖ ≤ ‖L‖ := by
        have htri : ‖R t‖ ≤ ‖L‖ + ‖R t - L‖ := norm_le_insert' (R t) L
        linarith
      have hLw : (1 / 2 : ℝ) * ‖L‖ ≤ |L (w L)| := hw_lb L
      have hdiff : |R t (w L) - L (w L)| ≤ ‖R t - L‖ * ‖w L‖ := by
        have h1 : ‖(R t - L) (w L)‖ ≤ ‖R t - L‖ * ‖w L‖ := (R t - L).le_opNorm (w L)
        simpa [ContinuousLinearMap.sub_apply, Real.norm_eq_abs] using h1
      have hRt_w : R t (w L) = 0 := ht_ok.2 L hLD
      rw [hRt_w, zero_sub, abs_neg] at hdiff
      have hprod : ‖R t - L‖ * ‖w L‖ ≤ (1 / 4 : ℝ) * ‖R t‖ := by
        calc
          ‖R t - L‖ * ‖w L‖ ≤ ‖R t - L‖ * 1 :=
            mul_le_mul_of_nonneg_left (hw_norm L) (norm_nonneg _)
          _ = ‖R t - L‖ := mul_one _
          _ ≤ (1 / 4 : ℝ) * ‖R t‖ := hdist.le
      linarith
    intro v
    rw [hRt_zero]
    simp

end Mo140950Proof

theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  intro V _ _ T R μ hsep
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_Icc_lt_top
  constructor
  · intro h
    refine Mo140950Proof.null_set_of_forall_const T R hsep fun w => ?_
    exact h (fun _ => w) (memLp_const w)
  · rintro ⟨N, _, hN0, hN⟩ v _
    filter_upwards [compl_mem_ae_iff.mpr hN0] with t ht
    exact hN t ht (v t)
