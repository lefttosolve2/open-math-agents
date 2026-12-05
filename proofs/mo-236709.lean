import OMAStatements.S_mo_236709
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236709.main := by
  intro T E _ _ _ A P ev t₀ v₀ hP hA hv hPv
  have hc : ContinuousAt (fun t => P t v₀) t₀ := hP.clm_apply continuousAt_const
  have hne : P t₀ v₀ ≠ 0 := by
    rw [hPv]; intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
  have hnorm : ContinuousAt (fun t => ‖P t v₀‖) t₀ := hc.norm
  have hpos : 0 < ‖P t₀ v₀‖ := norm_pos_iff.mpr hne
  have hev : ∀ᶠ t in nhds t₀, P t v₀ ≠ 0 := by
    have := hnorm.eventually (lt_mem_nhds hpos)
    filter_upwards [this] with t ht
    intro h; rw [h, norm_zero] at ht; exact lt_irrefl 0 ht
  refine ⟨fun t => ‖P t v₀‖⁻¹ • P t v₀, ?_, ?_, ?_⟩
  · exact (hnorm.inv₀ hpos.ne').smul hc
  · simp [hPv, hv]
  · filter_upwards [hev] with t ht
    refine ⟨?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
    · rw [map_smul, hA, smul_comm]
