import OMAStatements.S_mo_236709

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_236709.main := by
  intro T E _ _ _ A P e t₀ v₀ hP hA hv₀ hPv
  let w : T → E := fun t => P t v₀
  have hw : ContinuousAt w t₀ := hP.clm_apply continuousAt_const
  have hw₀ : w t₀ = v₀ := hPv
  have hn : ‖w t₀‖ = 1 := hw₀ ▸ hv₀
  let v : T → E := fun t => ‖w t‖⁻¹ • w t
  have hc : ContinuousAt v t₀ := (hw.norm.inv₀ (hn.symm ▸ one_ne_zero)).smul hw
  refine ⟨v, hc, by simp [v, hw₀, hv₀], ?_⟩
  have hnear : ∀ᶠ t in nhds t₀, 0 < ‖w t‖ :=
    hw.norm.eventually (lt_mem_nhds (show 0 < ‖w t₀‖ by rw [hn]; exact zero_lt_one))
  filter_upwards [hnear] with t ht
  constructor
  · simp [v, norm_smul, ht.ne']
  · change A t (‖w t‖⁻¹ • P t v₀) = e t • (‖w t‖⁻¹ • P t v₀)
    rw [map_smul, hA, smul_smul, smul_smul, mul_comm]
