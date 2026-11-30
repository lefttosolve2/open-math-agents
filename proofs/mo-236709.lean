import OMAStatements.S_mo_236709
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_236709.main := by
  intro T E _ _ _ A P lam t₀ v₀ hP hEig hn hx
  let w (t : T) : E := P t v₀
  let v (t : T) : E := ‖w t‖⁻¹ • w t
  have hw : ContinuousAt w t₀ := hP.clm_apply continuousAt_const
  have h0 : ‖w t₀‖ = 1 := by simpa only [w, hx] using hn
  have hpos : 0 < ‖w t₀‖ := by rw [h0]; norm_num
  refine ⟨v, (hw.norm.inv₀ hpos.ne').smul hw, ?_, ?_⟩
  · simp [v, w, hx, hn]
  · filter_upwards [Filter.Tendsto.eventually hw.norm (Ioi_mem_nhds hpos)] with t ht
    change 0 < ‖w t‖ at ht
    constructor
    · simp [v, norm_smul, ht.ne']
    · change A t (‖w t‖⁻¹ • w t) = lam t • (‖w t‖⁻¹ • w t)
      rw [map_smul, show A t (w t) = lam t • w t from hEig t v₀, smul_comm]
