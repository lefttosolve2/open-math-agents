import OMAStatements.S_mo_248252
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro a b c d hab
  have hpos : 0 < b-a := sub_pos.mpr hab
  have hpow : Tendsto (fun x : ℝ => Real.rpow x (b-a)) (𝓝[>] 0) (𝓝 0) := by
    have hc := Real.continuousAt_rpow_const 0 (b-a) (Or.inr (le_of_lt hpos))
    simpa [Real.zero_rpow (ne_of_gt hpos)] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun x : ℝ => c + d*Real.rpow x (b-a)) (𝓝[>] 0) (𝓝 c) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxp : 0 < x := hx
  have hn : Real.rpow x a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hxp a)
  change c + d*(x^(b-a)) = (c*x^a+d*x^b)/x^a
  rw [Real.rpow_sub hxp b a]
  field_simp
  <;> ring