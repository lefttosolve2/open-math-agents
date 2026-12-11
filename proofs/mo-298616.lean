import OMAStatements.S_mo_298616
theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hs hm hg hn β a c d p q M v f
  have h x := pow_ne_zero 2 (hn x)
  have o : Continuous p := (continuous_const.mul hm).div (hs.pow 2) h
  have s : Continuous q := (continuous_const.mul (continuous_const.sub hg)).div (hs.pow 2) h
  have m x : HasDerivAt M (M x * p x) x := (o.integral_hasStrictDerivAt a x).hasDerivAt.exp
  have h0 x : M x ≠ 0 := Real.exp_ne_zero _
  have hv x : HasDerivAt v (q x - p x * v x) x := by
    convert (((((continuous_iff_continuousAt.mpr fun y => (m y).continuousAt).mul s).integral_hasStrictDerivAt a x).hasDerivAt.const_add d).div (m x) (h0 x)) using 1 <;> try rfl
    simp [v]; field_simp [h0 x]
  have hc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hf : deriv f = v := funext fun x => ((hc.integral_hasStrictDerivAt a x).hasDerivAt.const_add c).deriv
  refine ⟨by simp [f], by simp [hf, v, M], fun x => ?_⟩
  rw [hf, (hv x).deriv]; simp [p, q]; field_simp [hn x]; ring
