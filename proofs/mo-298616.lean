import OMAStatements.S_mo_298616
theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hs hm hg hn β a c d p q M v f
  have hne x := pow_ne_zero 2 (hn x)
  have hp : Continuous p := (continuous_const.mul hm).div (hs.pow 2) hne
  have hq : Continuous q := (continuous_const.mul (continuous_const.sub hg)).div (hs.pow 2) hne
  have hM x : HasDerivAt M (M x * p x) x := (hp.integral_hasStrictDerivAt a x).hasDerivAt.exp
  have hv x : HasDerivAt v (q x - p x * v x) x := by
    convert (((((continuous_iff_continuousAt.2 fun y => (hM y).continuousAt).mul hq).integral_hasStrictDerivAt a x).hasDerivAt.const_add d).div (hM x) (Real.exp_ne_zero _)) using 1 <;> try rfl
    simp [v, M]; field_simp
  have hf : deriv f = v := funext fun x => (((continuous_iff_continuousAt.2 fun x => (hv x).continuousAt).integral_hasStrictDerivAt a x).hasDerivAt.const_add c).deriv
  refine ⟨by simp [f], by simp [hf, v, M], fun x => ?_⟩
  rw [hf, (hv x).deriv]; simp [p, q]; field_simp [hn x]; ring
