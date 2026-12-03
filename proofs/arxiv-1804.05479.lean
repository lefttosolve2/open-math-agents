import OMAStatements.S_arxiv_1804_05479

open OMA.S_arxiv_1804_05479

private theorem inverseRatio (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (h : v ≠ u) :
    u⁻¹ / (v⁻¹ - u⁻¹) = -1 - u / (v - u) := by
  have hd : v⁻¹ - u⁻¹ ≠ 0 := sub_ne_zero.mpr (fun hh => h (inv_injective hh))
  field_simp
  ring

private theorem flipRatio (rho u v : ℝ) (hr : rho ≠ 0) (h : v ≠ u) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  have e (s : ℝ) : -2 * (-rho) * s = -(-2 * rho * s) := by ring
  unfold exitRatio
  rw [e u, e v, Real.exp_neg, Real.exp_neg]
  apply inverseRatio _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  intro he
  have hm := Real.exp_injective he
  exact h (mul_left_cancel₀ (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0) hr) hm)

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  intro x a b drift variance hbx hxa hd hv
  have hr := div_ne_zero hd hv.ne'
  have hab := flipRatio (drift / variance) a b hr (hbx.trans hxa).ne
  have hxb := flipRatio (drift / variance) x b hr hbx.ne
  have hax := flipRatio (drift / variance) a x hr hxa.ne
  constructor
  · rw [upperMean, upperMean, neg_div, hab, hxb, div_neg]
    ring
  · rw [lowerMean, lowerMean, neg_div, hab, hax, div_neg]
    ring
