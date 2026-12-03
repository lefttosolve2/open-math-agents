import OMAStatements.S_arxiv_1804_05479

open OMA.S_arxiv_1804_05479 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := by
  have key : ∀ r u v : ℝ, r ≠ 0 → u ≠ v →
      exitRatio (-r) u v = -1 - exitRatio r u v := by
    intro r u v hr huv
    unfold exitRatio
    have hA := Real.exp_pos (-2 * r * u)
    have hB := Real.exp_pos (-2 * r * v)
    have hne : Real.exp (-2 * r * v) - Real.exp (-2 * r * u) ≠ 0 := by
      intro h
      have h2 := Real.exp_injective (sub_eq_zero.1 h)
      apply huv
      have : (-2 * r) * (v - u) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact absurd (by linarith : r = 0) hr
      · linarith
    have e1 : Real.exp (-2 * -r * u) = (Real.exp (-2 * r * u))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have e2 : Real.exp (-2 * -r * v) = (Real.exp (-2 * r * v))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [e1, e2]
    set A := Real.exp (-2 * r * u)
    set B := Real.exp (-2 * r * v)
    have hAB : A - B ≠ 0 := by intro h; apply hne; linarith
    rw [inv_sub_inv hB.ne' hA.ne', div_div_eq_mul_div]
    rw [show A⁻¹ * (B * A) = B by field_simp]
    rw [eq_sub_iff_add_eq, div_add_div _ _ hAB hne, div_eq_iff (mul_ne_zero hAB hne)]
    ring
  intro x a b drift variance hbx hxa hd hv
  have hr : drift / variance ≠ 0 := div_ne_zero hd hv.ne'
  have k1 := key _ a b hr (by linarith)
  have k2 := key _ x b hr (by linarith)
  have k3 := key _ a x hr (by linarith)
  unfold upperMean lowerMean
  rw [neg_div, k1, k2, k3, one_div_neg_eq_neg_one_div]
  constructor <;> ring
