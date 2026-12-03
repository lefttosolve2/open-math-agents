import OMAStatements.S_arxiv_1804_05479

namespace OMA.S_arxiv_1804_05479

private lemma exitRatio_neg (rho u v : ℝ) (hrho : rho ≠ 0) (huv : u ≠ v) :
    exitRatio (-rho) u v = -1 - exitRatio rho u v := by
  unfold exitRatio
  set U := Real.exp (-2 * rho * u)
  set V := Real.exp (-2 * rho * v)
  have hU_pos : 0 < U := Real.exp_pos _
  have hV_pos : 0 < V := Real.exp_pos _
  have hU_ne : U ≠ 0 := ne_of_gt hU_pos
  have hV_ne : V ≠ 0 := ne_of_gt hV_pos
  have hUV : V - U ≠ 0 := by
    intro h
    have heq : Real.exp (-2 * rho * v) = Real.exp (-2 * rho * u) := sub_eq_zero.mp h
    have hinj := Real.exp_injective heq
    have : (-2 * rho) * (v - u) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hrho (by linarith)
    · exact huv (by linarith)
  have hU_inv : Real.exp (-2 * -rho * u) = U⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hV_inv : Real.exp (-2 * -rho * v) = V⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have hinv_ne : V⁻¹ - U⁻¹ ≠ 0 := by
    intro h
    have : V⁻¹ = U⁻¹ := sub_eq_zero.mp h
    exact hUV (sub_eq_zero.mpr (inv_injective this))
  rw [hU_inv, hV_inv]
  have h1 : V⁻¹ - U⁻¹ = -(V - U) / (U * V) := by
    field_simp [hU_ne, hV_ne]
    ring
  rw [h1]
  field_simp [hU_ne, hV_ne, hUV]
  ring

private lemma w_main : ∀ (x a b drift variance : ℝ),
    b < x → x < a → drift ≠ 0 → 0 < variance →
    upperMean x a b drift variance = upperMean x a b (-drift) variance ∧
    lowerMean x a b drift variance = lowerMean x a b (-drift) variance := by
  intro x a b drift variance hbx hxa hdrift hvar
  have hrho : drift / variance ≠ 0 := div_ne_zero hdrift (ne_of_gt hvar)
  have hneg_rho : -drift / variance = -(drift / variance) := neg_div variance drift
  have hab : a ≠ b := ne_of_gt (lt_trans hbx hxa)
  have hxb : x ≠ b := ne_of_gt hbx
  have hax : a ≠ x := ne_of_gt hxa
  constructor
  · unfold upperMean
    rw [hneg_rho, exitRatio_neg _ a b hrho hab, exitRatio_neg _ x b hrho hxb]
    field_simp [hdrift]
    ring
  · unfold lowerMean
    rw [hneg_rho, exitRatio_neg _ a b hrho hab, exitRatio_neg _ a x hrho hax]
    field_simp [hdrift]
    ring

end OMA.S_arxiv_1804_05479

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_05479.main := OMA.S_arxiv_1804_05479.w_main
