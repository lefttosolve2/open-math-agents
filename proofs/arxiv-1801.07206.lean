import OMAStatements.S_arxiv_1801_07206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  open OMA.S_arxiv_1801_07206 Set in
  intro L _ lam k w q D E α hC hD hI
  have hdec (t : ℝ) (ht : 0 < t) : D t / 2 + α * E t ≤ 0 := by
    let b := inner ℝ k (w t)
    have hb : b^2 ≤ ‖k‖^2 * E t := by
      have hi : |b| ≤ ‖k‖ * ‖w t‖ := abs_real_inner_le_norm _ _
      have hsq := pow_le_pow_left₀ (abs_nonneg b) hi 2
      simpa [sq_abs,mul_pow,E] using hsq
    dsimp [α]
    nlinarith only [hI t ht,hb,sq_nonneg (q t-b)]
  refine ⟨hdec,?_⟩
  let F (t : ℝ) := E t * Real.exp (2*α*t)
  have hd (t : ℝ) : HasDerivAt (fun t => Real.exp (2*α*t)) (Real.exp (2*α*t)*(2*α)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2*α)).exp
  have hF : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact hC.mul (by fun_prop)
    · intro t ht
      rw [interior_Ici,mem_Ioi] at ht
      exact ((hD t ht).mul (hd t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici,mem_Ioi] at ht
      change deriv (E * (fun t => Real.exp (2*α*t))) t ≤ 0
      rw [((hD t ht).mul (hd t)).deriv]
      have hnon : D t + 2*α*E t ≤ 0 := by linarith [hdec t ht]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hnon (Real.exp_pos (2*α*t)).le]
  intro t ht
  have hb : F t ≤ F 0 := hF (by simp) ht ht
  dsimp [F] at hb
  simp only [mul_zero,Real.exp_zero,mul_one] at hb
  apply (le_div_iff₀ (Real.exp_pos _)).2 at hb
  simpa [div_eq_mul_inv,Real.exp_neg,show -2*α*t = -(2*α*t) by ring] using hb
