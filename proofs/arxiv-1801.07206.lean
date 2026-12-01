import OMAStatements.S_arxiv_1801_07206

open OMA.S_arxiv_1801_07206
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L _ lam k w q D E α hE hD henergy
  have hdiss : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    let b := inner ℝ k (w t)
    have hcs := abs_real_inner_le_norm k (w t)
    have hb : b ^ 2 ≤ (‖k‖ * ‖w t‖) ^ 2 := by
      rw [← sq_abs b]
      exact (sq_le_sq₀ (abs_nonneg b) (by positivity)).2 hcs
    have hcomplete : -(q t) ^ 2 / 2 + q t * b ≤ b ^ 2 / 2 := by
      nlinarith [sq_nonneg (q t - b)]
    have h := (henergy t ht).trans hcomplete
    dsimp [α, E] at h ⊢
    rw [mul_pow] at hb
    nlinarith only [hb, h]
  refine ⟨hdiss, ?_⟩
  let F := fun t => E t * Real.exp (2 * α * t)
  have hexp : ∀ t : ℝ, HasDerivAt (fun s => Real.exp (2 * α * s))
      (2 * α * Real.exp (2 * α * t)) t := by
    intro t
    simpa [mul_comm] using ((((hasDerivAt_id t).const_mul (2 * α))).exp)
  have hF : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hE.mul (by fun_prop)
    · rw [interior_Ici]
      exact fun t ht => ((hD t ht).mul (hexp t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hd := ((hD t ht).mul (hexp t)).deriv
      change deriv F t = _ at hd
      rw [hd]
      calc
        D t * Real.exp (2 * α * t) + E t * (2 * α * Real.exp (2 * α * t)) =
          (2 * (D t / 2 + α * E t)) * Real.exp (2 * α * t) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hdiss t ht)) (Real.exp_pos _).le
  intro t ht
  have h := hF (show (0 : ℝ) ∈ Set.Ici 0 by simp) ht ht
  change E t * Real.exp (2 * α * t) ≤ E 0 * Real.exp (2 * α * 0) at h
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have hneg : -2 * α * t = -(2 * α * t) := by ring
  rw [hneg, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).2 h
