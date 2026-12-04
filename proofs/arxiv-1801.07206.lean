import OMAStatements.S_arxiv_1801_07206

open OMA.S_arxiv_1801_07206

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L hL lam k w q D E α hcont hderiv hineq
  have part1 : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have h := hineq t ht
    have hab := abs_real_inner_le_norm k (w t)
    have h1 : q t * inner ℝ k (w t) ≤ |q t| * (‖k‖ * ‖w t‖) := by
      calc q t * inner ℝ k (w t) ≤ |q t * inner ℝ k (w t)| := le_abs_self _
        _ = |q t| * |inner ℝ k (w t)| := abs_mul _ _
        _ ≤ |q t| * (‖k‖ * ‖w t‖) := mul_le_mul_of_nonneg_left hab (abs_nonneg _)
    have h2 : |q t| * (‖k‖ * ‖w t‖) ≤ (q t) ^ 2 / 2 + ‖k‖ ^ 2 * ‖w t‖ ^ 2 / 2 := by
      have := sq_nonneg (|q t| - ‖k‖ * ‖w t‖)
      have hq2 : |q t| ^ 2 = (q t) ^ 2 := sq_abs _
      nlinarith
    show D t / 2 + (lam - ‖k‖ ^ 2 / 2) * ‖w t‖ ^ 2 ≤ 0
    have hE : E t = ‖w t‖ ^ 2 := rfl
    rw [hE] at h
    nlinarith
  refine ⟨part1, ?_⟩
  set F : ℝ → ℝ := fun t => E t * Real.exp (2 * α * t) with hF
  have hFd : ∀ t > 0, HasDerivAt F (D t * Real.exp (2 * α * t) +
      E t * (Real.exp (2 * α * t) * (2 * α))) t := by
    intro t ht
    have h1 := hderiv t ht
    have h2 : HasDerivAt (fun s => Real.exp (2 * α * s)) (Real.exp (2 * α * t) * (2 * α)) t := by
      have := ((hasDerivAt_id t).const_mul (2 * α)).exp
      simpa using this
    exact h1.mul h2
  have hanti : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hcont.mul (Continuous.continuousOn (by fun_prop))
    · rw [interior_Ici]
      intro t ht
      exact (hFd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      rw [(hFd t ht).deriv]
      have hp := part1 t ht
      have hexp := Real.exp_pos (2 * α * t)
      nlinarith
  intro t ht
  have hmono := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [hF, mul_zero, Real.exp_zero, mul_one] at hmono
  have hexp := Real.exp_pos (-2 * α * t)
  have hprod : Real.exp (2 * α * t) * Real.exp (-2 * α * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc E t = E t * Real.exp (2 * α * t) * Real.exp (-2 * α * t) := by
        rw [mul_assoc, hprod, mul_one]
    _ ≤ E 0 * Real.exp (-2 * α * t) := mul_le_mul_of_nonneg_right hmono hexp.le
