import OMAStatements.S_arxiv_1801_07206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07206.main := by
  intro L hL lam k w q D E α hcont hderiv hineq
  have part1 : ∀ t > 0, D t / 2 + α * E t ≤ 0 := by
    intro t ht
    have h1 : D t / 2 + lam * ‖w t‖ ^ 2 ≤ -(q t) ^ 2 / 2 + q t * inner ℝ k (w t) := hineq t ht
    have h2 : |inner ℝ k (w t)| ≤ ‖k‖ * ‖w t‖ := abs_real_inner_le_norm k (w t)
    have h3 : (inner ℝ k (w t)) ^ 2 ≤ ‖k‖ ^ 2 * ‖w t‖ ^ 2 := by
      calc (inner ℝ k (w t)) ^ 2 = |inner ℝ k (w t)| ^ 2 := (sq_abs _).symm
        _ ≤ (‖k‖ * ‖w t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = ‖k‖ ^ 2 * ‖w t‖ ^ 2 := mul_pow _ _ _
    have h4 : -(q t) ^ 2 / 2 + q t * inner ℝ k (w t) ≤ (inner ℝ k (w t)) ^ 2 / 2 := by
      nlinarith [sq_nonneg (q t - inner ℝ k (w t))]
    show D t / 2 + (lam - ‖k‖ ^ 2 / 2) * ‖w t‖ ^ 2 ≤ 0
    nlinarith
  refine ⟨part1, ?_⟩
  intro t ht
  have hanti : AntitoneOn (fun s => E s * Real.exp (2 * α * s)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact hcont.mul (Continuous.continuousOn (by fun_prop))
    · intro x hx
      rw [interior_Ici] at hx
      have h2 : HasDerivAt (fun s => Real.exp (2 * α * s))
          (Real.exp (2 * α * x) * (2 * α)) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * α)).exp
      have h6 : HasDerivAt (fun s => E s * Real.exp (2 * α * s))
          (D x * Real.exp (2 * α * x) + E x * (Real.exp (2 * α * x) * (2 * α))) x :=
        (hderiv x hx).mul h2
      exact h6.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have h2 : HasDerivAt (fun s => Real.exp (2 * α * s))
          (Real.exp (2 * α * x) * (2 * α)) x := by
        simpa using ((hasDerivAt_id x).const_mul (2 * α)).exp
      have h6 : HasDerivAt (fun s => E s * Real.exp (2 * α * s))
          (D x * Real.exp (2 * α * x) + E x * (Real.exp (2 * α * x) * (2 * α))) x :=
        (hderiv x hx).mul h2
      rw [h6.deriv]
      have h5 := part1 x hx
      have he := Real.exp_pos (2 * α * x)
      nlinarith [mul_nonneg he.le (sub_nonneg.mpr h5)]
  have h := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h
  have he : Real.exp (-2 * α * t) = (Real.exp (2 * α * t))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [he, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact h
