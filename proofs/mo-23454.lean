import OMAStatements.S_mo_23454
import Mathlib

/-!
Take A = 0 and B p = (0, p.1). An equivalence g would satisfy dg((u,0)) = g * p.1 * u.2, so along any
segment from a to b in the plane g gets multiplied by exp((b.2 - a.2)(a.1 + b.1)/2). Going around the
triangle (0,0) -> (1,0) -> (1,1) -> (0,0) multiplies g by exp(1/2) /= 1, so g vanishes on the fibre over
(0,0), which contradicts the surjectivity g (p, k (p, 1)) = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_23454.main := by
  refine ⟨fun _ => (0, 0), fun p => (0, p.1), contDiff_const, contDiff_const.prodMk contDiff_fst, ?_⟩
  rintro ⟨g, k, hg, -, -, h2, h3⟩
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hstar : ∀ p1 p2 z u1 u2 : ℝ,
      fderiv ℝ g ((p1, p2), z) ((u1, u2), 0) = g ((p1, p2), z) * (p1 * u2) := by
    intro p1 p2 z u1 u2
    have := h3 ((p1, p2), z) (u1, u2)
    simp only [OMA.S_mo_23454.liftV, zero_mul, zero_add, mul_zero] at this
    exact this
  have seg : ∀ a1 a2 b1 b2 z : ℝ,
      g ((b1, b2), z) = g ((a1, a2), z) * Real.exp ((b2 - a2) * (a1 + b1) / 2) := by
    intro a1 a2 b1 b2 z
    have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g ((a1 + t * (b1 - a1), a2 + t * (b2 - a2)), z) *
        Real.exp (-((b2 - a2) * (a1 * t + t * t * (b1 - a1) / 2)))) 0 t := by
      intro t
      have h1 := ((hasDerivAt_id' (x := t)).mul_const (b1 - a1)).const_add a1
      have h2 := ((hasDerivAt_id' (x := t)).mul_const (b2 - a2)).const_add a2
      have hc : HasDerivAt (fun t : ℝ => (((a1 + t * (b1 - a1), a2 + t * (b2 - a2)) : ℝ × ℝ), z))
          (((1 * (b1 - a1), 1 * (b2 - a2)) : ℝ × ℝ), (0 : ℝ)) t :=
        (h1.prodMk h2).prodMk (hasDerivAt_const t z)
      have hd : HasDerivAt (fun t : ℝ => g ((a1 + t * (b1 - a1), a2 + t * (b2 - a2)), z))
          (g ((a1 + t * (b1 - a1), a2 + t * (b2 - a2)), z) * ((a1 + t * (b1 - a1)) * (1 * (b2 - a2))))
          t := by
        have := (hgd _).hasFDerivAt.comp_hasDerivAt t hc
        rw [hstar] at this
        exact this
      have he : HasDerivAt (fun t : ℝ => Real.exp (-((b2 - a2) * (a1 * t + t * t * (b1 - a1) / 2))))
          (Real.exp (-((b2 - a2) * (a1 * t + t * t * (b1 - a1) / 2))) *
            -((b2 - a2) * (a1 * 1 + (1 * t + t * 1) * (b1 - a1) / 2))) t :=
        (((((hasDerivAt_id' (x := t)).const_mul a1).add
        ((((hasDerivAt_id' (x := t)).mul (hasDerivAt_id' (x := t))).mul_const (b1 - a1)).div_const
          2)).const_mul (b2 - a2)).neg).exp
      refine (hd.mul he).congr_deriv ?_
      ring
    have key := is_const_of_deriv_eq_zero (fun t => (hφ t).differentiableAt)
      (fun t => (hφ t).deriv) 1 0
    have e1 : ((a1 + 1 * (b1 - a1), a2 + 1 * (b2 - a2)) : ℝ × ℝ) = (b1, b2) :=
      Prod.ext (by ring) (by ring)
    have e0 : ((a1 + 0 * (b1 - a1), a2 + 0 * (b2 - a2)) : ℝ × ℝ) = (a1, a2) :=
      Prod.ext (by ring) (by ring)
    simp only [e1, e0] at key
    have hE : Real.exp ((b2 - a2) * (a1 + b1) / 2) *
        Real.exp (-((b2 - a2) * (a1 * 1 + 1 * 1 * (b1 - a1) / 2))) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 2
      ring
    have hE0 : Real.exp (-((b2 - a2) * (a1 * 0 + 0 * 0 * (b1 - a1) / 2))) = 1 := by simp
    linear_combination Real.exp ((b2 - a2) * (a1 + b1) / 2) * key
      + Real.exp ((b2 - a2) * (a1 + b1) / 2) * g ((a1, a2), z) * hE0 - g ((b1, b2), z) * hE
  have g0 : ∀ z : ℝ, g ((0, 0), z) = 0 := by
    intro z
    have s1 := seg 0 0 1 0 z
    have s2 := seg 1 0 1 1 z
    have s3 := seg 1 1 0 0 z
    have hprod : Real.exp (((0 : ℝ) - 0) * (0 + 1) / 2) * Real.exp (((1 : ℝ) - 0) * (1 + 1) / 2) *
        Real.exp (((0 : ℝ) - 1) * (1 + 0) / 2) = Real.exp (1 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    have hz : g ((0, 0), z) * (Real.exp (1 / 2) - 1) = 0 := by
      linear_combination (-1 : ℝ) * (s3 + Real.exp (((0 : ℝ) - 1) * (1 + 0) / 2) * s2
        + Real.exp (((1 : ℝ) - 0) * (1 + 1) / 2) * Real.exp (((0 : ℝ) - 1) * (1 + 0) / 2) * s1
        + g ((0, 0), z) * hprod)
    have hne : Real.exp (1 / 2) ≠ 1 := by
      rw [Ne, Real.exp_eq_one_iff]
      norm_num
    rcases mul_eq_zero.mp hz with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hne
  have := h2 (0, 0) 1
  rw [g0] at this
  exact zero_ne_one this
