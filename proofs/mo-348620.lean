import OMAStatements.S_mo_348620

/-!
Proof. Put `s = x + y x` and `d = x - y x`. On the curve `x^3 + y^3 - 3 a x y = 1` one has the
polynomial identity `(s+a)(4 - s^3 + 3 a s^2)/3 = ((s+a) d)^2`, so the square root equals
`|(s+a) d| = e (s+a) d` by the sign hypothesis, and the right integrand at `s` is `-1/((s+a) d)`.
Implicit differentiation of the curve gives `y' = (a y - x^2)/(y^2 - a x)`, hence
`s' = -(s+a) d/(y^2 - a x)`. Thus the left integrand is `g (s x) * s' x`, and the change of
variables formula `intervalIntegral.integral_comp_mul_deriv'` (with `s 0 = y 0 = 1`) finishes.
-/

open Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_348620.main := by
  intro a z e y he hy0 hdiff hcurve hden hpos
  have he' : e = 1 ∨ e = -1 := by
    have : (e - 1) * (e + 1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hcurve0 : ∀ x ∈ uIcc (0:ℝ) z, x^3 + (y x)^3 - 3*a*x*y x = 1 :=
    fun x hx => (hcurve x hx).self_of_nhds
  have hderiv : ∀ x ∈ uIcc (0:ℝ) z,
      HasDerivAt y ((a * y x - x^2) / ((y x)^2 - a*x)) x := by
    intro x hx
    have hd := (hdiff x hx).hasDerivAt
    have h1 := (((hasDerivAt_id' x).pow 3).add (hd.pow 3)).sub
      (((hasDerivAt_id' x).const_mul (3*a)).mul hd)
    have h2 : HasDerivAt (fun t => t^3 + (y t)^3 - 3*a*t*y t) 0 x :=
      (hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq (hcurve x hx)
    have h3 := h1.unique h2
    have hne := hden x hx
    have h4 : deriv y x * ((y x)^2 - a*x) = a * y x - x^2 := by
      norm_num at h3
      first
        | linear_combination h3 / 3
        | linear_combination (-1/3 : ℝ) * h3
        | linear_combination h3
        | linear_combination (-1 : ℝ) * h3
    have : deriv y x = (a * y x - x^2) / ((y x)^2 - a*x) := by
      rw [eq_div_iff hne]; exact h4
    rw [← this]; exact hd
  set g : ℝ → ℝ := fun s => -e / Real.sqrt ((s+a)*(4-s^3+3*a*s^2)/3) with hg
  set f : ℝ → ℝ := fun x => x + y x with hf
  set f' : ℝ → ℝ := fun x => 1 + (a * y x - x^2) / ((y x)^2 - a*x) with hf'
  have key : ∀ x ∈ uIcc (0:ℝ) z,
      ((f x)+a)*(4-(f x)^3+3*a*(f x)^2)/3 = ((x + y x + a) * (x - y x))^2 := by
    intro x hx
    have := hcurve0 x hx
    simp only [hf]
    linear_combination (-4/3) * (x + y x + a) * this
  have hDpos : ∀ x ∈ uIcc (0:ℝ) z, 0 < e * ((x + y x + a) * (x - y x)) := by
    intro x hx
    have := hpos x hx
    linarith [show e*(x+y x+a)*(x-y x) = e * ((x + y x + a) * (x - y x)) by ring]
  have habs : ∀ x ∈ uIcc (0:ℝ) z,
      |(x + y x + a) * (x - y x)| = e * ((x + y x + a) * (x - y x)) := by
    intro x hx
    have := hDpos x hx
    rcases he' with rfl | rfl
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  have hsqrt : ∀ x ∈ uIcc (0:ℝ) z, Real.sqrt (((f x)+a)*(4-(f x)^3+3*a*(f x)^2)/3)
      = e * ((x + y x + a) * (x - y x)) := by
    intro x hx
    rw [key x hx, Real.sqrt_sq_eq_abs, habs x hx]
  have hpt : ∀ x ∈ uIcc (0:ℝ) z, 1 / ((y x)^2 - a*x) = (g ∘ f) x * f' x := by
    intro x hx
    have hne := hden x hx
    have hD := hDpos x hx
    have hD0 : (x + y x + a) * (x - y x) ≠ 0 := by
      intro h; rw [h, mul_zero] at hD; exact lt_irrefl _ hD
    have he0 : e ≠ 0 := by rcases he' with rfl | rfl <;> norm_num
    simp only [Function.comp, hg, hf']
    rw [hsqrt x hx]
    have h1 : 1 + (a * y x - x^2) / ((y x)^2 - a*x)
        = -((x + y x + a) * (x - y x)) / ((y x)^2 - a*x) := by
      rw [eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring
    rw [h1, div_mul_div_comm, div_eq_div_iff hne (mul_ne_zero (mul_ne_zero he0 hD0) hne)]
    ring
  have hcont : ContinuousOn y (uIcc (0:ℝ) z) :=
    fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (uIcc (0:ℝ) z) := by
    apply continuousOn_const.add
    apply ContinuousOn.div
    · exact (continuousOn_const.mul hcont).sub (continuousOn_id.pow 2)
    · exact (hcont.pow 2).sub (continuousOn_const.mul continuousOn_id)
    · exact hden
  have hfd : ∀ x ∈ uIcc (0:ℝ) z, HasDerivAt f (f' x) x := by
    intro x hx
    exact (hasDerivAt_id' x).add (hderiv x hx)
  have hgc : ContinuousOn g (f '' uIcc (0:ℝ) z) := by
    rintro _ ⟨x, hx, rfl⟩
    apply ContinuousAt.continuousWithinAt
    have hsq : Real.sqrt (((f x)+a)*(4-(f x)^3+3*a*(f x)^2)/3) ≠ 0 := by
      rw [hsqrt x hx]; exact (hDpos x hx).ne'
    show ContinuousAt (fun s => -e / Real.sqrt ((s+a)*(4-s^3+3*a*s^2)/3)) (f x)
    refine ContinuousAt.div continuousAt_const ?_ hsq
    exact (Real.continuous_sqrt.comp (by fun_prop : Continuous fun s : ℝ => (s+a)*(4-s^3+3*a*s^2)/3)).continuousAt
  have hmain := intervalIntegral.integral_comp_mul_deriv' hfd hf'c hgc
  have hf0 : f 0 = 1 := by simp [hf, hy0]
  rw [hf0] at hmain
  rw [intervalIntegral.integral_congr hpt, hmain]
