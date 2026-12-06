import OMAStatements.S_mo_479591

-- Problem: Loop space, parametrization equivalence and the issue of giving a topology
-- Upstream: formal-conjectures statements/mo-479591.lean (declaration OMA.S_mo_479591.main)
-- Credit: @sdphadke (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_479591

/-- Derivative of the circle parametrization with angular speed `a`. -/
theorem hasDerivAt_circle (a s : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cos (a * t), Real.sin (a * t)))
      (-Real.sin (a * s) * a, Real.cos (a * s) * a) s := by
  have h1 : HasDerivAt (fun t : ℝ => a * t) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  exact h1.cos.prodMk h1.sin

/-- The angle-form integrand along the circle is the constant `a`. -/
theorem integrand_circle (a s : ℝ) :
    (-Real.sin (a * s)) *
        (deriv (fun t : ℝ => (Real.cos (a * t), Real.sin (a * t))) s).1 +
      Real.cos (a * s) *
        (deriv (fun t : ℝ => (Real.cos (a * t), Real.sin (a * t))) s).2 = a := by
  rw [(hasDerivAt_circle a s).deriv]
  show -(Real.sin (a * s)) * (-Real.sin (a * s) * a) +
    Real.cos (a * s) * (Real.cos (a * s) * a) = a
  linear_combination a * Real.sin_sq_add_cos_sq (a * s)

/-- The loop integral of the angle form along the circle is `a`. -/
theorem integral_circle (a : ℝ) :
    ∫ s in (0:ℝ)..1,
      (-Real.sin (a * s) *
          (deriv (fun t : ℝ => (Real.cos (a * t), Real.sin (a * t))) s).1 +
        Real.cos (a * s) *
          (deriv (fun t : ℝ => (Real.cos (a * t), Real.sin (a * t))) s).2) = a := by
  rw [intervalIntegral.integral_congr (g := fun _ => a) (fun s _ => integrand_circle a s)]
  simp

/-- The circle parametrization is smooth. -/
theorem contDiff_circle (a : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun s : ℝ => (Real.cos (a * s), Real.sin (a * s))) := by
  fun_prop

end OMA.P_mo_479591

open OMA.P_mo_479591 in
theorem OMA.solution : type_of% @OMA.S_mo_479591.main := by
  -- The unit circle traversed once (`x`) and twice (`y`), with the 1-form `-x₂ dx₁ + x₁ dx₂`.
  refine ⟨fun s : ℝ => (Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)),
    fun s : ℝ => (Real.cos (4 * Real.pi * s), Real.sin (4 * Real.pi * s)),
    contDiff_circle _, contDiff_circle _, ?_, ?_, ?_,
    fun p => -p.2, fun p => p.1, ?_, ?_, ?_⟩
  · intro s
    have h : 2 * Real.pi * (s + 1) = 2 * Real.pi * s + 2 * Real.pi := by ring
    simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro s
    have h : 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi := by ring
    simp only [h, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · -- Both images are the unit circle: rescale the parameter (`s / 2`, `2 * s`, `2 * s - 1`).
    ext p
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      refine ⟨s / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have h : 4 * Real.pi * (s / 2) = 2 * Real.pi * s := by ring
      simp only [h]
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      by_cases hs : s ≤ 1 / 2
      · refine ⟨2 * s, ⟨by linarith, by linarith⟩, ?_⟩
        have h : 2 * Real.pi * (2 * s) = 4 * Real.pi * s := by ring
        simp only [h]
      · have hs := lt_of_not_ge hs
        refine ⟨2 * s - 1, ⟨by linarith, by linarith⟩, ?_⟩
        have h : 2 * Real.pi * (2 * s - 1) = 4 * Real.pi * s - 2 * Real.pi := by ring
        simp only [h, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  · fun_prop
  · fun_prop
  · -- The integrals are `2 * π` and `4 * π`, whose absolute values differ.
    show |∫ s in (0:ℝ)..1,
        (-Real.sin (2 * Real.pi * s) *
            (deriv (fun t : ℝ => (Real.cos (2 * Real.pi * t),
              Real.sin (2 * Real.pi * t))) s).1 +
          Real.cos (2 * Real.pi * s) *
            (deriv (fun t : ℝ => (Real.cos (2 * Real.pi * t),
              Real.sin (2 * Real.pi * t))) s).2)| ≠
      |∫ s in (0:ℝ)..1,
        (-Real.sin (4 * Real.pi * s) *
            (deriv (fun t : ℝ => (Real.cos (4 * Real.pi * t),
              Real.sin (4 * Real.pi * t))) s).1 +
          Real.cos (4 * Real.pi * s) *
            (deriv (fun t : ℝ => (Real.cos (4 * Real.pi * t),
              Real.sin (4 * Real.pi * t))) s).2)|
    rw [integral_circle (2 * Real.pi), integral_circle (4 * Real.pi),
      abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi),
      abs_of_pos (by positivity : (0:ℝ) < 4 * Real.pi)]
    intro h
    linarith [Real.pi_pos]
