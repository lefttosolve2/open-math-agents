import OMAStatements.S_mo_386903

open Polynomial OMA.S_mo_386903

theorem OMA.solution : type_of% @OMA.S_mo_386903.main := by
  have ex (p : ℝ[X]) (x : ℝ) : MultipleZero (fun t => p.eval (Real.exp t)) x ↔
      p.eval (Real.exp x) = 0 ∧ p.derivative.eval (Real.exp x) = 0 := by
    have hd := (p.hasDerivAt (Real.exp x)).comp x (Real.hasDerivAt_exp x)
    have he : HasDerivAt (fun t => p.eval (Real.exp t))
        (p.derivative.eval (Real.exp x) * Real.exp x) x := hd
    rw [MultipleZero, he.deriv, mul_eq_zero]
    simp [(Real.exp_pos x).ne']
  have lg (p : ℝ[X]) (x : ℝ) (hx : 0 < x) :
      MultipleZero (fun t => p.eval (Real.log t)) x ↔
      p.eval (Real.log x) = 0 ∧ p.derivative.eval (Real.log x) = 0 := by
    have hd := (p.hasDerivAt (Real.log x)).comp x (Real.hasDerivAt_log hx.ne')
    have he : HasDerivAt (fun t => p.eval (Real.log t))
        (p.derivative.eval (Real.log x) * x⁻¹) x := hd
    rw [MultipleZero, he.deriv, mul_eq_zero]
    simp [hx.ne']
  have h₁ (p : ℝ[X]) :
    (∃ x : ℝ, MultipleZero (fun t => p.eval (Real.exp t)) x) ↔
      ∃ y : ℝ, 0 < y ∧ p.eval y = 0 ∧ p.derivative.eval y = 0 := by
    constructor
    · rintro ⟨x,h⟩
      exact ⟨Real.exp x, Real.exp_pos x, (ex p x).mp h⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨Real.log y, (ex p _).mpr (by rwa [Real.exp_log hy])⟩
  have h₂ (p : ℝ[X]) :
    (∃ x : ℝ, 0 < x ∧ MultipleZero (fun t => p.eval (Real.log t)) x) ↔
      ∃ y : ℝ, p.eval y = 0 ∧ p.derivative.eval y = 0 := by
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨Real.log x, (lg p x hx).mp h⟩
    · rintro ⟨y,hy⟩
      exact ⟨Real.exp y, Real.exp_pos y, (lg p _ (Real.exp_pos y)).mpr (by simpa only [Real.log_exp])⟩
  refine ⟨fun p => ⟨h₁ p, h₂ p⟩, ?_⟩
  intro a b c ha
  let p : ℝ[X] := C a * X^2 + C b * X + C c
  have hp (y : ℝ) : p.eval y = a*y^2+b*y+c := by simp [p]
  have hd (y : ℝ) : p.derivative.eval y = 2*a*y+b := by simp [p, derivative_mul, derivative_X_pow]; ring
  have hvertex (y : ℝ) : p.eval y = 0 ∧ p.derivative.eval y = 0 ↔
      discrim a b c = 0 ∧ y = -b/(2*a) := by
    rw [hp, hd, eq_div_iff (by positivity : 2*a ≠ 0)]
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨?_, by linarith⟩
      unfold discrim
      linear_combination -4*a*h + (2*a*y+b)*h'
    · rintro ⟨h, h'⟩
      have hh : 2*a*y+b = 0 := by linarith
      refine ⟨?_, hh⟩
      apply (mul_eq_zero.mp ?_).resolve_left ha
      unfold discrim at h
      linear_combination -h/4 + (2*a*y+b)/4*hh
  constructor
  · change (∃ x, MultipleZero (fun t => a * Real.exp t ^ 2 + b * Real.exp t + c) x) ↔ _
    simp_rw [← hp, h₁]
    simp [hvertex, and_left_comm]
  · simp_rw [← hp, h₂, hvertex]
    simp
