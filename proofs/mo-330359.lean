import OMAStatements.S_mo_330359
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hder
  constructor
  · rintro ⟨hode, hf1, hf''1⟩
    have hexp : ∀ x : ℝ, HasDerivAt (fun y => Real.exp (-y)) (-Real.exp (-x)) x := by
      intro x
      have h0 := (hasDerivAt_id' x).neg.exp
      simpa using h0
    have hconst : ∀ (h : ℝ → ℝ), (∀ x, 0 < x → HasDerivAt h 0 x) →
        ∀ x, 0 < x → h x = h 1 := by
      intro h hh x hx
      have hd : ∀ t : ℝ, HasDerivAt (h ∘ Real.exp) 0 t := by
        intro t
        have h0 := (hh (Real.exp t) (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
        rwa [zero_mul] at h0
      have h1 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
        (fun t => (hd t).deriv) (Real.log x) 0
      simpa [Function.comp, Real.exp_log hx] using h1
    have hh : ∀ x, 0 < x →
        HasDerivAt (fun y => y * (f' y - 1 - f y + y) * Real.exp (-y)) 0 x := by
      intro x hx
      obtain ⟨d1, d2⟩ := hder x hx
      have e1 : HasDerivAt (fun y => y * (f' y - 1 - f y + y) * Real.exp (-y))
          ((1 * (f' x - 1 - f x + x) + x * (f'' x - 0 - f' x + 1)) * Real.exp (-x) +
            x * (f' x - 1 - f x + x) * (-Real.exp (-x))) x :=
        ((hasDerivAt_id' x).mul
          (((d2.sub (hasDerivAt_const x (1:ℝ))).sub d1).add (hasDerivAt_id' x))).mul (hexp x)
      have e0 : (1 * (f' x - 1 - f x + x) + x * (f'' x - 0 - f' x + 1)) * Real.exp (-x) +
            x * (f' x - 1 - f x + x) * (-Real.exp (-x)) = 0 := by
        linear_combination (Real.exp (-x)) * hode x hx
      rw [e0] at e1
      exact e1
    have hf'1 : f' 1 = Real.exp 1 + 1 := by
      have h1 := hode 1 one_pos
      rw [hf''1] at h1
      linarith
    have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add]
      simp
    have hh1 : ∀ x, 0 < x → x * (f' x - 1 - f x + x) * Real.exp (-x) = 1 := by
      intro x hx
      have h2 := hconst _ hh x hx
      beta_reduce at h2
      rw [h2, hf'1, hf1]
      linear_combination he1
    have hk : ∀ x, 0 < x →
        HasDerivAt (fun y => (f y - y) * Real.exp (-y) - Real.log y) 0 x := by
      intro x hx
      obtain ⟨d1, d2⟩ := hder x hx
      have e1 : HasDerivAt (fun y => (f y - y) * Real.exp (-y) - Real.log y)
          ((f' x - 1) * Real.exp (-x) + (f x - x) * (-Real.exp (-x)) - x⁻¹) x :=
        ((d1.sub (hasDerivAt_id' x)).mul (hexp x)).sub (Real.hasDerivAt_log hx.ne')
      have hA : x * ((f' x - 1) * Real.exp (-x) + (f x - x) * (-Real.exp (-x))) = 1 := by
        linear_combination hh1 x hx
      rw [eq_inv_of_mul_eq_one_right hA, sub_self] at e1
      exact e1
    intro x hx
    have h3 := hconst _ hk x hx
    beta_reduce at h3
    rw [hf1, sub_self, zero_mul, Real.log_one, sub_zero] at h3
    have he : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add]
      simp
    unfold OMA.S_mo_330359.L
    linear_combination (Real.exp x) * h3 - (f x - x) * he
  · intro hfL
    have hf' : ∀ x, 0 < x → f' x = 1 + (Real.exp x * Real.log x + Real.exp x * x⁻¹) := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => y + Real.exp y * Real.log y)
          (1 + (Real.exp x * Real.log x + Real.exp x * x⁻¹)) x :=
        (hasDerivAt_id' x).add ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne'))
      have h2 : HasDerivAt (fun y : ℝ => y + Real.exp y * Real.log y) (f' x) x :=
        (hder x hx).1.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => (hfL y hy).symm))
      exact h2.unique h1
    have hf'' : ∀ x, 0 < x → f'' x = Real.exp x * Real.log x + Real.exp x * x⁻¹ +
        (Real.exp x * x⁻¹ + Real.exp x * (-(x ^ 2)⁻¹)) := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => 1 + (Real.exp y * Real.log y + Real.exp y * y⁻¹))
          (0 + (Real.exp x * Real.log x + Real.exp x * x⁻¹ +
            (Real.exp x * x⁻¹ + Real.exp x * (-(x ^ 2)⁻¹)))) x :=
        (hasDerivAt_const x (1:ℝ)).add
          (((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_log hx.ne')).add
            ((Real.hasDerivAt_exp x).mul (hasDerivAt_inv hx.ne')))
      have h2 : HasDerivAt (fun y : ℝ => 1 + (Real.exp y * Real.log y + Real.exp y * y⁻¹))
          (f'' x) x :=
        (hder x hx).2.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => (hf' y hy).symm))
      rw [h2.unique h1, zero_add]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [hf'' x hx, hf' x hx, hfL x hx]
      unfold OMA.S_mo_330359.L
      field_simp
      ring
    · rw [hfL 1 one_pos]
      unfold OMA.S_mo_330359.L
      rw [Real.log_one]
      ring
    · rw [hf'' 1 one_pos, Real.log_one]
      ring
