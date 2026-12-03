import OMAStatements.S_mo_330359
import Mathlib

-- Credit: @Oceanswave

/-!
Characterization of Lagarias's function `L(x) = x + exp(x) * log(x)` on `(0, ∞)` by the
second-order ODE `x f'' - (2x - 1) f' + (x - 1) f = x² - 3x + 1` with `f(1) = 1` and
`f''(1) = e` (`mo-330359`).

Direct differentiation verifies that `L` satisfies the ODE and boundary conditions.
Conversely, for any solution `f`, evaluating the ODE at `x = 1` forces `f'(1) = L'(1)`.
Setting `d = f - L` and `g(x) = exp(-x) * d(x)`, the homogeneous ODE becomes
`(x * g'(x))' = 0` on `(0, ∞)`. Two applications of `IsOpen.is_const_of_deriv_eq_zero`
on the open preconnected ray `(0, ∞)` yield `x * g'(x) = 0`, then `g'(x) = 0`, and
finally `g(x) = g(1) = 0`, whence `f(x) = L(x)`.
-/

open OMA.S_mo_330359

private noncomputable def L' (x : ℝ) : ℝ :=
  1 + (Real.exp x * Real.log x + Real.exp x * x⁻¹)

private noncomputable def L'' (x : ℝ) : ℝ :=
  Real.exp x * Real.log x + Real.exp x * x⁻¹ + (Real.exp x * x⁻¹ + Real.exp x * -(x ^ 2)⁻¹)

private lemma hasDerivAt_L {x : ℝ} (hx : 0 < x) : HasDerivAt L (L' x) x :=
  (hasDerivAt_id' x).fun_add ((Real.hasDerivAt_exp x).fun_mul (Real.hasDerivAt_log hx.ne'))

private lemma hasDerivAt_L' {x : ℝ} (hx : 0 < x) : HasDerivAt L' (L'' x) x := by
  have h1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x := hasDerivAt_const x (1 : ℝ)
  have h2 : HasDerivAt (fun y => Real.exp y * Real.log y)
      (Real.exp x * Real.log x + Real.exp x * x⁻¹) x :=
    (Real.hasDerivAt_exp x).fun_mul (Real.hasDerivAt_log hx.ne')
  have h3 : HasDerivAt (fun y => Real.exp y * y⁻¹)
      (Real.exp x * x⁻¹ + Real.exp x * -(x ^ 2)⁻¹) x :=
    (Real.hasDerivAt_exp x).fun_mul (hasDerivAt_inv hx.ne')
  have h := h1.fun_add (h2.fun_add h3)
  rw [zero_add] at h
  exact h

private lemma L_ode {x : ℝ} (hx : 0 < x) :
    x * L'' x - (2 * x - 1) * L' x + (x - 1) * L x = x ^ 2 - 3 * x + 1 := by
  have hx1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx.ne'
  have hx2 : x * (x ^ 2)⁻¹ = x⁻¹ := by
    rw [sq, mul_inv, ← mul_assoc, hx1, one_mul]
  unfold L L' L''
  linear_combination -Real.exp x * hx2

theorem OMA.solution : type_of% @OMA.S_mo_330359.main := by
  intro f f' f'' hf
  constructor
  · rintro ⟨hode, hf1, hf''1⟩
    have hode1 := hode 1 zero_lt_one
    rw [hf1, hf''1] at hode1
    have hf'1 : f' 1 = L' 1 := by
      rw [L', Real.log_one, inv_one]
      linarith
    have hf1L : f 1 = L 1 := by
      rw [hf1, L, Real.log_one, mul_zero, add_zero]
    let d : ℝ → ℝ := fun x => f x - L x
    let d' : ℝ → ℝ := fun x => f' x - L' x
    let d'' : ℝ → ℝ := fun x => f'' x - L'' x
    let g : ℝ → ℝ := fun x => Real.exp (-x) * d x
    let g' : ℝ → ℝ := fun x => Real.exp (-x) * (d' x - d x)
    let u : ℝ → ℝ := fun x => x * g' x
    have hg_deriv : ∀ x, 0 < x → HasDerivAt g (g' x) x := by
      intro x hx
      have hexp : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_id' x).fun_neg.exp
      have hd : HasDerivAt d (d' x) x := (hf x hx).1.fun_sub (hasDerivAt_L hx)
      have h : HasDerivAt g ((Real.exp (-x) * -1) * d x + Real.exp (-x) * d' x) x :=
        hexp.fun_mul hd
      convert h using 1
      dsimp only [g']
      ring
    have hu_deriv : ∀ x, 0 < x → HasDerivAt u 0 x := by
      intro x hx
      have hexp : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_id' x).fun_neg.exp
      have hxe : HasDerivAt (fun y => y * Real.exp (-y))
          (1 * Real.exp (-x) + x * (Real.exp (-x) * -1)) x :=
        (hasDerivAt_id' x).fun_mul hexp
      have hd : HasDerivAt d (d' x) x := (hf x hx).1.fun_sub (hasDerivAt_L hx)
      have hd' : HasDerivAt d' (d'' x) x := (hf x hx).2.fun_sub (hasDerivAt_L' hx)
      have hdiff : HasDerivAt (fun y => d' y - d y) (d'' x - d' x) x := hd'.fun_sub hd
      have h := hxe.fun_mul hdiff
      have hu_eq : (fun y => y * Real.exp (-y) * (d' y - d y)) = u := by
        ext y
        dsimp only [u, g']
        ring
      rw [hu_eq] at h
      have hzero :
          (1 * Real.exp (-x) + x * (Real.exp (-x) * -1)) * (d' x - d x) +
            x * Real.exp (-x) * (d'' x - d' x) = 0 := by
        have hode_d : x * d'' x - (2 * x - 1) * d' x + (x - 1) * d x = 0 := by
          dsimp only [d, d', d'']
          linear_combination hode x hx - L_ode hx
        linear_combination Real.exp (-x) * hode_d
      rwa [hzero] at h
    have hu_zero : ∀ x, 0 < x → u x = 0 := by
      intro x hx
      obtain ⟨c, hc⟩ :=
        (isOpen_Ioi (a := (0 : ℝ))).exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun y hy => (hu_deriv y hy).differentiableAt.differentiableWithinAt)
          (fun y hy => (hu_deriv y hy).deriv)
      have hconst : u x = u 1 := (hc x hx).trans (hc 1 (zero_lt_one : (0 : ℝ) < 1)).symm
      rw [hconst]
      dsimp only [u, g', d', d]
      rw [hf'1, hf1L]
      ring
    have hg'_zero : ∀ x, 0 < x → g' x = 0 := fun x hx =>
      (mul_eq_zero.mp (hu_zero x hx)).resolve_left hx.ne'
    intro x hx
    obtain ⟨c, hc⟩ :=
      (isOpen_Ioi (a := (0 : ℝ))).exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy => (hg_deriv y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => by change deriv g y = 0; rw [(hg_deriv y hy).deriv, hg'_zero y hy])
    have hg_const : g x = g 1 := (hc x hx).trans (hc 1 (zero_lt_one : (0 : ℝ) < 1)).symm
    have hg1 : g 1 = 0 := by
      dsimp only [g, d]
      rw [hf1L]
      ring
    rw [hg1] at hg_const
    have hd_zero : d x = 0 := (mul_eq_zero.mp hg_const).resolve_left (Real.exp_ne_zero (-x))
    exact sub_eq_zero.mp hd_zero
  · intro heq
    have hf' : ∀ x, 0 < x → f' x = L' x := fun x hx =>
      (hf x hx).1.unique ((hasDerivAt_L hx).congr_of_eventuallyEq
        ((eventually_gt_nhds hx).mono fun y hy => heq y hy))
    have hf'' : ∀ x, 0 < x → f'' x = L'' x := fun x hx =>
      (hf x hx).2.unique ((hasDerivAt_L' hx).congr_of_eventuallyEq
        ((eventually_gt_nhds hx).mono fun y hy => hf' y hy))
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [heq x hx, hf' x hx, hf'' x hx]
      exact L_ode hx
    · rw [heq 1 zero_lt_one, L, Real.log_one, mul_zero, add_zero]
    · rw [hf'' 1 zero_lt_one, L'', Real.log_one, one_pow, inv_one]
      ring
