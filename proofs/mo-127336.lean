import OMAStatements.S_mo_127336
import Mathlib

/-!
The statement is false. Take `f x = x ^ 2` and `g = Real.sqrt` on the positive half-line.
Then `tangentChange f (x + i y) = x ^ 2 + 2 i x y`, which is not complex differentiable at
`1 + i`: along the real direction its derivative is `2 + 2 i`, along the imaginary direction
it is `2 i = 2 * i`, so a complex derivative `D` would satisfy `D = 2 + 2 i` and `D = 2`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_127336.main) := by
  intro h
  have hd := h (Set.Ioi 0) (Set.Ioi 0) isOpen_Ioi isOpen_Ioi (fun x : ℝ => x ^ 2) Real.sqrt
    (fun x hx => Set.mem_Ioi.mpr (pow_pos hx 2))
    (fun y hy => Set.mem_Ioi.mpr (Real.sqrt_pos.mpr hy))
    (fun x hx => Real.sqrt_sq (le_of_lt hx))
    (fun y hy => Real.sq_sqrt (le_of_lt hy))
    (by fun_prop)
    (fun x hx => (Real.contDiffAt_sqrt (Set.mem_Ioi.mp hx).ne').contDiffWithinAt)
    (1 + Complex.I) (by norm_num)
  have hd2 : ∀ x : ℝ, deriv (fun x : ℝ => x ^ 2) x = 2 * x := fun x => by
    rw [(hasDerivAt_pow 2 x).deriv]
    norm_num
  have hD := hd.hasDerivAt
  have c : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 0 := (hasDerivAt_id' (0 : ℝ)).ofReal_comp
  have hγ1 : HasDerivAt (fun y : ℝ => (1 + Complex.I) + (y : ℂ)) 1 0 := c.const_add _
  have hγ2 : HasDerivAt (fun y : ℝ => (1 + Complex.I) + (y : ℂ) * Complex.I) Complex.I 0 := by
    have h2 := (c.mul_const Complex.I).const_add (1 + Complex.I)
    rw [one_mul] at h2
    exact h2
  have h1 := hD.comp_of_eq 0 hγ1 (by simp)
  have h2 := hD.comp_of_eq 0 hγ2 (by simp)
  have e1 : (OMA.S_mo_127336.tangentChange (fun x : ℝ => x ^ 2) ∘
      fun y : ℝ => (1 + Complex.I) + (y : ℂ)) =
      fun y : ℝ => (1 + (y : ℂ)) ^ 2 + 2 * Complex.I * (1 + (y : ℂ)) := by
    funext y
    simp only [Function.comp_apply, OMA.S_mo_127336.tangentChange, hd2, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    push_cast
    ring
  have e2 : (OMA.S_mo_127336.tangentChange (fun x : ℝ => x ^ 2) ∘
      fun y : ℝ => (1 + Complex.I) + (y : ℂ) * Complex.I) =
      fun y : ℝ => 1 + 2 * Complex.I * (1 + (y : ℂ)) := by
    funext y
    simp only [Function.comp_apply, OMA.S_mo_127336.tangentChange, hd2, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im]
    push_cast
    ring
  have hE1 : HasDerivAt (fun y : ℝ => (1 + (y : ℂ)) ^ 2 + 2 * Complex.I * (1 + (y : ℂ)))
      (2 + 2 * Complex.I) 0 :=
    (((c.const_add 1).fun_pow 2).add ((c.const_add 1).const_mul (2 * Complex.I))).congr_deriv
      (by norm_num)
  have hE2 : HasDerivAt (fun y : ℝ => 1 + 2 * Complex.I * (1 + (y : ℂ)))
      (2 * Complex.I) 0 :=
    (((c.const_add 1).const_mul (2 * Complex.I)).const_add 1).congr_deriv (mul_one _)
  rw [e1] at h1
  rw [e2] at h2
  have hA := h1.unique hE1
  have hB := h2.unique hE2
  rw [mul_one] at hA
  rw [hA] at hB
  have h20 : (2 : ℂ) = 0 := by linear_combination (-1 : ℂ) * hB + 2 * Complex.I_sq
  norm_num at h20
