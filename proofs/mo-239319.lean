import OMAStatements.S_mo_239319
open OMA.S_mo_239319

theorem OMA.aux_g1 (t : ℝ) :
    HasDerivAt g (-t * g t) t := by
  unfold g
  exact (((hasDerivAt_pow 2 t).div_const 2).fun_neg.exp).congr_deriv (by norm_num; ring)

theorem OMA.aux_g2 (t : ℝ) :
    HasDerivAt (fun s : ℝ => -s * g s)
      ((t^2 - 1) * g t) t := by
  have h := (hasDerivAt_neg' t).fun_mul (OMA.aux_g1 t)
  exact h.congr_deriv (by ring)

theorem OMA.aux_dd (a b x : ℝ) :
    deriv (deriv (fun t => a * g t * b)) x
      = a * ((x^2 - 1) * g x) * b := by
  have h1 : deriv (fun t => a * g t * b)
      = fun t => a * (-t * g t) * b := by
    funext t
    exact (((OMA.aux_g1 t).const_mul a).mul_const b).deriv
  rw [h1]
  exact (((OMA.aux_g2 x).const_mul a).mul_const b).deriv

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hx := OMA.aux_dd 1 (g y * g z) x
  have hz := OMA.aux_dd (g x * g y) 1 z
  simp only [one_mul, ← mul_assoc] at hx
  simp only [mul_one] at hz
  unfold F
  rw [hx, OMA.aux_dd (g x) (g z) y, hz]
  ring
