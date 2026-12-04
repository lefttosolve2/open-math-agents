import OMAStatements.S_mo_381282

open OMA.S_mo_381282
open Real

theorem OMA.solution : type_of% @OMA.S_mo_381282.main := by
  intro x hx
  have href (z : ℂ) : Complex.Gamma z * Complex.Gamma (1 - z) =
      (π : ℂ) / Complex.sin ((π : ℂ) * z) := by
    exact Complex.Gamma_mul_Gamma_one_sub z
  let z : ℂ := x / π
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz : (π : ℂ) * z = x := by dsimp [z]; field_simp
  have hG : Complex.Gamma z ≠ 0 := by
    intro he
    have h := href z
    rw [he, zero_mul, hz] at h
    exact (div_ne_zero hp hx) h.symm
  have hH : Complex.Gamma (1 - z) ≠ 0 := by
    intro he
    have h := href z
    rw [he, mul_zero, hz] at h
    exact (div_ne_zero hp hx) h.symm
  have hdiff (w : ℂ) (hw : Complex.Gamma w ≠ 0) : DifferentiableAt ℂ Complex.Gamma w := by
    apply Complex.differentiableAt_Gamma
    intro n hn
    apply hw
    rw [hn]
    exact Complex.Gamma_neg_nat_eq_zero n
  have h1 := (hdiff z hG).hasDerivAt
  have h2 := (hdiff (1 - z) hH).hasDerivAt
  have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have hprod := h1.mul (h2.comp z hsub)
  have hsin : HasDerivAt (fun w : ℂ => Complex.sin ((π : ℂ) * w))
      (Complex.cos x * π) z := by
    simpa [hz, Function.comp_def] using (Complex.hasDerivAt_sin ((π : ℂ) * z)).comp z
      ((hasDerivAt_id z).const_mul (π : ℂ))
  have hright := (hasDerivAt_const z (π : ℂ)).div hsin (by rwa [hz])
  have heq : (fun w : ℂ => Complex.Gamma w * Complex.Gamma (1 - w)) =
      (fun w : ℂ => (π : ℂ) / Complex.sin ((π : ℂ) * w)) :=
    funext href
  have hderiv : deriv Complex.Gamma z * Complex.Gamma (1 - z) +
      Complex.Gamma z * (deriv Complex.Gamma (1 - z) * -1) =
      (0 * Complex.sin ((π : ℂ) * z) - (π : ℂ) * (Complex.cos x * π)) /
        Complex.sin ((π : ℂ) * z) ^ 2 := by
    calc
      _ = deriv (fun w : ℂ => Complex.Gamma w * Complex.Gamma (1 - w)) z := hprod.deriv.symm
      _ = deriv (fun w : ℂ => (π : ℂ) / Complex.sin ((π : ℂ) * w)) z := by rw [heq]
      _ = _ := hright.deriv
  unfold Complex.digamma Complex.cot logDeriv
  change (1 / (π : ℂ)) * (deriv Complex.Gamma (1 - z) / Complex.Gamma (1 - z)) -
      (1 / (π : ℂ)) * (deriv Complex.Gamma z / Complex.Gamma z) =
      Complex.cos x / Complex.sin x
  calc
    _ = (deriv Complex.Gamma z * Complex.Gamma (1 - z) +
        Complex.Gamma z * (deriv Complex.Gamma (1 - z) * -1)) /
        (-(π : ℂ) * (Complex.Gamma z * Complex.Gamma (1 - z))) := by
      field_simp [hp, hG, hH]
      ring
    _ = _ := by
      rw [hderiv, href, hz]
      field_simp [hp, hx]
      ring
