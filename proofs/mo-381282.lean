import OMAStatements.S_mo_381282

open Real

theorem OMA.solution : type_of% @OMA.S_mo_381282.main := by
  intro x hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set z : ℂ := x / π with hzdef
  have hxz : (π : ℂ) * z = x := by rw [hzdef]; field_simp
  have hz : ∀ m : ℕ, z ≠ -m := by
    intro m h
    apply hx
    rw [← hxz, h, Complex.sin_eq_zero_iff]
    exact ⟨-(m : ℤ), by push_cast; ring⟩
  have hz' : ∀ m : ℕ, 1 - z ≠ -m := by
    intro m h
    apply hx
    have h2 : z = 1 + m := by linear_combination -h
    rw [← hxz, h2, Complex.sin_eq_zero_iff]
    exact ⟨1 + (m : ℤ), by push_cast; ring⟩
  have hs : Complex.sin (π * z) ≠ 0 := by rw [hxz]; exact hx
  have hΓ1 := Complex.Gamma_ne_zero hz
  have hΓ2 := Complex.Gamma_ne_zero hz'
  have hd1 := Complex.differentiableAt_Gamma z hz
  have hd2 := Complex.differentiableAt_Gamma (1 - z) hz'
  have hd2' : DifferentiableAt ℂ (fun t => Complex.Gamma (1 - t)) z := by
    have : (fun t => Complex.Gamma (1 - t)) = Complex.Gamma ∘ (fun t => 1 - t) := rfl
    rw [this]
    exact hd2.comp z (by fun_prop)
  have hF : (fun t => Complex.Gamma t * Complex.Gamma (1 - t)) =
      fun t => (π : ℂ) / Complex.sin (π * t) := funext Complex.Gamma_mul_Gamma_one_sub
  have hL : logDeriv (fun t => Complex.Gamma t * Complex.Gamma (1 - t)) z =
      Complex.digamma z - Complex.digamma (1 - z) := by
    rw [logDeriv_mul z hΓ1 hΓ2 hd1 hd2']
    have : (fun t => Complex.Gamma (1 - t)) = Complex.Gamma ∘ (fun t => 1 - t) := rfl
    rw [this, logDeriv_comp hd2 (by fun_prop)]
    have hder : deriv (fun t : ℂ => 1 - t) z = -1 := by
      simp
    rw [hder, Complex.digamma_def]
    ring
  have hDs : HasDerivAt (fun t : ℂ => Complex.sin (π * t)) (Complex.cos (π * z) * π) z := by
    have h2 : HasDerivAt (fun t : ℂ => (π : ℂ) * t) (π : ℂ) z := by
      simpa using (hasDerivAt_id z).const_mul (π : ℂ)
    exact (Complex.hasDerivAt_sin (π * z)).comp z h2
  have hDR : HasDerivAt (fun t : ℂ => (π : ℂ) / Complex.sin (π * t))
      (((0 : ℂ) * Complex.sin (π * z) - π * (Complex.cos (π * z) * π)) /
        Complex.sin (π * z) ^ 2) z :=
    (hasDerivAt_const z (π : ℂ)).div hDs hs
  have hR : logDeriv (fun t : ℂ => (π : ℂ) / Complex.sin (π * t)) z =
      -(π * Complex.cos (π * z) / Complex.sin (π * z)) := by
    rw [logDeriv_apply, hDR.deriv]
    field_simp
    ring
  rw [hF] at hL
  rw [hL] at hR
  rw [hxz] at hR
  have hfin : Complex.digamma (1 - z) = Complex.digamma z + π * Complex.cos x / Complex.sin x := by
    linear_combination -hR
  rw [Complex.cot_eq_cos_div_sin, hfin]
  field_simp
  ring
