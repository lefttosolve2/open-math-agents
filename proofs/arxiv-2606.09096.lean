import OMAStatements.S_arxiv_2606_09096

namespace OMA.S_arxiv_2606_09096

private lemma w_main : ∀ (a : ℝ) (n : ℤ) (z : ℂ), 0 < a →
    (∫ x in -a..a, intervalMode a n x * Complex.exp (Complex.I * z * x)) =
      if z + (Real.pi : ℂ) * n / a = 0 then 2 * (a : ℂ)
      else 2 * Complex.sin ((a : ℂ) * z + n * (Real.pi : ℂ)) /
        (z + (Real.pi : ℂ) * n / a) := by
  intro a n z ha
  set w : ℂ := z + (Real.pi : ℂ) * n / a
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hint_eq : ∀ x : ℝ,
      intervalMode a n x * Complex.exp (Complex.I * z * x) =
        Complex.exp (Complex.I * w * (x : ℂ)) := fun x => by
    unfold intervalMode
    rw [← Complex.exp_add]
    congr 1
    dsimp only [w]
    ring
  simp_rw [hint_eq]
  by_cases hw : w = 0
  · rw [if_pos hw]
    simp only [hw, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul, mul_one]
    push_cast
    ring
  · rw [if_neg hw]
    have hIw : Complex.I * w ≠ 0 := mul_ne_zero Complex.I_ne_zero hw
    let F : ℝ → ℂ := fun x => Complex.exp (Complex.I * w * (x : ℂ)) / (Complex.I * w)
    have hderiv : ∀ x ∈ Set.uIcc (-a) a,
        HasDerivAt F (Complex.exp (Complex.I * w * (x : ℂ))) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => Complex.I * w * (t : ℂ)) (Complex.I * w * 1) x :=
        h1.const_mul (Complex.I * w)
      have h3 : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * w * (t : ℂ)))
          (Complex.exp (Complex.I * w * (x : ℂ)) * (Complex.I * w * 1)) x := h2.cexp
      have h4 := h3.div_const (Complex.I * w)
      rw [mul_one, mul_div_cancel_right₀ _ hIw] at h4
      exact h4
    have hcont : Continuous (fun x : ℝ => Complex.exp (Complex.I * w * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    have haw : (a : ℂ) * w = (a : ℂ) * z + n * (Real.pi : ℂ) := by
      dsimp only [w]
      field_simp [ha_ne]
    have hpos_arg : Complex.I * w * (a : ℂ) = ((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I := by
      rw [← haw]; ring
    have hneg_arg : Complex.I * w * ((-a : ℝ) : ℂ) =
        -(((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I) := by
      push_cast
      rw [← haw]; ring
    rw [hpos_arg, hneg_arg, Complex.sin]
    have hneg : -((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I =
        -(((a : ℂ) * z + n * (Real.pi : ℂ)) * Complex.I) := by ring
    rw [hneg]
    field_simp [hw, Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring

end OMA.S_arxiv_2606_09096

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_09096.main := OMA.S_arxiv_2606_09096.w_main
