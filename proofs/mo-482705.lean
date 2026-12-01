import OMAStatements.S_mo_482705

open OMA.S_mo_482705

private theorem gammaComplexAt {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gammaℂ z ∧ Complex.Gammaℂ z ≠ 0 := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hne : Complex.Gammaℂ z ≠ 0 := by
    unfold Complex.Gammaℂ
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)))
      (Complex.Gamma_ne_zero_of_re_pos hz)
  have hinv := (Complex.differentiable_Gammaℂ_inv.analyticAt z).fun_inv (inv_ne_zero hne)
  exact ⟨by simpa only [inv_inv] using hinv, hne⟩

private theorem archAt (i : ℕ) (types : Finset (ℕ × ℕ)) (multiplicity : ℕ × ℕ → ℕ)
    (hweight : ∀ a ∈ types, a.1 + a.2 + 1 = 2 * i) :
    AnalyticAt ℂ (infinityFactor types multiplicity) (i : ℂ) ∧
      infinityFactor types multiplicity (i : ℂ) ≠ 0 := by
  have hterm (a : ℕ × ℕ) (ha : a ∈ types) :
      AnalyticAt ℂ Complex.Gammaℂ ((i : ℂ) - (min a.1 a.2 : ℕ)) ∧
        Complex.Gammaℂ ((i : ℂ) - (min a.1 a.2 : ℕ)) ≠ 0 := by
    apply gammaComplexAt
    have hmin : min a.1 a.2 < i := by
      have h := hweight a ha
      have h₁ := min_le_left a.1 a.2
      have h₂ := min_le_right a.1 a.2
      omega
    simpa only [Complex.sub_re, Complex.natCast_re, sub_pos] using
      (show ((min a.1 a.2 : ℕ) : ℝ) < i by exact_mod_cast hmin)
  constructor
  · unfold infinityFactor
    apply types.analyticAt_fun_prod
    intro a ha
    have hshift : AnalyticAt ℂ (fun s : ℂ => s - (min a.1 a.2 : ℕ)) (i : ℂ) := by
      fun_prop
    exact ((hterm a ha).1.fun_comp_of_eq hshift rfl).fun_pow _
  · unfold infinityFactor
    exact Finset.prod_ne_zero_iff.mpr fun a ha => pow_ne_zero _ (hterm a ha).2

private theorem finiteAt {m : ℕ} (norm : Fin m → ℕ) (denominator : Fin m → Polynomial ℂ)
    {z : ℂ} (hden : ∀ j, (denominator j).eval
      (Complex.exp (-z * ((Real.log (norm j : ℝ)) : ℂ))) ≠ 0) :
    AnalyticAt ℂ (finiteFactor norm denominator) z ∧ finiteFactor norm denominator z ≠ 0 := by
  constructor
  · unfold finiteFactor
    apply Finset.univ.analyticAt_fun_prod
    intro j _
    have hexp : AnalyticAt ℂ
        (fun s : ℂ => Complex.exp (-s * ((Real.log (norm j : ℝ)) : ℂ))) z := by
      fun_prop
    have han : AnalyticAt ℂ (fun s => (denominator j).eval
        (Complex.exp (-s * ((Real.log (norm j : ℝ)) : ℂ)))) z := by
      simpa only [Polynomial.coe_aeval_eq_eval] using hexp.aeval_polynomial (denominator j)
    exact han.fun_inv (hden j)
  · unfold finiteFactor
    exact Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hden j)

theorem OMA.solution : type_of% @OMA.S_mo_482705.main := by
  intro i types multiplicity _ hweight
  dsimp only
  obtain ⟨harch, harch_ne⟩ := archAt i types multiplicity hweight
  refine ⟨harch, harch_ne, ?_, ?_⟩
  · intro F hF
    rw [fun_meromorphicOrderAt_mul hF harch.meromorphicAt, harch.meromorphicOrderAt_eq,
      harch.analyticOrderAt_eq_zero.mpr harch_ne]
    simp
  · intro m norm denominator _ hden
    obtain ⟨hbad, hbad_ne⟩ := finiteAt norm denominator hden
    refine ⟨hbad, hbad_ne, ?_⟩
    intro F hF
    rw [fun_meromorphicOrderAt_mul (hF.fun_mul hbad.meromorphicAt) harch.meromorphicAt,
      fun_meromorphicOrderAt_mul hF hbad.meromorphicAt,
      harch.meromorphicOrderAt_eq, hbad.meromorphicOrderAt_eq,
      harch.analyticOrderAt_eq_zero.mpr harch_ne, hbad.analyticOrderAt_eq_zero.mpr hbad_ne]
    simp
