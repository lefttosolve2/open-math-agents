import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4
-- Credit: @Jakeybakeypants
-- H1 := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]     (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),     (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →     ∃ a : ℕ,       (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧       iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

private lemma eulerProduct_apply_one {ι R : Type*} [CommSemiring R]
    (f : ι → ArithmeticFunction R) (hf : ∀ i, f i 1 = 1) :
    ArithmeticFunction.eulerProduct f 1 = 1 := by
  classical
  let : UniformSpace R := ⊥
  let : UniformSpace (ArithmeticFunction R) :=
    .comap ((↑) : ArithmeticFunction R → (ℕ → R)) inferInstance
  have hcont : Continuous (fun g : ArithmeticFunction R => g 1) :=
    (continuous_apply 1).comp continuous_induced_dom
  change (∏' i, f i) 1 = 1
  by_cases h : Multipliable f
  · have ht := hcont.continuousAt.tendsto.comp h.hasProd
    have hconst : (fun s : Finset ι => (∏ i ∈ s, f i) 1) = fun _ => (1 : R) := by
      ext s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one]
        simp [hf a, ih]
    rw [Function.comp_def, hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  · rw [tprod_eq_one_of_not_multipliable h]
    simp

private lemma weierstrassCurve_LFunction_one (E : WeierstrassCurve.Affine ℚ) :
    E.LFunction 1 = 1 := by
  change ArithmeticFunction.eulerProduct _ 1 = 1
  refine eulerProduct_apply_one _ (fun p => ?_)
  simp [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H1 := by
  intro E hE N hN f hc
  let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
  let g : ℂ → ℂ := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hg_diff : Differentiable ℂ g := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  have hg_an : ∀ z : ℂ, AnalyticAt ℂ g z := fun z => hg_diff.analyticAt z
  have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 N := by
    change ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ZMod N) = 0
    simp [ModularGroup.T]
  have hw : Γ.strictWidthInfty = 1 := Subgroup.strictWidthInfty_eq_one_of_T_mem hT
  let a : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
  have hsum : ∀ s : ℂ, (2 : ℝ) < s.re → HasSum (LSeries.term a s) (g s) := by
    intro s hs
    have hL := CuspForm.hasSum_L (hk := (two_pos : (0 : ℤ) < 2)) (f := f) (s := s) (by norm_num; linarith)
    rw [hw] at hL
    have hs0 : s ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hs
      linarith
    have h1 : ((1 : ℝ) : ℂ) ^ (-s) * g s = g s := by
      simp
    rw [h1] at hL
    refine hL.congr_fun fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, Complex.zero_cpow hs0]
    · simp [LSeries.term, hn, a]
  have hsumm3 : LSeriesSummable a 3 := (hsum 3 (by norm_num)).summable
  have habs : LSeries.abscissaOfAbsConv a < ⊤ :=
    (LSeriesSummable.abscissaOfAbsConv_le hsumm3).trans_lt (EReal.coe_lt_top _)
  have hg_ne : g ≠ 0 := by
    intro hg0
    have ht1 : Filter.Tendsto (fun x : ℝ => LSeries a x) Filter.atTop (nhds (a 1)) :=
      LSeries.tendsto_atTop habs
    have hev : (fun x : ℝ => LSeries a x) =ᶠ[Filter.atTop] fun _ => (0 : ℂ) := by
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
      have hxs := hsum (x : ℂ) (by simpa using hx)
      rw [LSeries, hxs.tsum_eq, hg0, Pi.zero_apply]
    have ht0 : Filter.Tendsto (fun x : ℝ => LSeries a x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.congr' hev.symm
    have ha1 : a 1 = 0 := tendsto_nhds_unique ht1 ht0
    have ha1' : a 1 = 1 := by
      dsimp [a]
      rw [hc 1 le_rfl, weierstrassCurve_LFunction_one E]
      norm_num
    rw [ha1'] at ha1
    exact one_ne_zero ha1
  have hne_top : analyticOrderAt g 1 ≠ ⊤ := by
    rw [ne_eq, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hg_an]
    exact hg_ne
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne_top
  exact ⟨k, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hg_an 1)).mp hk.symm⟩
