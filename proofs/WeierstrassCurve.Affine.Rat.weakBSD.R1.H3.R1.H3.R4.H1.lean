import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4

/-! Proof of step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H1`:
for any elliptic curve `E` over `ℚ` and any weight-2 cusp form `f ∈ S₂(Γ₀(N))` whose
`q`-expansion coefficients match `E.LFunction` for `n ≥ 1`, the Hecke L-function
`ModularForm.L two_pos f` has a finite first nonvanishing Taylor derivative at `s = 1`. -/

namespace OMA.Proof_weakBSD_R1_H3_R1_H3_R4_H1

open Filter Topology

private lemma isMultiplicative_localEulerFactor {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  unfold WeierstrassCurve.localEulerFactor
  have h1 : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
    unfold WeierstrassCurve.localPowerSeries
    simp [PowerSeries.constantCoeff_invOfUnit]
  by_cases hfin : Finite (IsLocalRing.ResidueField R)
  · have hpp : IsPrimePow (Nat.card (IsLocalRing.ResidueField R)) := by
      let : Fintype (IsLocalRing.ResidueField R) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      exact FiniteField.isPrimePow_card (IsLocalRing.ResidueField R)
    exact ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ hpp _ h1
  · have hzero : Nat.card (IsLocalRing.ResidueField R) = 0 := by
      have : Infinite (IsLocalRing.ResidueField R) := not_finite_iff_infinite.mp hfin
      exact Nat.card_eq_zero_of_infinite
    rw [hzero]
    have hof0 : ArithmeticFunction.ofPowerSeries 0 (W.localPowerSeries R) = 1 := by
      ext n
      cases n with
      | zero => simp [ArithmeticFunction.ofPowerSeries]
      | succ k =>
        cases k with
        | zero => simp [ArithmeticFunction.ofPowerSeries, h1]
        | succ m => simp [ArithmeticFunction.ofPowerSeries, h1]
    rw [hof0]
    exact ArithmeticFunction.isMultiplicative_one

private lemma LFunction_one (E : WeierstrassCurve.Affine ℚ) : E.LFunction 1 = 1 := by
  unfold WeierstrassCurve.LFunction
  exact (ArithmeticFunction.isMultiplicative_eulerProduct _ fun p =>
    isMultiplicative_localEulerFactor _).map_one

private lemma exists_iteratedDeriv_ne_zero (E : WeierstrassCurve.Affine ℚ) (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hc : ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) :
    ∃ a : ℕ, iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := by
  let M : ℂ → ℂ := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  let c : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  have hdiff : Differentiable ℂ M := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  have hEq : ∀ s : ℂ, 2 < s.re → M s = LSeries c s := fun s hs =>
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.hecke_eq_dirichlet_of_two_lt
      (by simp) f c hc hs
  have hsum3 : LSeriesSummable c (3 : ℂ) := by
    have hL := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := (3 : ℂ)) (by norm_num)
    have hw : ((CongruenceSubgroup.Gamma0 N).map
        (Matrix.SpecialLinearGroup.mapGL ℝ)).strictWidthInfty = 1 := by simp
    rw [hw] at hL
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hL
    have he : LSeries.term c (3 : ℂ) =
        fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ (3 : ℂ) := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Complex.zero_cpow (by norm_num : (3 : ℂ) ≠ 0)]
      · rw [LSeries.term_of_ne_zero hn.ne', hc n hn]
    rw [LSeriesSummable, he]
    exact hL.summable
  by_contra hall
  push Not at hall
  have han1 : AnalyticAt ℂ M 1 := hdiff.analyticAt 1
  have hord_top : analyticOrderAt M 1 = ⊤ := by
    by_contra hne_top
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.mp hne_top
    have hne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han1).mp hn).2
    exact hne (hall n)
  have hev0 : M =ᶠ[nhds (1 : ℂ)] 0 := analyticOrderAt_eq_top.mp hord_top
  have hM0 : ∀ z : ℂ, M z = 0 := fun z =>
    (show AnalyticOnNhd ℂ M Set.univ from fun w _ => hdiff.analyticAt w).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 1) hev0 (Set.mem_univ z)
  have habs : LSeries.abscissaOfAbsConv c < ⊤ :=
    lt_of_le_of_lt hsum3.abscissaOfAbsConv_le (EReal.coe_lt_top _)
  have htend : Tendsto (fun t : ℝ => LSeries c (t : ℂ)) atTop (nhds (c 1)) :=
    LSeries.tendsto_atTop habs
  have htend0 : Tendsto (fun t : ℝ => LSeries c (t : ℂ)) atTop (nhds (0 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with t ht
    have hre : 2 < (t : ℂ).re := by simpa using ht
    rw [← hEq (t : ℂ) hre, hM0]
  have hc1 : c 1 = 0 := tendsto_nhds_unique htend htend0
  have hc1_one : c 1 = 1 := by simp [c, LFunction_one E]
  exact one_ne_zero (hc1_one.symm.trans hc1)

end OMA.Proof_weakBSD_R1_H3_R1_H3_R4_H1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4.H1 := by
  classical
  intro E hE N hN f hc
  have hex := OMA.Proof_weakBSD_R1_H3_R1_H3_R4_H1.exists_iteratedDeriv_ne_zero E N f hc
  exact ⟨Nat.find hex, fun j hj => not_not.mp (Nat.find_min hex hj), Nat.find_spec hex⟩
