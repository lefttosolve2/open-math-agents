import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

namespace BSDModularityFiniteOrderH4

open Complex Filter Set
open scoped Topology

private lemma eulerProduct_apply_one {ι R : Type*} [CommSemiring R]
    (g : ι → ArithmeticFunction R) (hg : ∀ i, g i 1 = 1) :
    ArithmeticFunction.eulerProduct g 1 = 1 := by
  classical
  let _ : UniformSpace R := ⊥
  let _ : UniformSpace (ArithmeticFunction R) := ArithmeticFunction.uniformSpace
  have : DiscreteTopology R := ⟨rfl⟩
  have hprod : ∀ s : Finset ι, (∏ i ∈ s, g i) 1 = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, ArithmeticFunction.mul_apply_one, hg, ih, one_mul]
  by_cases hm : Multipliable g
  · have hcont : Continuous (fun h : ArithmeticFunction R ↦ (h : ℕ → R) 1) :=
      (continuous_apply 1).comp continuous_induced_dom
    have ht : Filter.Tendsto (fun s : Finset ι ↦ (∏ i ∈ s, g i) 1) Filter.atTop
        (nhds (ArithmeticFunction.eulerProduct g 1)) := (hcont.tendsto _).comp hm.hasProd
    simp_rw [hprod] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  · rw [ArithmeticFunction.eulerProduct, tprod_eq_one_of_not_multipliable hm]
    simp

private lemma lFunction_apply_one (E : WeierstrassCurve.Affine ℚ) :
    E.LFunction 1 = 1 := by
  unfold WeierstrassCurve.LFunction
  apply eulerProduct_apply_one
  intro p
  simp [WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries]

private lemma hecke_hasSum_of_two_lt {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {s : ℂ} (hs : 2 < s.re) :
    HasSum (LSeries.term (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s)
      (ModularForm.L (two_pos : (0 : ℤ) < 2) f s) := by
  have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := s) (by push_cast; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N] at h
  simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    linarith
  have he : LSeries.term (fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s =
      fun n : ℕ ↦ (UpperHalfPlane.qExpansion 1 f).coeff n / (n : ℂ) ^ s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Complex.zero_cpow hs0]
    · rw [LSeries.term_of_ne_zero hn.ne']
  rwa [← he] at h

theorem main_proof :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro E _ N _ f hc
  set F : ℂ → ℂ := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  set c : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
  have hc1 : c 1 = 1 := by
    dsimp [c]
    rw [hc 1 le_rfl, lFunction_apply_one E, Int.cast_one]
  have hdiff : Differentiable ℂ F := CuspForm.differentiable_L _ f
  have hfin : analyticOrderAt F 1 ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have hzero : ∀ s : ℂ, F s = 0 := fun s ↦
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (U := Set.univ)
        (fun z _ ↦ hdiff.analyticAt z) isPreconnected_univ (Set.mem_univ 1) htop (Set.mem_univ s)
    have hev : (fun x : ℝ ↦ LSeries c x) =ᶠ[Filter.atTop] 0 := by
      filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
      have hsum := hecke_hasSum_of_two_lt f (s := (x : ℂ)) (by simpa using hx)
      change LSeries c (x : ℂ) = 0
      rw [LSeries, hsum.tsum_eq]
      exact hzero (x : ℂ)
    rcases LSeries_eventually_eq_zero_iff'.mp hev with h0 | habs
    · have h10 : c 1 = 0 := h0 1 one_ne_zero
      rw [hc1] at h10
      exact one_ne_zero h10
    · have hsum3 : LSeriesSummable c 3 :=
        (hecke_hasSum_of_two_lt f (s := (3 : ℂ)) (by norm_num)).summable
      have hle := hsum3.abscissaOfAbsConv_le
      rw [habs] at hle
      simp at hle
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hfin
  refine ⟨a, ?_⟩
  rw [(hdiff.analyticAt 1).meromorphicOrderAt_eq, ← ha, ENat.map_natCast]
  rfl

end BSDModularityFiniteOrderH4

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 :=
  BSDModularityFiniteOrderH4.main_proof
