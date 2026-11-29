import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

-- Analytic order of a matching weight-two cusp form, from the Euler factor at 1.
-- H1 is existence of the 2-Selmer growth exponent. H2 identifies it with that order.

section

open IsDedekindDomain WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The maximal ideal of the ring of integers of the completion of `K` at `v` contracts
to `v` itself. -/
theorem comap_maximalIdeal_adicCompletionIntegers (v : HeightOneSpectrum R) :
    (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)).comap
      (algebraMap R (v.adicCompletionIntegers K)) = v.asIdeal := by
  ext x
  rw [Ideal.mem_comap, ← valuation_lt_one_iff_mem (K := K)]
  refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
    (WithZero (Multiplicative ℤ))))).trans ?_
  rw [show ((algebraMap R (v.adicCompletionIntegers K) x : v.adicCompletionIntegers K) :
    v.adicCompletion K) = ((algebraMap R K x : K) : v.adicCompletion K) from rfl,
    valuedAdicCompletion_eq_valuation']

variable (v : HeightOneSpectrum R)

/-- Any element of the ring of integers of the completion is congruent to an element of `R`
modulo the maximal ideal. -/
theorem exists_valued_sub_lt_one (x : v.adicCompletionIntegers K) :
    ∃ a : R, Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a) < 1 := by
  -- approximate by an element of `K` first
  have hball : {y | Valued.v (y - (x : v.adicCompletion K)) < 1} ∈
      nhds (x : v.adicCompletion K) := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy ↦ by simpa using hy⟩
  obtain ⟨w, hwball, z, rfl⟩ :=
    mem_closure_iff_nhds.mp (denseRange_algebraMap (K := K) v _) _ hball
  rw [Set.mem_ofPred_eq] at hwball
  -- the approximating element is integral at `v`
  have hz1 : v.valuation K z ≤ 1 := by
    rw [show v.valuation K z = Valued.v (algebraMap K (v.adicCompletion K) z) from
      (v.valuedAdicCompletion_eq_valuation' z).symm]
    calc Valued.v (algebraMap K (v.adicCompletion K) z)
        = Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)
            + (x : v.adicCompletion K)) := by ring_nf
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) z - (x : v.adicCompletion K)))
            (Valued.v (x : v.adicCompletion K)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hwball.le x.2
  -- approximate the element of `K` by an element of `R`
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hz1 1
  refine ⟨a, ?_⟩
  have ha' : Valued.v (algebraMap K (v.adicCompletion K) z -
      algebraMap R (v.adicCompletion K) a) < 1 := by
    rw [IsScalarTower.algebraMap_apply R K (v.adicCompletion K), ← map_sub,
      show Valued.v (algebraMap K (v.adicCompletion K) (z - algebraMap R K a)) =
        v.valuation K (z - algebraMap R K a) from v.valuedAdicCompletion_eq_valuation' _,
      Valuation.map_sub_swap]
    simpa using ha
  calc Valued.v ((x : v.adicCompletion K) - algebraMap R (v.adicCompletion K) a)
      = Valued.v (((x : v.adicCompletion K) - algebraMap K (v.adicCompletion K) z)
          + (algebraMap K (v.adicCompletion K) z - algebraMap R (v.adicCompletion K) a)) := by
        ring_nf
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ < 1 := max_lt (by rwa [Valuation.map_sub_swap] at hwball) ha'

end IsDedekindDomain.HeightOneSpectrum


open ArithmeticFunction WeierstrassCurve NumberField IsDedekindDomain PowerSeries IsLocalRing
open UpperHalfPlane Filter
open scoped Topology

lemma localPowerSeries_constantCoeff
    {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
  simp [WeierstrassCurve.localPowerSeries]

lemma residueCard_eq_absNorm (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
  let e : (𝓞 K ⧸ v.asIdeal) ≃+*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) := by
    refine RingEquiv.ofBijective (Ideal.quotientMap (IsLocalRing.maximalIdeal _)
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K))
      (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)).symm)) ⟨?_, ?_⟩
    · exact Ideal.quotientMap_injective'
        (le_of_eq (v.comap_maximalIdeal_adicCompletionIntegers (K := K)))
    · intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := v.exists_valued_sub_lt_one (K := K) x
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      rw [Ideal.quotientMap_mk]
      refine (Ideal.Quotient.eq).mpr ?_
      refine (Valuation.mem_maximalIdeal_iff (v := (Valued.v : Valuation (v.adicCompletion K)
        ℤᵐ⁰))).mpr ?_
      rw [show ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x :
          v.adicCompletionIntegers K) : v.adicCompletion K) =
          algebraMap (𝓞 K) (v.adicCompletion K) a - (x : v.adicCompletion K) from rfl,
        Valuation.map_sub_swap]
      exact ha
  exact Nat.card_congr e.symm.toEquiv

lemma residueCard_isPrimePow (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    IsPrimePow (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))) := by
  rw [residueCard_eq_absNorm K v, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hmax : v.asIdeal.IsMaximal := v.isMaximal
  have hfield : Field (𝓞 K ⧸ v.asIdeal) := @Ideal.Quotient.field _ _ v.asIdeal hmax
  have hfinite : Finite (𝓞 K ⧸ v.asIdeal) := by
    haveI := hmax
    infer_instance
  have hfintype : Fintype (𝓞 K ⧸ v.asIdeal) := @Fintype.ofFinite _ hfinite
  rw [Nat.card_eq_fintype_card]
  exact @FiniteField.isPrimePow_card (𝓞 K ⧸ v.asIdeal) hfield hfintype

lemma lFunction_one (K : Type*) [Field K] [NumberField K] (W : WeierstrassCurve K) :
    W.LFunction 1 = 1 := by
  have hmul : W.LFunction.IsMultiplicative := by
    refine ArithmeticFunction.isMultiplicative_eulerProduct _ fun v => ?_
    refine ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      (residueCard_isPrimePow K v) _ (localPowerSeries_constantCoeff _)
  exact hmul.map_one

lemma tendsto_modular_L_coeff_one
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F) :
    Tendsto (fun x : ℝ => ModularForm.L (two_pos : (0 : ℤ) < 2) f x) atTop
      (nhds ((UpperHalfPlane.qExpansion 1 f).coeff 1)) := by
  let c : ℕ → ℂ := fun n => (UpperHalfPlane.qExpansion 1 f).coeff n
  have hs (x : ℝ) (hx : 2 < x) : LSeriesHasSum c x
      (ModularForm.L (two_pos : (0 : ℤ) < 2) f x) := by
    have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f (s := (x : ℂ))
      (by push_cast; simp only [Complex.ofReal_re]; linarith)
    rw [hw] at h
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at h
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
    have he : LSeries.term c x = fun n : ℕ => c n / (n : ℂ) ^ (x : ℂ) := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Complex.zero_cpow hx0]
      · exact LSeries.term_of_ne_zero hn.ne' _ _
    change HasSum (LSeries.term c x) _
    rw [he]
    exact h
  have ha := (hs 3 (by norm_num)).LSeriesSummable.abscissaOfAbsConv_le.trans_lt
    (EReal.coe_lt_top _)
  apply (LSeries.tendsto_atTop ha).congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  exact (hs x hx).LSeries_eq

lemma analytic_order_of_coeff_one
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] [CuspFormClass F Γ 2]
    (hw : Γ.strictWidthInfty = 1) (f : F)
    (hc : (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0) :
    ∃ a : ℕ, (∀ j : ℕ, j < a →
        iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 := by
  let L := ModularForm.L (two_pos : (0 : ℤ) < 2) f
  have hd : Differentiable ℂ L := CuspForm.differentiable_L _ f
  have hfin : analyticOrderAt L 1 ≠ ⊤ := by
    intro ht
    have hzero : L = fun _ => 0 :=
      (show AnalyticOnNhd ℂ L Set.univ from fun x _ => hd.analyticAt x).eq_of_eventuallyEq
        analyticOnNhd_const (analyticOrderAt_eq_top.mp ht)
    have hlim := tendsto_modular_L_coeff_one hw f
    change Tendsto (fun x : ℝ => L x) _ _ at hlim
    rw [hzero] at hlim
    exact hc (tendsto_nhds_unique hlim tendsto_const_nhds)
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp hfin
  exact ⟨a, (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hd.analyticAt 1)).mp ha.symm⟩

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let D : ℕ → ℕ := fun n =>
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n =>
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ r : ℕ, ∃ M : ℕ, ∀ n, M ≤ n →
      D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ r * (D n * s n)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ r a : ℕ,
      (let D : ℕ → ℕ := fun n =>
        Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
      let s : ℕ → ℕ := fun n =>
        Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
      ∃ M : ℕ, ∀ n, M ≤ n →
        D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ r * (D n * s n)) →
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
      r = a

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro hGrow hEq E _ N _ f hc
  have hcoeff : (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0 := by
    rw [hc 1 (by norm_num), lFunction_one ℚ E]
    norm_num
  obtain ⟨a, hlow, hne⟩ := analytic_order_of_coeff_one
    (CongruenceSubgroup.strictWidthInfty_Gamma0 N) f hcoeff
  let D : ℕ → ℕ := fun n =>
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let s : ℕ → ℕ := fun n =>
    Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  obtain ⟨r, M, hM⟩ := hGrow E
  have hr : r = a := hEq E N f hc r a ⟨M, hM⟩ hlow hne
  refine ⟨a, hlow, hne, M, ?_⟩
  intro n hn
  obtain ⟨hnz, hmul⟩ := hM n hn
  rw [hr] at hmul
  exact ⟨hnz, hmul⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R1
