import OMAStatements.S_mo_381292
import Mathlib.MeasureTheory.Integral.Pi

-- Problem: A certain expectation of a function of independent gammas
-- Upstream: formal-conjectures statements/mo-381292.lean:0 (declaration OMA.S_mo_381292.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_381292

open MeasureTheory ProbabilityTheory Filter OMA.S_mo_381292
open scoped Topology unitInterval

private lemma gammaMeasure_ae_nonneg {a r : ℝ} (_ha : 0 < a) (_hr : 0 < r) :
    ∀ᵐ y ∂(gammaMeasure a r), 0 ≤ y := by
  rw [ae_iff]
  have hset : {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 := by
    ext y
    simp
  rw [hset, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

private lemma integral_exp_neg_mul_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∫ y : ℝ, Real.exp (-((k : ℝ) * y)) ∂(gammaMeasure a r) = (r / (r + (k : ℝ))) ^ a := by
  have hg_meas : Measurable (gammaPDF a r) := (measurable_gammaPDFReal a r).ennreal_ofReal
  have hg_lt : ∀ᵐ y ∂volume, gammaPDF a r y < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hg_meas hg_lt]
  have hsmul : (fun y => (gammaPDF a r y).toReal • Real.exp (-((k : ℝ) * y))) =
      fun y => gammaPDFReal a r y * Real.exp (-((k : ℝ) * y)) := by
    ext y
    rw [smul_eq_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr y)]
  rw [hsmul]
  have hcompl : ∀ y ∉ Set.Ici (0 : ℝ), gammaPDFReal a r y * Real.exp (-((k : ℝ) * y)) = 0 := by
    intro y hy
    have hlt : y < 0 := not_le.mp hy
    simp [gammaPDFReal, hlt.not_ge]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Ici_eq_integral_Ioi]
  have hcongr : Set.EqOn (fun y => gammaPDFReal a r y * Real.exp (-((k : ℝ) * y)))
      (fun y => (r ^ a / Real.Gamma a) * (y ^ (a - 1) * Real.exp (-((r + (k : ℝ)) * y))))
      (Set.Ioi 0) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    simp only [gammaPDFReal, if_pos hy0]
    rw [mul_assoc, mul_assoc]
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hrk : 0 < r + (k : ℝ) := by positivity
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hrk]
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hG,
    one_div, Real.inv_rpow hrk.le, ← div_eq_mul_inv, Real.div_rpow hr.le hrk.le]

private lemma integrable_exp_neg_mul_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    Integrable (fun y : ℝ => Real.exp (-((k : ℝ) * y))) (gammaMeasure a r) := by
  have hprob : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 ?_
  filter_upwards [gammaMeasure_ae_nonneg ha hr] with y hy
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])

private lemma continuousOn_transformed {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ContinuousOn (transformed a b) (Set.Icc 0 1) := by
  refine continuousOn_finsetProd Finset.univ fun j _ => ?_
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [ContinuousWithinAt, if_pos rfl, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have htend : Tendsto (fun y : ℝ => (b j - Real.log y) ^ (-a j)) (𝓝[>] 0) (𝓝 0) := by
      have hlog : Tendsto (fun y : ℝ => -Real.log y) (𝓝[>] 0) atTop :=
        tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      have hsub : Tendsto (fun y : ℝ => b j - Real.log y) (𝓝[>] 0) atTop := by
        simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atTop hlog
      exact (tendsto_rpow_neg_atTop (ha j)).comp hsub
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hmem⟩ := htend ε hε
    refine ⟨δ, hδ, fun y hy hdist => ?_⟩
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hε
    · have hy_pos : y ∈ Set.Ioi (0 : ℝ) := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      rw [if_neg hy0]
      exact hmem hy_pos hdist
  · have hcont : ContinuousAt (fun y : ℝ => (b j - Real.log y) ^ (-a j)) z := by
      refine ContinuousAt.rpow (ContinuousAt.sub continuousAt_const (Real.continuousAt_log hz0))
        continuousAt_const ?_
      left
      have hlog : Real.log z ≤ 0 := Real.log_nonpos hz.1 hz.2
      linarith [hb j]
    have heq : (fun y : ℝ => if y = 0 then (0 : ℝ) else (b j - Real.log y) ^ (-a j)) =ᶠ[𝓝 z]
        (fun y : ℝ => (b j - Real.log y) ^ (-a j)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_ne hz0] with y hy
      exact if_neg hy
    exact (hcont.congr heq.symm).continuousWithinAt

private lemma transformed_mono {m : ℕ} (a b : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    transformed a b u ≤ transformed a b v := by
  refine Finset.prod_le_prod (fun j _ => by
    by_cases hu0 : u = 0
    · simp [hu0]
    · rw [if_neg hu0]
      exact Real.rpow_nonneg (by linarith [hb j, Real.log_nonpos hu (le_trans huv hv)]) _) fun j _ => ?_
  by_cases hu0 : u = 0
  · subst hu0
    rw [if_pos rfl]
    split_ifs with hv0
    · exact le_rfl
    · exact Real.rpow_nonneg (by linarith [hb j, Real.log_nonpos (le_trans hu huv) hv]) _
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv_pos : 0 < v := lt_of_lt_of_le hu_pos huv
    rw [if_neg hu0, if_neg hv_pos.ne']
    have hlogv : Real.log v ≤ 0 := Real.log_nonpos hv_pos.le hv
    have hposv : 0 < b j - Real.log v := by linarith [hb j]
    have hle : b j - Real.log v ≤ b j - Real.log u := by
      linarith [Real.log_le_log hu_pos huv]
    exact Real.rpow_le_rpow_of_nonpos hposv hle (by linarith [ha j])

private lemma polyLo_le_eval (p : Polynomial ℝ) {u z v : ℝ}
    (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) :
    polyLo p u v ≤ p.eval z := by
  rw [polyLo, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have huk : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
  have hzk : z ^ k ≤ v ^ k := pow_le_pow_left₀ (le_trans hu huz) hzv k
  by_cases hc : 0 ≤ p.coeff k
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left huk hc)
  · have hc' : p.coeff k ≤ 0 := le_of_not_ge hc
    exact min_le_of_right_le (mul_le_mul_of_nonpos_left hzk hc')

private lemma eval_le_polyHi (p : Polynomial ℝ) {u z v : ℝ}
    (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) :
    p.eval z ≤ polyHi p u v := by
  rw [polyHi, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have huk : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
  have hzk : z ^ k ≤ v ^ k := pow_le_pow_left₀ (le_trans hu huz) hzv k
  by_cases hc : 0 ≤ p.coeff k
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hzk hc)
  · have hc' : p.coeff k ≤ 0 := le_of_not_ge hc
    exact le_max_of_le_left (mul_le_mul_of_nonpos_left huk hc')

private lemma integral_Z_pow {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) :
    ∫ x : Fin n → ℝ, (Real.exp (-∑ i, x i)) ^ k ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹) =
      ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have hexp : (fun x : Fin n → ℝ => (Real.exp (-∑ i, x i)) ^ k) =
      fun x => ∏ i, Real.exp (-((k : ℝ) * x i)) := by
    ext x
    rw [← Real.exp_nat_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hexp, MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (fun _ y => Real.exp (-((k : ℝ) * y)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_exp_neg_mul_gammaMeasure (hα i) (inv_pos.mpr (hβ i)) k]
  have hbi_pos : 0 < β i := hβ i
  have hpos : 0 < 1 + β i * (k : ℝ) := by positivity
  have hdiv : (β i)⁻¹ / ((β i)⁻¹ + (k : ℝ)) = (1 + β i * (k : ℝ))⁻¹ := by
    have hbi : β i ≠ 0 := hbi_pos.ne'
    have hden : (β i)⁻¹ + (k : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hdiv, Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]

private lemma integrable_Z_pow {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (k : ℕ) :
    Integrable (fun x : Fin n → ℝ => (Real.exp (-∑ i, x i)) ^ k)
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) := fun i =>
    isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have hexp : (fun x : Fin n → ℝ => (Real.exp (-∑ i, x i)) ^ k) =
      fun x => ∏ i, Real.exp (-((k : ℝ) * x i)) := by
    ext x
    rw [← Real.exp_nat_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hexp]
  exact Integrable.fintype_prod fun i =>
    integrable_exp_neg_mul_gammaMeasure (hα i) (inv_pos.mpr (hβ i)) k

private lemma integral_poly_eval_Z {n : ℕ} (α β : Fin n → ℝ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) :
    (Integrable (fun x : Fin n → ℝ => p.eval (Real.exp (-∑ i, x i)))
      (Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹))) ∧
    ∫ x : Fin n → ℝ, p.eval (Real.exp (-∑ i, x i))
        ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹) =
      p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  let μ := Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
  have hev : (fun x : Fin n → ℝ => p.eval (Real.exp (-∑ i, x i))) =
      fun x => ∑ k ∈ p.support, p.coeff k * (Real.exp (-∑ i, x i)) ^ k := by
    ext x
    rw [Polynomial.eval_eq_sum]
    rfl
  rw [hev]
  have hint : ∀ k ∈ p.support,
      Integrable (fun x : Fin n → ℝ => p.coeff k * (Real.exp (-∑ i, x i)) ^ k) μ :=
    fun k _ => (integrable_Z_pow α β hα hβ k).const_mul _
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_Z_pow α β hα hβ k]

end OMA.P_mo_381292

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro m n a b α β ha hb hα hβ
  dsimp only
  let μ : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi fun i => ProbabilityTheory.gammaMeasure (α i) (β i)⁻¹
  have : ∀ i, MeasureTheory.IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (α i) (β i)⁻¹) :=
    fun i => ProbabilityTheory.isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have : MeasureTheory.IsProbabilityMeasure μ := inferInstance
  let Z : (Fin n → ℝ) → ℝ := fun x => Real.exp (-∑ i, x i)
  have hae_coord : ∀ᵐ x ∂μ, ∀ i, 0 ≤ x i :=
    MeasureTheory.ae_all_iff.mpr fun i =>
      MeasureTheory.Measure.tendsto_eval_ae_ae
        (OMA.P_mo_381292.gammaMeasure_ae_nonneg (hα i) (inv_pos.mpr (hβ i)))
  have hZ_ae : ∀ᵐ x ∂μ, Z x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hae_coord] with x hx
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hE_eq : (fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j)) =
      fun x => OMA.S_mo_381292.transformed a b (Z x) := by
    ext x
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_neg (Real.exp_ne_zero _), Real.log_exp]
    ring_nf
  have hE_int : MeasureTheory.Integrable (fun x : Fin n → ℝ => OMA.S_mo_381292.transformed a b (Z x)) μ := by
    rw [← hE_eq]
    have hmeas : Measurable (fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j)) := by
      refine Finset.measurable_prod _ fun j _ => ?_
      exact ((Finset.measurable_sum _ fun i _ => measurable_pi_apply i).const_add _).pow_const _
    refine MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (∏ j, (b j) ^ (-a j)) ?_
    filter_upwards [hae_coord] with x hx
    have hsum : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    have hprod_nonneg : 0 ≤ ∏ j, (b j + ∑ i, x i) ^ (-a j) := by
      refine Finset.prod_nonneg fun j _ => ?_
      exact Real.rpow_nonneg (by linarith [hb j]) _
    rw [Real.norm_of_nonneg hprod_nonneg]
    refine Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (by linarith [hb j]) _) fun j _ => ?_
    exact Real.rpow_le_rpow_of_nonpos (hb j) (by linarith) (by linarith [ha j])
  have hbridge : ∀ (N : ℕ) (ε : ℝ),
      (∀ z ∈ Set.Icc (0 : ℝ) 1,
        |(OMA.S_mo_381292.approximationPoly a b N).eval z - OMA.S_mo_381292.transformed a b z| ≤ ε) →
      |OMA.S_mo_381292.approximation a b α β N - ∫ x, ∏ j, (b j + ∑ i, x i) ^ (-a j) ∂μ| ≤ ε := by
    intro N ε hbound
    obtain ⟨hP_int, hP_eq⟩ :=
      OMA.P_mo_381292.integral_poly_eval_Z α β hα hβ (OMA.S_mo_381292.approximationPoly a b N)
    have hA_eq : OMA.S_mo_381292.approximation a b α β N =
        ∫ x, (OMA.S_mo_381292.approximationPoly a b N).eval (Z x) ∂μ := by
      rw [OMA.S_mo_381292.approximation, hP_eq]
    rw [hA_eq, hE_eq, ← MeasureTheory.integral_sub hP_int hE_int]
    refine (MeasureTheory.abs_integral_le_integral_abs).trans ?_
    calc
      ∫ x, |(OMA.S_mo_381292.approximationPoly a b N).eval (Z x) -
          OMA.S_mo_381292.transformed a b (Z x)| ∂μ
        ≤ ∫ _x : Fin n → ℝ, ε ∂μ := by
          refine MeasureTheory.integral_mono_ae (hP_int.sub hE_int).abs
            (MeasureTheory.integrable_const ε) ?_
          filter_upwards [hZ_ae] with x hx
          exact hbound (Z x) hx
      _ = ε := by simp
  constructor
  · let f : C(unitInterval, ℝ) :=
      ⟨fun z : unitInterval => OMA.S_mo_381292.transformed a b z,
        (OMA.P_mo_381292.continuousOn_transformed a b ha hb).domRestrict⟩
    have hpoly_bern : ∀ (N : ℕ) (z : unitInterval),
        (OMA.S_mo_381292.approximationPoly a b N).eval (z : ℝ) = bernsteinApproximation N f z := by
      intro N z
      rw [OMA.S_mo_381292.approximationPoly, Polynomial.eval_finsetSum, bernsteinApproximation.apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, smul_eq_mul]
      simp [bernstein, Polynomial.toContinuousMapOn, f, bernstein.z]
      left
      rfl
    have hbern : Filter.Tendsto (fun N : ℕ => bernsteinApproximation N f) Filter.atTop (nhds f) :=
      bernsteinApproximation_uniform f
    rw [Metric.tendsto_atTop] at hbern ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hbern (ε / 2) (half_pos hε)
    refine ⟨M, fun N hN => ?_⟩
    have hle : |OMA.S_mo_381292.approximation a b α β N - ∫ x, ∏ j, (b j + ∑ i, x i) ^ (-a j) ∂μ| ≤
        ε / 2 := by
      refine hbridge N (ε / 2) fun z hz => ?_
      let zI : unitInterval := ⟨z, hz⟩
      rw [show (OMA.S_mo_381292.approximationPoly a b N).eval z = bernsteinApproximation N f zI
        from hpoly_bern N zI]
      change dist (bernsteinApproximation N f zI) (f zI) ≤ ε / 2
      exact (ContinuousMap.dist_apply_le_dist zI).trans (hM N hN).le
    rw [Real.dist_eq]
    linarith
  · intro N K e ⟨hK, hmesh⟩
    refine hbridge N e fun z hz => ?_
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hj_ex : ∃ j : Fin K, (j : ℝ) / K ≤ z ∧ z ≤ ((j : ℝ) + 1) / K := by
      by_cases hz1 : z = 1
      · refine ⟨⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩, ?_, ?_⟩
        · have hk1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
            rw [Nat.cast_sub hK, Nat.cast_one]
          rw [hz1, hk1, div_le_one hK_pos]
          linarith
        · have hk1 : ((K - 1 : ℕ) : ℝ) + 1 = K := by
            rw [Nat.cast_sub hK, Nat.cast_one]
            ring
          rw [hz1, hk1, div_self hK_pos.ne']
      · have hz_lt : z < 1 := lt_of_le_of_ne hz.2 hz1
        let k : ℕ := Nat.floor (z * K)
        have hk_lt : k < K := by
          rw [Nat.floor_lt (mul_nonneg hz.1 hK_pos.le)]
          nlinarith
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · rw [div_le_iff₀ hK_pos]
          exact Nat.floor_le (mul_nonneg hz.1 hK_pos.le)
        · rw [le_div_iff₀ hK_pos]
          exact (Nat.lt_floor_add_one (z * K)).le
    obtain ⟨j, hj1, hj2⟩ := hj_ex
    obtain ⟨hhi, hlo⟩ := hmesh j
    have hu0 : 0 ≤ (j : ℝ) / K := div_nonneg (Nat.cast_nonneg _) hK_pos.le
    have hv1 : ((j : ℝ) + 1) / K ≤ 1 := by
      rw [div_le_one hK_pos]
      exact_mod_cast j.isLt
    have hmono1 : OMA.S_mo_381292.transformed a b ((j : ℝ) / K) ≤ OMA.S_mo_381292.transformed a b z :=
      OMA.P_mo_381292.transformed_mono a b ha hb hu0 hj1 (le_trans hj2 hv1)
    have hmono2 : OMA.S_mo_381292.transformed a b z ≤
        OMA.S_mo_381292.transformed a b (((j : ℝ) + 1) / K) :=
      OMA.P_mo_381292.transformed_mono a b ha hb (le_trans hu0 hj1) hj2 hv1
    have hp1 : OMA.S_mo_381292.polyLo (OMA.S_mo_381292.approximationPoly a b N)
        ((j : ℝ) / K) (((j : ℝ) + 1) / K) ≤ (OMA.S_mo_381292.approximationPoly a b N).eval z :=
      OMA.P_mo_381292.polyLo_le_eval _ hu0 hj1 hj2
    have hp2 : (OMA.S_mo_381292.approximationPoly a b N).eval z ≤
        OMA.S_mo_381292.polyHi (OMA.S_mo_381292.approximationPoly a b N)
          ((j : ℝ) / K) (((j : ℝ) + 1) / K) :=
      OMA.P_mo_381292.eval_le_polyHi _ hu0 hj1 hj2
    rw [abs_le]
    constructor <;> linarith
