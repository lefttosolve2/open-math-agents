import OMAStatements.S_mo_381292
import Mathlib

-- Proof of pending statement mo-381292 (pull request 141334), verified faithful against
-- MathOverflow 381292: convergent Bernstein-Laplace approximation and certified mesh error
-- bounds for E[prod_j (b_j + sum_i Y_i)^(-a_j)] with independent Gamma(alpha_i, beta_i) variables.

open OMA.S_mo_381292 MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators unitInterval

namespace Mo381292Proof

lemma transformed_factor_continuousOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun z : ℝ => if z = 0 then (0 : ℝ) else (b - Real.log z) ^ (-a)) (Icc 0 1) := by
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    let M : ℝ := ε ^ (-(1 / a))
    have hM_pos : 0 < M := Real.rpow_pos_of_pos hε _
    let δ : ℝ := min (1 / 2) (Real.exp (b - M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.exp_pos _)
    refine ⟨δ, hδ_pos, fun y hy hdist => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1] at hdist
    simp only [ite_true]
    by_cases hy0 : y = 0
    · subst hy0; simp [hε]
    · rw [if_neg hy0, Real.dist_eq, sub_zero]
      have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
      have hlog_le : Real.log y ≤ 0 := Real.log_nonpos hy_pos.le hy.2
      have hbase_pos : 0 < b - Real.log y := by linarith
      have hrpow_pos : 0 < (b - Real.log y) ^ (-a) := Real.rpow_pos_of_pos hbase_pos _
      rw [abs_of_pos hrpow_pos]
      have hlt_exp : y < Real.exp (b - M) := lt_of_lt_of_le hdist (min_le_right _ _)
      have hlog_lt : Real.log y < b - M := by
        rw [← Real.log_exp (b - M)]
        exact Real.log_lt_log hy_pos hlt_exp
      have hM_lt : M < b - Real.log y := by linarith
      have hpow_lt : (b - Real.log y) ^ (-a) < M ^ (-a) :=
        Real.rpow_lt_rpow_of_neg hM_pos hM_lt (by linarith)
      have hM_pow : M ^ (-a) = ε := by
        dsimp [M]
        rw [← Real.rpow_mul hε.le]
        have hexp : -(1 / a) * -a = 1 := by field_simp [ha.ne']
        rw [hexp, Real.rpow_one]
      linarith
  · have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
    have hlog_le : Real.log z ≤ 0 := Real.log_nonpos hz_pos.le hz.2
    have hbase_pos : 0 < b - Real.log z := by linarith
    have hcont : ContinuousAt (fun y : ℝ => (b - Real.log y) ^ (-a)) z := by
      have h1 : ContinuousAt (fun y : ℝ => b - Real.log y) z :=
        continuousAt_const.sub (Real.continuousAt_log hz0)
      exact h1.rpow_const (Or.inl hbase_pos.ne')
    have hev : (fun y : ℝ => if y = 0 then (0 : ℝ) else (b - Real.log y) ^ (-a)) =ᶠ[𝓝 z]
        (fun y : ℝ => (b - Real.log y) ^ (-a)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hz_pos] with y hy
      rw [if_neg (ne_of_gt hy)]
    exact (hcont.congr hev.symm).continuousWithinAt

lemma transformed_continuousOn {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    ContinuousOn (transformed a b) (Icc 0 1) := by
  unfold transformed
  exact continuousOn_finset_prod _ fun j _ => transformed_factor_continuousOn (ha j) (hb j)

lemma transformed_nonneg {m : ℕ} {a b : Fin m → ℝ}
    (hb : ∀ j, 0 < b j) {z : ℝ} (hz : z ∈ Icc 0 1) :
    0 ≤ transformed a b z := by
  unfold transformed
  refine Finset.prod_nonneg fun j _ => ?_
  by_cases hz0 : z = 0
  · simp [hz0]
  · rw [if_neg hz0]
    have hz_pos : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
    have hlog_le : Real.log z ≤ 0 := Real.log_nonpos hz_pos.le hz.2
    exact Real.rpow_nonneg (by linarith [hb j]) _

lemma transformed_monotoneOn {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) :
    MonotoneOn (transformed a b) (Icc 0 1) := by
  intro x hx y hy hxy
  unfold transformed
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
  · by_cases hx0 : x = 0
    · simp [hx0]
    · rw [if_neg hx0]
      have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      exact Real.rpow_nonneg (by linarith [hb j, Real.log_nonpos hx_pos.le hx.2]) _
  · by_cases hx0 : x = 0
    · rw [if_pos hx0]
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [if_neg hy0]
        have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
        exact Real.rpow_nonneg (by linarith [hb j, Real.log_nonpos hy_pos.le hy.2]) _
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
      rw [if_neg hx0, if_neg hy_pos.ne']
      have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hx_pos hxy
      have hby_pos : 0 < b j - Real.log y := by
        linarith [hb j, Real.log_nonpos hy_pos.le hy.2]
      exact Real.rpow_le_rpow_of_nonpos hby_pos (by linarith) (by linarith [ha j])

lemma poly_enclosure {p : Polynomial ℝ} {u z v : ℝ} (hu : 0 ≤ u) (huz : u ≤ z) (hzv : z ≤ v) :
    polyLo p u v ≤ p.eval z ∧ p.eval z ≤ polyHi p u v := by
  rw [Polynomial.eval_eq_sum]
  unfold polyLo polyHi Polynomial.sum
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have hpow1 : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
    have hpow2 : z ^ k ≤ v ^ k := pow_le_pow_left₀ (le_trans hu huz) hzv k
    rcases le_or_gt 0 (p.coeff k) with hc | hc
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hpow1 hc)
    · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hpow2 hc.le)
  · refine Finset.sum_le_sum fun k _ => ?_
    have hpow1 : u ^ k ≤ z ^ k := pow_le_pow_left₀ hu huz k
    have hpow2 : z ^ k ≤ v ^ k := pow_le_pow_left₀ (le_trans hu huz) hzv k
    rcases le_or_gt 0 (p.coeff k) with hc | hc
    · exact le_trans (mul_le_mul_of_nonneg_left hpow2 hc) (le_max_right _ _)
    · exact le_trans (mul_le_mul_of_nonpos_left hpow1 hc.le) (le_max_left _ _)

lemma certified_uniform_bound {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) {N K : ℕ} {e : ℝ}
    (hcert : certified a b N K e) {z : ℝ} (hz : z ∈ Icc 0 1) :
    |(approximationPoly a b N).eval z - transformed a b z| ≤ e := by
  rcases hcert with ⟨hK_pos, hcell⟩
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let jnat : ℕ := min (K - 1) ⌊z * (K : ℝ)⌋₊
  have hj_lt : jnat < K := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hK_pos Nat.zero_lt_one)
  let j : Fin K := ⟨jnat, hj_lt⟩
  let u : ℝ := (j : ℝ) / (K : ℝ)
  let v : ℝ := ((j : ℝ) + 1) / (K : ℝ)
  have hu0 : 0 ≤ u := by positivity
  have hv1 : v ≤ 1 := by
    dsimp [v]
    rw [div_le_one hK_real]
    have : (j : ℕ) + 1 ≤ K := j.isLt
    exact_mod_cast this
  have huz : u ≤ z := by
    dsimp [u]
    rw [div_le_iff₀ hK_real]
    have hle : (jnat : ℝ) ≤ (⌊z * (K : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right (K - 1) _
    exact le_trans hle (Nat.floor_le (by nlinarith [hz.1]))
  have hzv : z ≤ v := by
    dsimp [v]
    rw [le_div_iff₀ hK_real]
    by_cases hmin : K - 1 ≤ ⌊z * (K : ℝ)⌋₊
    · have hj_eq : jnat = K - 1 := min_eq_left hmin
      have hsum : (jnat : ℝ) + 1 = (K : ℝ) := by
        rw [hj_eq]
        have : K - 1 + 1 = K := Nat.sub_add_cancel hK_pos
        exact_mod_cast this
      change z * (K : ℝ) ≤ (jnat : ℝ) + 1
      rw [hsum]
      nlinarith [hz.2]
    · push Not at hmin
      have hj_eq : jnat = ⌊z * (K : ℝ)⌋₊ := min_eq_right hmin.le
      change z * (K : ℝ) ≤ (jnat : ℝ) + 1
      rw [hj_eq]
      exact (Nat.lt_floor_add_one (z * (K : ℝ))).le
  have hpe := poly_enclosure (p := approximationPoly a b N) hu0 huz hzv
  have htu : transformed a b u ≤ transformed a b z :=
    transformed_monotoneOn ha hb ⟨hu0, le_trans huz hz.2⟩ hz huz
  have htv : transformed a b z ≤ transformed a b v :=
    transformed_monotoneOn ha hb hz ⟨le_trans (le_trans hu0 huz) hzv, hv1⟩ hzv
  obtain ⟨hhi, hlo⟩ := hcell j
  rw [abs_le]
  constructor <;> linarith [hpe.1, hpe.2, htu, htv, hhi, hlo]

lemma measurable_gammaPDF_aux (α r : ℝ) : Measurable (gammaPDF α r) := by
  unfold gammaPDF gammaPDFReal
  refine Measurable.ennreal_ofReal ?_
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  exact ((measurable_const.mul (measurable_id.pow_const (α - 1))).mul
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg))

lemma gamma_laplace_nat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    (∫ x : ℝ, (Real.exp (-x)) ^ k ∂gammaMeasure α β⁻¹) = (1 + β * (k : ℝ)) ^ (-α) := by
  have hr_pos : 0 < β⁻¹ := inv_pos.mpr hβ
  have hrk_pos : 0 < β⁻¹ + (k : ℝ) := by positivity
  have h1bk_pos : 0 < 1 + β * (k : ℝ) := by positivity
  have hpow_eq : ∀ x : ℝ, (Real.exp (-x)) ^ k = Real.exp (-((k : ℝ) * x)) := by
    intro x
    rw [← Real.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow_eq]
  unfold gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_gammaPDF_aux α β⁻¹) (ae_of_all _ fun _ => by unfold gammaPDF; exact ENNReal.ofReal_lt_top)]
  have hscale : ∀ x : ℝ, (gammaPDF α β⁻¹ x).toReal • Real.exp (-((k : ℝ) * x)) =
      (1 + β * (k : ℝ)) ^ (-α) * gammaPDFReal α (β⁻¹ + (k : ℝ)) x := by
    intro x
    rw [smul_eq_mul, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα hr_pos x)]
    unfold gammaPDFReal
    by_cases hx : 0 ≤ x
    · rw [if_pos hx, if_pos hx]
      have hrat : (β⁻¹ / (β⁻¹ + (k : ℝ))) ^ α = (1 + β * (k : ℝ)) ^ (-α) := by
        have hEq : β⁻¹ / (β⁻¹ + (k : ℝ)) = (1 + β * (k : ℝ))⁻¹ := by
          field_simp [hβ.ne', h1bk_pos.ne', hrk_pos.ne']
        rw [hEq, Real.inv_rpow h1bk_pos.le, Real.rpow_neg h1bk_pos.le]
      have hexp : Real.exp (-(β⁻¹ * x)) * Real.exp (-((k : ℝ) * x)) =
          Real.exp (-((β⁻¹ + (k : ℝ)) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hr_pow : (β⁻¹ : ℝ) ^ α = (1 + β * (k : ℝ)) ^ (-α) * (β⁻¹ + (k : ℝ)) ^ α := by
        rw [← hrat, Real.div_rpow hr_pos.le hrk_pos.le,
            div_mul_cancel₀ _ (Real.rpow_pos_of_pos hrk_pos α).ne']
      calc
        β⁻¹ ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(β⁻¹ * x)) * Real.exp (-((k : ℝ) * x))
            = (β⁻¹ ^ α / Real.Gamma α * x ^ (α - 1)) * (Real.exp (-(β⁻¹ * x)) * Real.exp (-((k : ℝ) * x))) := by ring
        _ = (β⁻¹ ^ α / Real.Gamma α * x ^ (α - 1)) * Real.exp (-((β⁻¹ + (k : ℝ)) * x)) := by rw [hexp]
        _ = (1 + β * (k : ℝ)) ^ (-α) *
              ((β⁻¹ + (k : ℝ)) ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-((β⁻¹ + (k : ℝ)) * x))) := by
              rw [hr_pow]; ring
    · rw [if_neg hx, if_neg hx]; ring
  simp_rw [hscale]
  rw [integral_const_mul]
  have hint_one : (∫ x : ℝ, gammaPDFReal α (β⁻¹ + (k : ℝ)) x ∂volume) = 1 := by
    have hprob : IsProbabilityMeasure (gammaMeasure α (β⁻¹ + (k : ℝ))) :=
      isProbabilityMeasure_gammaMeasure hα hrk_pos
    have h1 : (∫ x : ℝ, (1 : ℝ) ∂gammaMeasure α (β⁻¹ + (k : ℝ))) = 1 := by
      simp [probReal_univ]
    unfold gammaMeasure at h1
    rw [integral_withDensity_eq_integral_toReal_smul
        (measurable_gammaPDF_aux α (β⁻¹ + (k : ℝ)))
        (ae_of_all _ fun _ => by unfold gammaPDF; exact ENNReal.ofReal_lt_top)] at h1
    simpa [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα hrk_pos _)] using h1
  rw [hint_one, mul_one]

lemma gamma_ae_nonneg {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᵐ x : ℝ ∂gammaMeasure α β⁻¹, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
  rw [hset]
  unfold gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  have hzero : ∀ x ∈ Set.Iio (0 : ℝ), gammaPDF α β⁻¹ x = 0 := by
    intro x hx
    have hlt : x < 0 := Set.mem_Iio.mp hx
    rw [gammaPDF, gammaPDFReal, if_neg (not_le.mpr hlt), ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun measurableSet_Iio hzero, lintegral_zero]

lemma pi_gamma_ae_nonneg {n : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹), ∀ i : Fin n, 0 ≤ x i := by
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun j => gammaMeasure (α j) (β j)⁻¹) i).quasiMeasurePreserving.ae
    (gamma_ae_nonneg (hα i) (hβ i))

lemma integral_eval_poly_eq {n : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i) (p : Polynomial ℝ) :
    (∫ x : Fin n → ℝ, p.eval (Real.exp (-∑ i, x i))
        ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)) =
      p.sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i) := by
  let P : Measure (Fin n → ℝ) := Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have : IsProbabilityMeasure P := inferInstance
  have hae_pos : ∀ᵐ x ∂P, ∀ i, 0 ≤ x i := pi_gamma_ae_nonneg hα hβ
  have hmono_int : ∀ k : ℕ, Integrable (fun x : Fin n → ℝ => (Real.exp (-∑ i, x i)) ^ k) P := by
    intro k
    have hcont : Continuous (fun x : Fin n → ℝ => (Real.exp (-∑ i, x i)) ^ k) :=
      (Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).neg).pow k
    refine Integrable.of_bound hcont.aestronglyMeasurable 1 ?_
    filter_upwards [hae_pos] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.exp_pos _).le k)]
    have hsum_nn : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg fun i _ => hx i
    have hexp_le : Real.exp (-∑ i, x i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact pow_le_one₀ (Real.exp_pos _).le hexp_le
  have hmono_eq : ∀ k : ℕ,
      (∫ x : Fin n → ℝ, (Real.exp (-∑ i, x i)) ^ k ∂P) =
        ∏ i : Fin n, (1 + β i * (k : ℝ)) ^ (-α i) := by
    intro k
    have hprod : ∀ x : Fin n → ℝ, (Real.exp (-∑ i, x i)) ^ k =
        ∏ i : Fin n, (Real.exp (-x i)) ^ k := by
      intro x
      rw [← Finset.sum_neg_distrib, Real.exp_sum, Finset.prod_pow]
    simp_rw [hprod]
    dsimp [P]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (t : ℝ) => (Real.exp (-t)) ^ k)]
    exact Finset.prod_congr rfl fun i _ => gamma_laplace_nat (hα i) (hβ i) k
  have heval : ∀ x : Fin n → ℝ, p.eval (Real.exp (-∑ i, x i)) =
      ∑ k ∈ p.support, p.coeff k * (Real.exp (-∑ i, x i)) ^ k := fun x =>
    Polynomial.eval_eq_sum
  simp_rw [heval]
  rw [integral_finsetSum _ fun k _ => (hmono_int k).const_mul (p.coeff k)]
  unfold Polynomial.sum
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, hmono_eq k]

lemma approximationPoly_eval_eq_bernstein {m : ℕ} {a b : Fin m → ℝ}
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) {N : ℕ} (hN : 0 < N) (z : I) :
    (approximationPoly a b N).eval (z : ℝ) =
      bernsteinApproximation N ⟨fun t : I => transformed a b (t : ℝ),
        (transformed_continuousOn ha hb).comp_continuous continuous_subtype_val (fun t => t.2)⟩ z := by
  unfold approximationPoly
  rw [Polynomial.eval_finsetSum]
  simp only [bernsteinApproximation, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.mul_apply, ContinuousMap.const_apply, bernstein_apply,
    Polynomial.eval_mul, Polynomial.eval_C, ContinuousMap.coe_mk]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hz : ((bernstein.z k : I) : ℝ) = (k : ℝ) / (N : ℝ) := by
    simp [bernstein.z]
  rw [hz, mul_comm]
  exact congrArg (· * transformed a b ((k : ℝ) / (N : ℝ))) (by
    rw [bernstein_apply]
    simp [bernsteinPolynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X])

end Mo381292Proof

theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro m n a b α β ha hb hα hβ
  let P : Measure (Fin n → ℝ) := Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
  have : ∀ i, IsProbabilityMeasure (gammaMeasure (α i) (β i)⁻¹) :=
    fun i => isProbabilityMeasure_gammaMeasure (hα i) (inv_pos.mpr (hβ i))
  have : IsProbabilityMeasure P := inferInstance
  let E : ℝ := ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j) ∂P
  have hae_pos : ∀ᵐ x ∂P, ∀ i, 0 ≤ x i := Mo381292Proof.pi_gamma_ae_nonneg hα hβ
  have htarget_ae : (fun x : Fin n → ℝ => ∏ j, (b j + ∑ i, x i) ^ (-a j)) =ᵐ[P]
      (fun x : Fin n → ℝ => transformed a b (Real.exp (-∑ i, x i))) := by
    filter_upwards [hae_pos] with x _
    unfold transformed
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [if_neg (Real.exp_pos _).ne', Real.log_exp, sub_neg_eq_add]
  have htrans_int : Integrable (fun x : Fin n → ℝ => transformed a b (Real.exp (-∑ i, x i))) P := by
    have hcont_t : ContinuousOn (transformed a b) (Icc 0 1) :=
      Mo381292Proof.transformed_continuousOn ha hb
    have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ => transformed a b (Real.exp (-∑ i, x i))) P := by
      have hsub : Continuous (fun x : Fin n → ℝ => max (0 : ℝ) (min (1 : ℝ) (Real.exp (-∑ i, x i)))) :=
        continuous_const.max (continuous_const.min
          (Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).neg))
      have hcomp : Continuous (fun x : Fin n → ℝ =>
          transformed a b (max (0 : ℝ) (min (1 : ℝ) (Real.exp (-∑ i, x i))))) :=
        hcont_t.comp_continuous hsub fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      refine hcomp.aestronglyMeasurable.congr ?_
      filter_upwards [hae_pos] with x hx
      have hsum_nn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
      have hexp0 : 0 ≤ Real.exp (-∑ i, x i) := (Real.exp_pos _).le
      have hexp1 : Real.exp (-∑ i, x i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [min_eq_right hexp1, max_eq_right hexp0]
    refine Integrable.of_bound hmeas (∏ j : Fin m, (b j) ^ (-a j)) ?_
    filter_upwards [hae_pos] with x hx
    have hsum_nn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    have hz : Real.exp (-∑ i, x i) ∈ Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (Mo381292Proof.transformed_nonneg hb hz)]
    have hmono := Mo381292Proof.transformed_monotoneOn ha hb hz ⟨by norm_num, le_rfl⟩ hz.2
    have h1 : transformed a b 1 = ∏ j : Fin m, (b j) ^ (-a j) := by
      unfold transformed; simp
    linarith
  have hpoly_int : ∀ N : ℕ,
      Integrable (fun x : Fin n → ℝ => (approximationPoly a b N).eval (Real.exp (-∑ i, x i))) P := by
    intro N
    have hcont : Continuous (fun x : Fin n → ℝ =>
        (approximationPoly a b N).eval (Real.exp (-∑ i, x i))) :=
      (approximationPoly a b N).continuous.comp
        (Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).neg)
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (approximationPoly a b N).continuous.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable B ?_
    filter_upwards [hae_pos] with x hx
    have hsum_nn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
    exact hB _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  have hdiff_bound : ∀ (N : ℕ) (B : ℝ),
      (∀ z ∈ Icc (0 : ℝ) 1, |(approximationPoly a b N).eval z - transformed a b z| ≤ B) →
      |approximation a b α β N - E| ≤ B := by
    intro N B hB
    have happrox : approximation a b α β N =
        ∫ x : Fin n → ℝ, (approximationPoly a b N).eval (Real.exp (-∑ i, x i)) ∂P :=
      (Mo381292Proof.integral_eval_poly_eq hα hβ (approximationPoly a b N)).symm
    have hE_eq : E = ∫ x : Fin n → ℝ, transformed a b (Real.exp (-∑ i, x i)) ∂P :=
      integral_congr_ae htarget_ae
    rw [happrox, hE_eq, ← integral_sub (hpoly_int N) htrans_int]
    calc
      |∫ x, ((approximationPoly a b N).eval (Real.exp (-∑ i, x i)) -
              transformed a b (Real.exp (-∑ i, x i))) ∂P|
          ≤ ∫ x, |(approximationPoly a b N).eval (Real.exp (-∑ i, x i)) -
                  transformed a b (Real.exp (-∑ i, x i))| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Fin n → ℝ, B ∂P := by
          refine integral_mono_ae ((hpoly_int N).sub htrans_int).abs (integrable_const B) ?_
          filter_upwards [hae_pos] with x hx
          have hsum_nn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => hx i
          exact hB _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
      _ = B := by simp [probReal_univ]
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let fC : C(I, ℝ) := ⟨fun t : I => transformed a b (t : ℝ),
      (Mo381292Proof.transformed_continuousOn ha hb).comp_continuous continuous_subtype_val (fun t => t.2)⟩
    have hunif := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform fC) (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := hunif
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hN_ge : N₀ ≤ N := le_trans (le_max_left _ _) hN
    have hdist_lt : dist (bernsteinApproximation N fC) fC < ε / 2 := hN₀ N hN_ge
    rw [Real.dist_eq]
    have hle : |approximation a b α β N - E| ≤ ε / 2 := by
      refine hdiff_bound N (ε / 2) fun z hz => ?_
      let t : I := ⟨z, hz⟩
      rw [show z = (t : ℝ) from rfl,
          Mo381292Proof.approximationPoly_eval_eq_bernstein ha hb hN_pos t]
      have h1 : |bernsteinApproximation N fC t - fC t| ≤ dist (bernsteinApproximation N fC) fC := by
        rw [← Real.dist_eq]
        exact ContinuousMap.dist_apply_le_dist t
      exact le_trans h1 hdist_lt.le
    linarith
  · intro N K e hcert
    exact hdiff_bound N e fun z hz => Mo381292Proof.certified_uniform_bound ha hb hcert hz
