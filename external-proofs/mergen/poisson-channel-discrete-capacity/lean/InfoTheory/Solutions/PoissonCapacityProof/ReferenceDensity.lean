import InfoTheory.Problems.PoissonChannelDiscreteCapacity
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set
open InfoTheory
open InfoTheory.Problems.PoissonChannelDiscreteCapacity

open scoped BigOperators

namespace InfoTheory.Solutions.PoissonChannelDiscreteCapacity

/-- The count output for a uniform input in the coordinate `√x ∈ [0,m]`. -/
noncomputable def rootReference (m : ℝ) (y : ℕ) : ℝ :=
  (∫ t in (0 : ℝ)..m, poissonTrans 0 (t ^ 2) y) / m

/-- Output interval length after the transformation `t = 2√x`. -/
noncomputable def rootCellLength (n : ℕ) : ℝ :=
  2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)

private theorem rootRef_fact_eq_factorial (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial_succ, ih]

theorem rootCellLength_pos (n : ℕ) : 0 < rootCellLength n := by
  unfold rootCellLength
  have h := Real.sqrt_lt_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    (lt_add_one (n : ℝ))
  linarith

theorem rootCellLength_eq_div (n : ℕ) :
    rootCellLength n = 2 / (Real.sqrt ((n : ℝ) + 1) + Real.sqrt n) := by
  have hpos : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt n := by positivity
  apply (eq_div_iff hpos.ne').2
  unfold rootCellLength
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
    Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]

theorem rootCellLength_le_two (n : ℕ) : rootCellLength n ≤ 2 := by
  rw [rootCellLength_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < Real.sqrt ((n : ℝ) + 1) + Real.sqrt n)).2
  have h : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by
    exact Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith [Real.sqrt_nonneg (n : ℝ)]

theorem rootReference_nonneg {m : ℝ} (hm : 0 ≤ m) (y : ℕ) : 0 ≤ rootReference m y := by
  apply div_nonneg (intervalIntegral.integral_nonneg hm ?_) hm
  intro t ht
  unfold poissonTrans
  positivity

/-- A finite uniform-root input integral is bounded by its integral over all positive roots. -/
theorem rootReference_le_gamma {m : ℝ} (hm : 0 < m) (n : ℕ) :
    rootReference m n ≤ Real.Gamma ((n : ℝ) + 1 / 2) / ((fact n : ℝ) * (2 * m)) := by
  let g : ℝ → ℝ := fun x => Real.exp (-x) * x ^ ((n : ℝ) + 1 / 2 - 1)
  have hgamma : (∫ x in Ioi (0 : ℝ), g x) = Real.Gamma ((n : ℝ) + 1 / 2) :=
    (Real.Gamma_eq_integral (by positivity : 0 < (n : ℝ) + 1 / 2)).symm
  have hsubst : (∫ t in (0 : ℝ)..m, g (t ^ 2) * (2 * t)) =
      ∫ x in (0 : ℝ)..m ^ 2, g x := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), Function.comp_apply] using
      (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
        (f := fun t : ℝ => t ^ 2) (f' := fun t : ℝ => 2 * t) (g := g)
        (by fun_prop : ContinuousOn (fun t : ℝ => t ^ 2) (uIcc 0 m))
        (fun t _ => by
          have h : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
            convert hasDerivAt_pow 2 t using 1; simp
          exact h)
        (fun t ht => by
          rw [min_eq_left hm.le] at ht
          exact mul_nonneg (by norm_num) ht.1.le))
  have hcongr : (∫ t in (0 : ℝ)..m, g (t ^ 2) * (2 * t)) =
      ∫ t in (0 : ℝ)..m, (2 * (fact n : ℝ)) * poissonTrans 0 (t ^ 2) n := by
    rw [intervalIntegral.integral_of_le hm.le, intervalIntegral.integral_of_le hm.le]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht2 : 0 < t ^ 2 := by positivity
    have hf : 0 < (fact n : ℝ) := by rw [rootRef_fact_eq_factorial]; positivity
    have hr : (t ^ 2) ^ ((n : ℝ) + 1 / 2 - 1) = (t ^ 2) ^ n / t := by
      rw [show (n : ℝ) + 1 / 2 - 1 = n - 1 / 2 by ring,
        Real.rpow_sub ht2, Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht0.le]
    simp only [g, poissonTrans, add_zero, hr]
    field_simp
  have hg : IntegrableOn g (Ioi 0) := Real.GammaIntegral_convergent (by positivity)
  have hle : (∫ x in (0 : ℝ)..m ^ 2, g x) ≤ ∫ x in Ioi (0 : ℝ), g x := by
    rw [intervalIntegral.integral_of_le (sq_nonneg m)]
    apply setIntegral_mono_set hg ?_ (ae_of_all _ Ioc_subset_Ioi_self)
    exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun x hx => mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
  rw [← hsubst, hcongr, intervalIntegral.integral_const_mul, hgamma] at hle
  have hf : 0 < (fact n : ℝ) := by rw [rootRef_fact_eq_factorial]; positivity
  rw [rootReference, le_div_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm]
  nlinarith

private theorem gamma_midpoint_le (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    Real.Gamma ((s + t) / 2) ≤ Real.sqrt (Real.Gamma s) * Real.sqrt (Real.Gamma t) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hs ht
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [← Real.sqrt_eq_rpow,
    show (1 / 2 : ℝ) * s + 1 / 2 * t = (s + t) / 2 by ring] using h

theorem gamma_coefficient_le_inv_sqrt {n : ℕ} (hn : 0 < n) :
    Real.Gamma ((n : ℝ) + 1 / 2) / (fact n : ℝ) ≤ 1 / Real.sqrt n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmid := gamma_midpoint_le n ((n : ℝ) + 1) hn0 (by positivity)
  rw [show ((n : ℝ) + ((n : ℝ) + 1)) / 2 = (n : ℝ) + 1 / 2 by ring,
    Real.Gamma_add_one hn0.ne', Real.sqrt_mul hn0.le] at hmid
  have hrearrange : Real.sqrt (Real.Gamma n) * (Real.sqrt n * Real.sqrt (Real.Gamma n)) =
      Real.sqrt n * Real.Gamma n := by
    rw [mul_left_comm, Real.mul_self_sqrt (Real.Gamma_pos_of_pos hn0).le]
  rw [hrearrange] at hmid
  have hnn : (fact n : ℝ) = n * Real.Gamma n := by
    rw [rootRef_fact_eq_factorial, ← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hn0.ne']
  rw [hnn]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul]
  calc
    Real.Gamma ((n : ℝ) + 1 / 2) * Real.sqrt n
        ≤ (Real.sqrt n * Real.Gamma n) * Real.sqrt n :=
      mul_le_mul_of_nonneg_right hmid (Real.sqrt_nonneg _)
    _ = n * Real.Gamma n := by
      rw [mul_right_comm, Real.mul_self_sqrt hn0.le]

theorem rootReference_zero_le {m : ℝ} (hm : 0 < m) :
    rootReference m 0 ≤ 1 / m := by
  refine (rootReference_le_gamma hm 0).trans ?_
  norm_num [fact, Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≤ 2 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  rw [← one_div]
  apply (div_le_div_iff₀ (by positivity) hm).2
  nlinarith

theorem rootReference_pos_index_le {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    rootReference m n ≤ (1 / Real.sqrt n) / (2 * m) := by
  refine (rootReference_le_gamma hm n).trans ?_
  rw [← div_div]
  exact div_le_div_of_nonneg_right (gamma_coefficient_le_inv_sqrt hn) (by positivity)

theorem inv_sqrt_le_cell_mul {n : ℕ} (hn : 0 < n) :
    1 / Real.sqrt n ≤ (1 + 1 / (n : ℝ)) * rootCellLength n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : 0 < Real.sqrt (n : ℝ) := by positivity
  let r := Real.sqrt (n : ℝ)
  have hr : 0 < r := hs
  have hr₂ : r ^ 2 = n := Real.sq_sqrt hn0.le
  have hsq : Real.sqrt ((n : ℝ) + 1) ≤ r + r⁻¹ := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    nlinarith [sq_nonneg (r⁻¹)]
  rw [rootCellLength_eq_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ hs (by positivity)).2
  change 1 * (Real.sqrt ((n : ℝ) + 1) + r) ≤ (1 + 1 / (n : ℝ)) * 2 * r
  have hn' : (1 / (n : ℝ)) * r = r⁻¹ := by
    rw [← hr₂]
    field_simp
  have hi : 0 ≤ r⁻¹ := by positivity
  nlinarith

/-- Relative upper bound for the reference output, with a vanishing excess at large counts. -/
theorem rootReference_le_cell {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    rootReference m n ≤ (1 + 1 / (n : ℝ)) * rootCellLength n / (2 * m) :=
  (rootReference_pos_index_le hm hn).trans
    (div_le_div_of_nonneg_right (inv_sqrt_le_cell_mul hn) (by positivity))

/-- The continuous reference output is a probability mass function. -/
theorem rootReference_hasSum_one {m : ℝ} (hm : 0 < m)
    (hpoi : ∀ x : ℝ, 0 ≤ x → HasSum (poissonTrans 0 x) 1) :
    HasSum (rootReference m) 1 := by
  let I := Ioc (0 : ℝ) m
  let f : ℕ → ℝ → ℝ := fun y t => poissonTrans 0 (t ^ 2) y
  have hmass (t : ℝ) : HasSum (fun y => f y t) 1 := hpoi _ (sq_nonneg _)
  have hnonneg (y : ℕ) (t : ℝ) : 0 ≤ f y t := by
    dsimp [f, poissonTrans]
    positivity
  have hmeas (y : ℕ) : AEStronglyMeasurable (f y) (volume.restrict I) := by
    apply Continuous.aestronglyMeasurable
    unfold f poissonTrans
    fun_prop
  have hI : volume I ≠ ⊤ := by simp [I, Real.volume_Ioc]
  have hint : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I) := integrableOn_const hI
  have hbound : Integrable (fun t => ∑' y, f y t) (volume.restrict I) := by
    simpa only [(funext fun t => (hmass t).tsum_eq)] using hint
  have key := hasSum_integral_of_dominated_convergence (μ := volume.restrict I) f hmeas
    (fun y => ae_of_all _ (fun t => by rw [Real.norm_of_nonneg (hnonneg y t)]))
    (ae_of_all _ (fun t => (hmass t).summable)) hbound (ae_of_all _ hmass)
  have hv : (∫ _ in I, (1 : ℝ)) = m := by
    simp [I, MeasureTheory.measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal hm.le]
  rw [hv] at key
  change HasSum (fun y => (∫ t in (0 : ℝ)..m, f y t) / m) 1
  simp_rw [intervalIntegral.integral_of_le hm.le]
  simpa only [div_self hm.ne'] using key.div_const m

/-- Every finite collection of continuous reference expectations can be approximated
by a single finite input supported in the square-root interval. -/
theorem exists_rootReference_finite_approx {m ε : ℝ} {d : ℕ} (hm : 0 < m) (hε : 0 < ε)
    (F : ℝ → Fin d → ℝ) (hF : ContinuousOn F (Icc 0 m)) :
    ∃ (k : ℕ) (t : Fin k → ℝ) (w : ProbDist (Fin k)),
      (∀ i, t i ∈ Icc 0 m) ∧
      ∀ j : Fin d, |(∑ i, w.pmf i * F (t i) j) - (∫ x in (0 : ℝ)..m, F x j) / m| < ε := by
  classical
  let I := Ioc (0 : ℝ) m
  let S := F '' (Icc (0 : ℝ) m)
  let B : Fin d → ℝ := ⨍ x in I, F x
  have hμ : volume I = ENNReal.ofReal m := by simp [I, Real.volume_Ioc]
  have hI : IntegrableOn F I := hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hB : B ∈ closure (convexHull ℝ S) :=
    (convex_convexHull ℝ S).set_average_mem_closure
      (by rw [hμ, ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.mpr hm)
      (by rw [hμ]; exact ENNReal.ofReal_ne_top)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
        subset_convexHull ℝ S ⟨t, Ioc_subset_Icc_self ht, rfl⟩)
      hI
  obtain ⟨f, hf, hdist⟩ := Metric.mem_closure_iff.mp hB ε hε
  obtain ⟨ι, instanceι, p, z, hp₀, hp₁, hz, hcomb⟩ :=
    mem_convexHull_iff_exists_fintype.mp hf
  choose t ht ht' using hz
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let w : ProbDist (Fin (Fintype.card ι)) :=
    ⟨p ∘ e, fun i => hp₀ (e i), (e.sum_comp p).trans hp₁⟩
  refine ⟨Fintype.card ι, t ∘ e, w, fun i => ht (e i), ?_⟩
  intro j
  have hcomb' : (∑ i : Fin (Fintype.card ι), w.pmf i * F (t (e i)) j) = f j := by
    change (∑ i : Fin (Fintype.card ι), p (e i) * F (t (e i)) j) = f j
    rw [e.sum_comp (fun i => p i * F (t i) j)]
    have h' := congrFun hcomb j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
    simpa only [ht'] using h'
  have hB' : B j = (∫ x in (0 : ℝ)..m, F x j) / m := by
    simp only [B, setAverage_eq, measureReal_def, hμ, ENNReal.toReal_ofReal hm.le,
      Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_of_le hm.le, div_eq_inv_mul]
    congr 1
    exact ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm hI).symm
  change |(∑ i, w.pmf i * F (t (e i)) j) - (∫ x in (0 : ℝ)..m, F x j) / m| < ε
  rw [hcomb', ← hB']
  rw [dist_comm, dist_eq_norm] at hdist
  exact (norm_le_pi_norm (f - B) j).trans_lt hdist

end InfoTheory.Solutions.PoissonChannelDiscreteCapacity
