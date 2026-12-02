import OMAStatements.S_mo_206864
import Mathlib

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_206864.main := by
  intro N hN
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp0 : 0 < 2 * (N : ℝ) / ((N : ℝ) - 2) := by
    apply div_pos <;> linarith
  generalize 2 * (N : ℝ) / ((N : ℝ) - 2) = p at hp0
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) := ⟨1, 2, one_pos, one_lt_two⟩
  let e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  let c : ℕ → EuclideanSpace ℝ (Fin N) := fun k => ((k : ℝ) + 1) • e
  have hc : ∀ k, ‖c k‖ = (k : ℝ) + 1 := by
    intro k
    have : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simp [c, norm_smul, he, abs_of_nonneg this]
  let a : ℕ → ℝ := fun k => 1 + 1 / ((k : ℝ) + 1)
  have ha1 : ∀ k, 1 ≤ a k := by
    intro k
    have : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    simp only [a]; linarith
  have ha2 : ∀ k, a k ≤ 2 := by
    intro k
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ (k : ℝ) := by positivity
      linarith
    simp only [a]; linarith
  let F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ :=
    fun x t => |t| ^ p * min 1 (max 0 ((‖x‖ + 1) * (t - 1)))
  let u : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => φ (x - c k)
  let v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => a k * φ (x - c k)
  have hu_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (u k) := fun k =>
    φ.contDiff.comp (contDiff_id.sub contDiff_const)
  have hu_supp : ∀ k, HasCompactSupport (u k) := fun k =>
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (c k))
  have hv_supp : ∀ k, HasCompactSupport (v k) := fun k =>
    (hu_supp k).mul_left (f := fun _ => a k)
  have hFu : ∀ k x, F x (u k x) = 0 := by
    intro k x
    have h1 : φ (x - c k) ≤ 1 := φ.le_one
    have h2 : (‖x‖ + 1) * (φ (x - c k) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    simp only [F, u]
    rw [max_eq_left h2, min_eq_right zero_le_one, mul_zero]
  have hFnn : ∀ x t, 0 ≤ F x t := fun x t =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg t) p) (le_min zero_le_one (le_max_left _ _))
  have hFv_cont : ∀ k, Continuous (fun x => F x (v k x)) := by
    intro k
    have hvc : Continuous (v k) := ((hu_smooth k).continuous).const_mul (a k) |>.congr (fun _ => rfl)
    exact ((continuous_abs.comp hvc).rpow_const (fun _ => Or.inr hp0.le)).mul
      (continuous_const.min (continuous_const.max
        ((continuous_norm.add continuous_const).mul (hvc.sub continuous_const))))
  have hFv_int : ∀ k, Integrable (fun x => F x (v k x)) := by
    intro k
    refine (hFv_cont k).integrable_of_hasCompactSupport ((hv_supp k).mono ?_)
    intro x hx
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp only [F]
    rw [h0, abs_zero, Real.zero_rpow hp0.ne', zero_mul]
  set A : ℝ := ∫ x, ‖fderiv ℝ φ x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := integral_nonneg (fun x => by positivity)
  have hgrad : ∀ (k : ℕ) (b : ℝ),
      ∫ x, ‖fderiv ℝ (fun y => b * φ (y - c k)) x‖ ^ 2 = b ^ 2 * A := by
    intro k b
    have hd : ∀ x, DifferentiableAt ℝ (fun y => φ (y - c k)) x := fun x =>
      ((hu_smooth k).differentiable (by simp)).differentiableAt
    have : ∀ x, ‖fderiv ℝ (fun y => b * φ (y - c k)) x‖ ^ 2
        = b ^ 2 * ‖fderiv ℝ φ (x - c k)‖ ^ 2 := by
      intro x
      rw [fderiv_const_mul (hd x), fderiv_comp_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [this]
    rw [integral_const_mul, integral_sub_right_eq_self (fun x => ‖fderiv ℝ φ x‖ ^ 2) (c k)]
  have hgu : ∀ k, ∫ x, ‖fderiv ℝ (u k) x‖ ^ 2 = A := by
    intro k
    have := hgrad k 1
    simpa [u] using this
  have hgv : ∀ k, ∫ x, ‖fderiv ℝ (v k) x‖ ^ 2 = a k ^ 2 * A := fun k => hgrad k (a k)
  have hguv : ∀ k, ∫ x, ‖fderiv ℝ (fun y => u k y - v k y) x‖ ^ 2
      = (1 / ((k : ℝ) + 1)) ^ 2 * A := by
    intro k
    have h1 : (fun y => u k y - v k y) = fun y => (1 - a k) * φ (y - c k) := by
      funext y; simp only [u, v]; ring
    rw [h1, hgrad k (1 - a k)]
    simp only [a]; ring
  refine ⟨F, ?_, ?_, ?_, u, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (continuous_abs.rpow_const (fun _ => Or.inr hp0.le)).mul
      (continuous_const.min (continuous_const.max
        (continuous_const.mul (continuous_id.sub continuous_const))))
  · intro t
    exact (continuous_const.mul (continuous_const.min (continuous_const.max
      ((continuous_norm.add continuous_const).mul continuous_const)))).measurable
  · intro x t
    have h1 : 0 ≤ min 1 (max 0 ((‖x‖ + 1) * (t - 1))) := le_min zero_le_one (le_max_left _ _)
    have h2 : min 1 (max 0 ((‖x‖ + 1) * (t - 1))) ≤ 1 := min_le_left _ _
    simp only [F]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) p), abs_of_nonneg h1]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg t) p) h2
  · intro k
    exact ⟨hu_smooth k, hu_supp k, contDiff_const.mul (hu_smooth k), hv_supp k⟩
  · intro k
    refine ⟨?_, hFv_int k⟩
    simp only [hFu]
    exact integrable_zero _ _ _
  · refine ⟨4 * A, fun k => ?_⟩
    rw [hgu, hgv]
    have h1 := ha1 k
    have h2 := ha2 k
    constructor
    · linarith
    · have : a k ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hA0
  · simp_rw [hguv]
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const A
    simpa using h
  · refine ⟨(volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal,
      ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
        measure_closedBall_lt_top.ne, fun k => ?_⟩
    have h0 : ∫ x, F x (u k x) = 0 := by simp only [hFu, integral_zero]
    rw [h0, zero_sub, abs_neg, abs_of_nonneg (integral_nonneg (fun x => hFnn x _))]
    have hind : Integrable ((Metric.closedBall (c k) 1).indicator
        (fun _ : EuclideanSpace ℝ (Fin N) => (1 : ℝ))) :=
      (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    have hle : ∀ x, (Metric.closedBall (c k) 1).indicator
        (fun _ : EuclideanSpace ℝ (Fin N) => (1 : ℝ)) x ≤ F x (v k x) := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (c k) 1
      · rw [Set.indicator_of_mem hx]
        have hφ : φ (x - c k) = 1 := by
          apply φ.one_of_mem_closedBall
          rw [mem_closedBall_zero_iff]
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          exact hx
        have hxn : (k : ℝ) ≤ ‖x‖ := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx
          have h3 : ‖c k‖ ≤ ‖x‖ + ‖x - c k‖ := by
            have := norm_sub_le x (x - c k)
            simpa using this
          rw [hc k] at h3
          linarith
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h4 : 1 ≤ (‖x‖ + 1) * (a k * 1 - 1) := by
          have : a k * 1 - 1 = 1 / ((k : ℝ) + 1) := by simp only [a]; ring
          rw [this, mul_one_div, le_div_iff₀ hk]
          linarith
        simp only [F, v]
        rw [hφ, max_eq_right (by linarith), min_eq_left h4, mul_one, mul_one]
        exact Real.one_le_rpow (by rw [abs_of_nonneg (by linarith [ha1 k])]; exact ha1 k) hp0.le
      · rw [Set.indicator_of_notMem hx]
        exact hFnn x _
    calc (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal
        = ∫ x, (Metric.closedBall (c k) 1).indicator
            (fun _ : EuclideanSpace ℝ (Fin N) => (1 : ℝ)) x := by
          rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
            smul_eq_mul, mul_one, Measure.real, Measure.addHaar_closedBall_center volume (c k)]
      _ ≤ ∫ x, F x (v k x) := integral_mono hind (hFv_int k) hle
