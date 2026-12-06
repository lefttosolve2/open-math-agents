import OMAStatements.S_mo_154710
import Mathlib

namespace MO154710L

open MeasureTheory Set

def Ω : Set (ℝ × ℝ) :=
  {p | 0 < p.1} ∩ ({p | 0 < p.2} ∩ {p | p.2 < Real.exp (-2 * p.1)})

lemma Ω_open : IsOpen Ω :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (Real.continuous_exp.comp (continuous_const.mul continuous_fst))))

lemma Ω_meas : MeasurableSet Ω := Ω_open.measurableSet

lemma Ω_conn : IsConnected Ω := by
  have himg : Ω = (fun q : ℝ × ℝ => (q.1, q.2 * Real.exp (-2 * q.1))) '' (Ioi 0 ×ˢ Ioo 0 1) := by
    ext p
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(p.1, p.2 * Real.exp (2 * p.1)), ⟨h1, ?_, ?_⟩, ?_⟩
      · exact mul_pos h2 (Real.exp_pos _)
      · have := mul_lt_mul_of_pos_right h3 (Real.exp_pos (2 * p.1))
        rw [← Real.exp_add] at this
        simpa using this
      · simp only
        rw [mul_assoc, ← Real.exp_add]
        simp
    · rintro ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
      refine ⟨hq1, mul_pos hq2 (Real.exp_pos _), ?_⟩
      simp only
      have := mul_lt_mul_of_pos_right hq3 (Real.exp_pos (-2 * q.1))
      simpa using this
  rw [himg]
  exact (isConnected_Ioi.prod (isConnected_Ioo (by norm_num))).image _
    (Continuous.continuousOn (by fun_prop))

lemma Ω_region : Ω = regionBetween (fun _ => (0:ℝ)) (fun x => Real.exp (-2 * x)) (Ioi 0) := by
  ext p
  simp [Ω, regionBetween, and_assoc]

lemma Ω_fin : volume Ω < ⊤ := by
  rw [Ω_region, Measure.volume_eq_prod, volume_regionBetween_eq_integral]
  · exact ENNReal.ofReal_lt_top
  · exact integrableOn_zero
  · exact exp_neg_integrableOn_Ioi 0 (by norm_num)
  · exact measurableSet_Ioi
  · intro x _; exact (Real.exp_pos _).le

lemma deriv_cexp (c : ℝ) : deriv (fun t => c * Real.exp t) = fun t => c * Real.exp t := by
  funext t; exact ((Real.hasDerivAt_exp t).const_mul c).deriv

lemma lap (p : ℝ × ℝ) :
    iteratedDeriv 2 (fun t : ℝ => p.2 * Real.exp t) p.1 +
      iteratedDeriv 2 (fun t : ℝ => t * Real.exp p.1) p.2 = p.2 * Real.exp p.1 := by
  have e1 : iteratedDeriv 2 (fun t : ℝ => p.2 * Real.exp t) = fun t => p.2 * Real.exp t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_cexp, deriv_cexp]
  have d1 : deriv (fun t : ℝ => t * Real.exp p.1) = fun _ => Real.exp p.1 := by
    funext t; exact (hasDerivAt_mul_const (Real.exp p.1)).deriv
  have e2 : iteratedDeriv 2 (fun t : ℝ => t * Real.exp p.1) = fun _ => 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, d1]
    funext t; exact deriv_const t _
  rw [e1, e2]
  simp

lemma mixed (p : ℝ × ℝ) :
    deriv (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) p.2 = Real.exp p.1 := by
  have h : (fun t : ℝ => deriv (fun s : ℝ => t * Real.exp s) p.1) = fun t => t * Real.exp p.1 := by
    funext t; exact ((Real.hasDerivAt_exp p.1).const_mul t).deriv
  rw [h]
  exact (hasDerivAt_mul_const (Real.exp p.1)).deriv

lemma u_memLp : MemLp (fun p : ℝ × ℝ => p.2 * Real.exp p.1) 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Ω_fin⟩
  refine MemLp.of_bound (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 * Real.exp p.1).aestronglyMeasurable 1 ?_
  rw [ae_restrict_iff' Ω_meas]
  refine Filter.Eventually.of_forall (fun p hp => ?_)
  obtain ⟨h1, h2, h3⟩ := hp
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos h2 (Real.exp_pos _))]
  have := mul_lt_mul_of_pos_right h3 (Real.exp_pos p.1)
  rw [← Real.exp_add] at this
  have h1x : 0 < p.1 := h1
  have h4 : Real.exp (-2 * p.1 + p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma not_memLp : ¬ MemLp (fun p : ℝ × ℝ => Real.exp p.1) 2 (volume.restrict Ω) := by
  intro h
  have h2 := h.integrable_sq
  have h3 : Integrable (Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff Ω_meas).mpr h2
  have h4 := h3.integral_prod_left
  have h5 : (fun x : ℝ => ∫ y, Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2) (x, y))
      = (Ioi (0:ℝ)).indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases hx : 0 < x
    · have hi : (fun y : ℝ => Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2) (x, y))
          = (Ioo 0 (Real.exp (-2 * x))).indicator (fun _ => Real.exp x ^ 2) := by
        funext y
        simp only [Set.indicator, Ω, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
        by_cases hy : 0 < y ∧ y < Real.exp (-2 * x)
        · rw [if_pos ⟨hx, hy⟩, if_pos hy]
        · rw [if_neg (fun h => hy h.2), if_neg hy]
      rw [hi, integral_indicator_const _ measurableSet_Ioo,
        Real.volume_real_Ioo_of_le (Real.exp_pos _).le]
      rw [Set.indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
      simp only [sub_zero, smul_eq_mul]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    · rw [Set.indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]
      have hz : (fun y : ℝ => Ω.indicator (fun p : ℝ × ℝ => Real.exp p.1 ^ 2) (x, y)) = fun _ => 0 := by
        funext y
        exact Set.indicator_of_notMem (fun hm => hx hm.1) _
      rw [hz]
      simp
  rw [h5, integrable_indicator_iff measurableSet_Ioi, integrableOn_const_iff] at h4
  rcases h4 with h4 | h4
  · simp at h4
  · rw [Real.volume_Ioi] at h4
    exact lt_irrefl _ h4

end MO154710L

open MO154710L in
theorem OMA.solution : type_of% @OMA.S_mo_154710.main := by
  refine ⟨Ω, fun p => p.2 * Real.exp p.1, Ω_open, Ω_conn, ?_, u_memLp, ?_, ?_⟩
  · exact contDiff_snd.mul (Real.contDiff_exp.comp contDiff_fst)
  · have e : (fun p : ℝ × ℝ =>
        iteratedDeriv 2 (fun t : ℝ => (fun p : ℝ × ℝ => p.2 * Real.exp p.1) (t, p.2)) p.1 +
        iteratedDeriv 2 (fun t : ℝ => (fun p : ℝ × ℝ => p.2 * Real.exp p.1) (p.1, t)) p.2)
        = fun p : ℝ × ℝ => p.2 * Real.exp p.1 := by
      funext p; exact lap p
    rw [e]; exact u_memLp
  · have e : (fun p : ℝ × ℝ =>
        deriv (fun t : ℝ => deriv (fun s : ℝ => (fun p : ℝ × ℝ => p.2 * Real.exp p.1) (s, t)) p.1) p.2)
        = fun p : ℝ × ℝ => Real.exp p.1 := by
      funext p; exact mixed p
    rw [e]; exact not_memLp
