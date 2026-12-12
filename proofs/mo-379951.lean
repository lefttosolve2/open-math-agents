import OMAStatements.S_mo_379951
import Mathlib

open MeasureTheory Filter Topology

namespace OMA.Translation

lemma sq_support {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => (f x) ^ 2) := by
  simp only [sq]
  exact hf.mul_right (f' := f)

lemma sq_mass {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (h : f 0 = 1) : 0 < ∫ x : ℝ, (f x) ^ 2 := by
  refine (hc.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (sq_support hs) (fun x => sq_nonneg (f x)) (x := 0) ?_
  simp [h]

lemma moment {u : ℝ → ℝ} (hc : Continuous u) (hs : HasCompactSupport u)
    {t : ℝ} (ht : 0 ≤ t) (hu : ∀ x < t, u x = 0) :
    t * Real.sqrt (∫ x : ℝ, (u x) ^ 2) ≤ Real.sqrt (∫ x : ℝ, (x * u x) ^ 2) := by
  have hw : HasCompactSupport (fun x => x * u x) := hs.mul_left (f := id)
  have H : (∫ x : ℝ, t ^ 2 * (u x) ^ 2) ≤ ∫ x : ℝ, (x * u x) ^ 2 := by
    refine integral_mono (((hc.pow 2).integrable_of_hasCompactSupport
      (sq_support hs)).const_mul _) (((continuous_id.mul hc).pow 2).integrable_of_hasCompactSupport
        (sq_support hw)) ?_
    intro x
    change t ^ 2 * (u x) ^ 2 ≤ (x * u x) ^ 2
    by_cases hx : x < t
    · simp [hu x hx]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht (le_of_not_gt hx) _) (sq_nonneg _)
  rw [integral_const_mul] at H
  simpa only [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht] using Real.sqrt_le_sqrt H

end OMA.Translation

open OMA.Translation

/-- Refute the displayed upper bound by moving a single test function to the right. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379951.main) := by
  rintro ⟨C, hC⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : ℝ → ℝ := fun x => (x + 1) * b x
  have smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_id.add contDiff_const).mul b.contDiff
  have supp : HasCompactSupport f := b.hasCompactSupport.mul_left (f := fun x => x + 1)
  have heq : f =ᶠ[𝓝 0] fun x => x + 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) b.rIn_pos] with x hx
    simp [f, b.one_of_mem_closedBall hx]
  have f0 : f 0 = 1 := by simpa using heq.eq_of_nhds
  have d0 : deriv f 0 = 1 :=
    (((hasDerivAt_id' (0 : ℝ)).add_const 1).congr_of_eventuallyEq heq).deriv
  let M := ∫ x : ℝ, (f x) ^ 2
  let D := ∫ x : ℝ, (deriv f x) ^ 2
  have hM : 0 < M := sq_mass smooth.continuous supp f0
  have hD : 0 < D := sq_mass (smooth.continuous_deriv (by simp)) supp.deriv d0
  have hprod : 0 < Real.sqrt D * Real.sqrt M := by positivity
  obtain ⟨t, ht⟩ := exists_gt (max 0 (C * M / (Real.sqrt D * Real.sqrt M)))
  have hpos := (max_lt_iff.mp ht).1
  have hbig := (div_lt_iff₀ hprod).mp (max_lt_iff.mp ht).2
  let a : ℝ := t + b.rOut
  let u : ℝ → ℝ := fun x => f (x - a)
  have uc : ContDiff ℝ (⊤ : ℕ∞) u := smooth.comp (contDiff_id.sub contDiff_const)
  have us : HasCompactSupport u := supp.comp_homeomorph (Homeomorph.subRight a)
  have uz : ∀ x < t, u x = 0 := by
    intro x hx
    have h : b.rOut ≤ dist (x - a) 0 := by
      rw [Real.dist_eq, sub_zero]
      exact le_trans (by dsimp [a]; linarith : b.rOut ≤ -(x - a)) (neg_le_abs _)
    simp [u, f, b.zero_of_le_dist h]
  have mu : (∫ x : ℝ, (u x) ^ 2) = M :=
    integral_sub_right_eq_self (fun x => (f x) ^ 2) a
  have du : (∫ x : ℝ, (deriv u x) ^ 2) = D := by
    simp only [u, deriv_comp_sub_const]
    exact integral_sub_right_eq_self (fun x => (deriv f x) ^ 2) a
  have hu := hC u uc us
  rw [mu, du] at hu
  have hlow := moment uc.continuous us hpos.le uz
  rw [mu] at hlow
  have hbound := (mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg D)).trans hu
  rw [mul_left_comm] at hbound
  exact (not_lt_of_ge hbound) hbig
