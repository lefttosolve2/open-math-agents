import OMAStatements.S_mo_80529
import Mathlib

namespace OMAH80529
open Filter Set
open scoped Topology

theorem not_mero : ¬ MeromorphicAt (fun z : ℂ => Complex.exp z⁻¹) 0 := by
  rintro ⟨n, hn⟩
  have hc := hn.continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨δ, hδ, hb⟩ := hc 1 one_pos
  set M : ℝ := ‖(fun z : ℂ => (z - 0) ^ n • Complex.exp z⁻¹) 0‖ + 1
  have hM : 0 < M := by positivity
  set K : ℝ := ((n + 1).factorial : ℝ)
  have hK : 0 < K := by positivity
  set t : ℝ := min (δ / 2) (1 / (K * (M + 1)))
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htK : t ≤ 1 / (K * (M + 1)) := min_le_right _ _
  have h1 := hb (x := (t : ℂ)) (by simpa [Complex.norm_real, abs_of_pos ht] using htδ)
  have h2 : ‖(fun z : ℂ => (z - 0) ^ n • Complex.exp z⁻¹) (t : ℂ)‖ < M := by
    have := norm_sub_norm_le ((fun z : ℂ => (z - 0) ^ n • Complex.exp z⁻¹) (t : ℂ))
      ((fun z : ℂ => (z - 0) ^ n • Complex.exp z⁻¹) 0)
    rw [dist_eq_norm] at h1
    simp only [M]; linarith
  have h3 : ‖(fun z : ℂ => (z - 0) ^ n • Complex.exp z⁻¹) (t : ℂ)‖ = t ^ n * Real.exp t⁻¹ := by
    simp only [sub_zero, smul_eq_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  rw [h3] at h2
  have h4 : t⁻¹ ^ (n + 1) / K ≤ Real.exp t⁻¹ := Real.pow_div_factorial_le_exp _ (inv_nonneg.mpr ht.le) (n + 1)
  have h5' : t ^ n * t⁻¹ ^ (n + 1) = t⁻¹ := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  have h5 : t ^ n * (t⁻¹ ^ (n + 1) / K) = 1 / (t * K) := by
    calc t ^ n * (t⁻¹ ^ (n + 1) / K) = (t ^ n * t⁻¹ ^ (n + 1)) / K := by ring
      _ = 1 / (t * K) := by rw [h5', one_div, mul_inv, div_eq_mul_inv]
  have h6 : 1 / (t * K) ≤ t ^ n * Real.exp t⁻¹ := by
    rw [← h5]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have h7 : M + 1 ≤ 1 / (t * K) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at htK
    nlinarith
  linarith

end OMAH80529

open Filter Set OMA.S_mo_80529 OMAH80529 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_80529.main := by
  refine ⟨fun z => Complex.exp z⁻¹, fun z => 2 * Complex.exp z⁻¹, fun z hz => ?_, not_mero, ?_, ?_, ?_⟩
  · have ha : AnalyticAt ℂ (fun z : ℂ => Complex.exp z⁻¹) z :=
      (analyticAt_inv hz).cexp
    exact ⟨ha, analyticAt_const.mul ha, Complex.exp_ne_zero _, mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)⟩
  · intro hg
    apply not_mero
    have := hg.const_smul (1 / 2 : ℂ)
    convert this using 1
    funext z; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro h
    have := h.exists
    obtain ⟨z, hz⟩ := this
    have : Complex.exp z⁻¹ = 0 := by linear_combination -hz
    exact Complex.exp_ne_zero _ this
  · intro n r _
    unfold moment
    congr 2
    funext z
    rw [logDeriv_const_mul z (2 : ℂ) two_ne_zero]
