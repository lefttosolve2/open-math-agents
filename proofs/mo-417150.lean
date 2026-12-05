import OMAStatements.S_mo_417150
import Mathlib

open Filter Metric
open scoped Topology

namespace OMA.P417150

open OMA.S_mo_417150

private theorem quadratic (f : ℝ → ℝ) (r : ℝ)
    (hf : ContDiff ℝ 2 f) (hr : f r = 0) (hs : deriv f r ≠ 0) :
    ∃ M > 0, ∀ᶠ x in 𝓝 r, |correction f x - r| ≤ M * |x - r| ^ 2 := by
  have hf' : ContDiff ℝ 1 (deriv f) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f from hf)).2.2
  obtain ⟨K, s, hsr, hlip⟩ := hf'.contDiffAt.exists_lipschitzOnWith (x := r)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hsr
  have hc : 0 < |deriv f r| / 2 := by positivity
  have hbound : ∀ᶠ x in 𝓝 r, |deriv f r| / 2 < |deriv f x| :=
    continuousAt_const.eventually_lt (hf'.continuous.continuousAt.abs) (by linarith)
  let M : ℝ := (2 * (K : ℝ) + 1) / (|deriv f r| / 2)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M, hM, ?_⟩
  filter_upwards [hbound, Metric.ball_mem_nhds r hε] with x hdx hx
  have hx' : |x - r| < ε := by simpa [Real.dist_eq] using hx
  let g (y : ℝ) := f y - deriv f x * y
  have hd (y : ℝ) : HasDerivAt g (deriv f y - deriv f x) y :=
    ((hf.differentiable (by norm_num) y).hasDerivAt).sub (hasDerivAt_const_mul _)
  have hnorm (y : ℝ) (hy : y ∈ closedBall r (dist x r)) :
      ‖deriv g y‖ ≤ (2 * (K : ℝ) + 1) * |x - r| := by
    have hy' : dist y r ≤ dist x r := hy
    have hys : y ∈ s := hball (lt_of_le_of_lt hy' hx)
    have hxy : dist y x ≤ 2 * |x - r| := by
      have ht := dist_triangle y r x
      rw [dist_comm r x, Real.dist_eq x r] at ht
      rw [Real.dist_eq x r] at hy'
      linarith
    rw [(hd y).deriv, Real.norm_eq_abs, ← Real.dist_eq]
    exact (hlip.dist_le_mul y hys x (hball hx)).trans (by
      have hk : 0 ≤ (K : ℝ) := K.coe_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hxy hk, abs_nonneg (x - r)])
  have herr := (convex_closedBall r (dist x r)).norm_image_sub_le_of_norm_deriv_le
    (fun y _ => (hd y).differentiableAt) hnorm (mem_closedBall_self dist_nonneg)
    (show x ∈ closedBall r (dist x r) from mem_closedBall.mpr le_rfl)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at herr
  have hne : deriv f x ≠ 0 := fun h => by simp [h] at hdx; linarith
  have heq : correction f x - r = -(g x - g r) / deriv f x := by
    unfold correction g
    rw [hr]
    field_simp
    ring
  rw [heq, abs_div, abs_neg]
  apply (div_le_iff₀ (hc.trans hdx)).mpr
  calc
    |g x - g r| ≤ (2 * (K : ℝ) + 1) * |x - r| ^ 2 := by
      simpa [Real.norm_eq_abs, pow_two, mul_assoc] using herr
    _ = M * |x - r| ^ 2 * (|deriv f r| / 2) := by
      dsimp [M]
      field_simp
    _ ≤ M * |x - r| ^ 2 * |deriv f x| := by gcongr

end OMA.P417150

open OMA.S_mo_417150 OMA.P417150 in
theorem OMA.solution : type_of% @OMA.S_mo_417150.main := by
  intro f r hf hr hs
  obtain ⟨M, hM, hnear⟩ := quadratic f r hf hr hs
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let δ := min ε (1 / (2 * M))
  have hδ : 0 < δ := lt_min hε (by positivity)
  have step (y : ℝ) (hy : |y - r| < δ) :
      |correction f y - r| ≤ M * |y - r| ^ 2 ∧
      |correction f y - r| ≤ |y - r| / 2 := by
    have hyε : |y - r| < ε := hy.trans_le (min_le_left ..)
    have hq := he y (by simpa [Real.dist_eq] using hyε)
    have hyM : |y - r| ≤ 1 / (2 * M) := hy.le.trans (min_le_right ..)
    have hM' : M * |y - r| ≤ 1 / 2 := by
      have hh := (le_div_iff₀ (show 0 < 2 * M by positivity)).mp hyM
      nlinarith
    refine ⟨hq, hq.trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hM' (abs_nonneg (y - r))]
  refine ⟨M ^ 7, by positivity, δ, hδ, fun x hx => ?_⟩
  obtain ⟨hx₁, hc₁⟩ := step x hx
  have hd₁ : |correction f x - r| < δ := by linarith [abs_nonneg (x - r)]
  obtain ⟨hx₂, hc₂⟩ := step (correction f x) hd₁
  have hd₂ : |correction f (correction f x) - r| < δ := by
    linarith [abs_nonneg (correction f x - r)]
  obtain ⟨hx₃, hc₃⟩ := step (correction f (correction f x)) hd₂
  constructor
  · unfold update
    calc
      _ ≤ M * |correction f (correction f x) - r| ^ 2 := hx₃
      _ ≤ M * (M * |correction f x - r| ^ 2) ^ 2 := by gcongr
      _ ≤ M * (M * (M * |x - r| ^ 2) ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  · unfold update
    linarith [abs_nonneg (x - r)]
