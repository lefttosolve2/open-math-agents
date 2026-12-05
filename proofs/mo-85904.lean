import OMAStatements.S_mo_85904
import Mathlib

/-!
# Disproof for MathOverflow 85904

Source: https://mathoverflow.net/questions/85904

We refute `OMA.S_mo_85904.main` using `atZero = 0`, constant `f ≡ 1` (`LipschitzWith 0`), `g = id`
(`LipschitzWith 1`), and initial data `(t₀, y₀, v₀) = (0, 0, 1)`. Any classical solution `y` on
an open neighborhood `s` of `0` has `y'(0) = 1 > 0`, hence `y t > 0` for small `t > 0` and
`y t < 0` for small `t < 0`. Then `(deriv y)' = 1` on `(0, r)` and `(deriv y)' = 0` on `(-r, 0)`,
so by the Mean Value Theorem the right-hand difference quotients of `deriv y` at `0` equal `1`
while the left-hand difference quotients equal `0`, contradicting `HasDerivAt (deriv y) _ 0`.
-/

namespace OMA.P_mo_85904

open OMA.S_mo_85904 Filter Topology

theorem mo_85904_disproof : ¬ (type_of% @OMA.S_mo_85904.main) := by
  intro hmain
  obtain ⟨s, y, hs_open, ht0, hy0, hv0, hsol⟩ :=
    hmain 0 le_rfl zero_le_one (fun _ => 1) id
      ⟨0, fun _ _ => by simp⟩ ⟨1, fun _ _ => by simp⟩ 0 0 1
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hs_open 0 ht0
  have hy_deriv0 : HasDerivAt y 1 0 := hv0 ▸ (hsol 0 ht0).1.hasDerivAt
  have hslope_y := hy_deriv0.tendsto_slope_zero
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (y t - y 0) / t := by
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using
      hslope_y.eventually (Ioi_mem_nhds zero_lt_one)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
  let r : ℝ := min δ r₁
  have hr_pos : 0 < r := lt_min hδ_pos hr₁_pos
  have hr_δ : r ≤ δ := min_le_left δ r₁
  have hr_r₁ : r ≤ r₁ := min_le_right δ r₁
  have h_mem_s : ∀ t ∈ Set.Ioo (-r) r, t ∈ s := by
    intro t ht
    apply hδ_ball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg hr_δ) ht.1, lt_of_lt_of_le ht.2 hr_δ⟩
  have hy_pos : ∀ t ∈ Set.Ioo 0 r, 0 < y t := by
    intro t ht
    have hball : dist t 0 < r₁ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 hr_r₁
    have ht_ne : t ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := ne_of_gt ht.1
    have hdiv := hr₁ hball ht_ne
    have heq : y t = ((y t - y 0) / t) * t := by
      rw [hy0, sub_zero, div_mul_cancel₀ _ ht_ne]
    rw [heq]
    exact mul_pos hdiv ht.1
  have hy_neg : ∀ t ∈ Set.Ioo (-r) 0, y t < 0 := by
    intro t ht
    have hball : dist t 0 < r₁ := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_neg ht.2]
      linarith [ht.1]
    have ht_ne : t ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := ne_of_lt ht.2
    have hdiv := hr₁ hball ht_ne
    have heq : y t = ((y t - y 0) / t) * t := by
      rw [hy0, sub_zero, div_mul_cancel₀ _ ht_ne]
    rw [heq]
    exact mul_neg_of_pos_of_neg hdiv ht.2
  have hcont_y' : ∀ t ∈ Set.Ioo (-r) r, ContinuousAt (deriv y) t := fun t ht =>
    (hsol t (h_mem_s t ht)).2.continuousAt
  have hderiv_pos : ∀ t ∈ Set.Ioo 0 r, HasDerivAt (deriv y) 1 t := by
    intro t ht
    have h_sol := (hsol t (h_mem_s t ⟨by linarith [ht.1], ht.2⟩)).2
    have hyt := hy_pos t ht
    have hheav : heaviside 0 (y t) = 1 := by
      simp [heaviside, not_lt.mpr hyt.le, hyt]
    simpa [hheav] using h_sol
  have hderiv_neg : ∀ t ∈ Set.Ioo (-r) 0, HasDerivAt (deriv y) 0 t := by
    intro t ht
    have h_sol := (hsol t (h_mem_s t ⟨ht.1, by linarith [ht.2]⟩)).2
    have hyt := hy_neg t ht
    have hheav : heaviside 0 (y t) = 0 := by
      simp [heaviside, hyt]
    simpa [hheav] using h_sol
  have hmvt_pos : ∀ t ∈ Set.Ioo 0 r, (deriv y t - deriv y 0) / t = 1 := by
    intro t ht
    have hcont : ContinuousOn (deriv y) (Set.Icc 0 t) := fun ξ hξ =>
      (hcont_y' ξ ⟨by linarith [hξ.1], lt_of_le_of_lt hξ.2 ht.2⟩).continuousWithinAt
    have hdiff : ∀ ξ ∈ Set.Ioo 0 t, HasDerivAt (deriv y) 1 ξ := fun ξ hξ =>
      hderiv_pos ξ ⟨hξ.1, lt_trans hξ.2 ht.2⟩
    obtain ⟨ξ, _, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope (deriv y) (fun _ => 1) ht.1 hcont hdiff
    simpa using hξ_eq.symm
  have hmvt_neg : ∀ t ∈ Set.Ioo 0 r, (deriv y (-t) - deriv y 0) / (-t) = 0 := by
    intro t ht
    have hcont : ContinuousOn (deriv y) (Set.Icc (-t) 0) := fun ξ hξ =>
      (hcont_y' ξ ⟨lt_of_lt_of_le (neg_lt_neg ht.2) hξ.1, lt_of_le_of_lt hξ.2 hr_pos⟩).continuousWithinAt
    have hdiff : ∀ ξ ∈ Set.Ioo (-t) 0, HasDerivAt (deriv y) 0 ξ := fun ξ hξ =>
      hderiv_neg ξ ⟨lt_trans (neg_lt_neg ht.2) hξ.1, hξ.2⟩
    obtain ⟨ξ, _, hξ_eq⟩ :=
      exists_hasDerivAt_eq_slope (deriv y) (fun _ => 0) (neg_lt_zero.mpr ht.1) hcont hdiff
    have ht_ne : t ≠ 0 := ne_of_gt ht.1
    have h_diff0 : deriv y 0 - deriv y (-t) = 0 := by
      have : (deriv y 0 - deriv y (-t)) / (0 - (-t)) = 0 := hξ_eq.symm
      rw [sub_neg_eq_add, zero_add] at this
      exact (div_eq_zero_iff.mp this).resolve_right ht_ne
    have h_diff1 : deriv y (-t) - deriv y 0 = 0 := by linarith
    simp [h_diff1]
  have hy''0 := (hsol 0 ht0).2
  have hslope_y' : Tendsto (fun t => (deriv y t - deriv y 0) / t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (1 * heaviside 0 (y 0))) := by
    simpa [zero_add, smul_eq_mul, div_eq_inv_mul] using hy''0.tendsto_slope_zero
  let u : ℕ → ℝ := fun k => r / (k + 2 : ℝ)
  let v : ℕ → ℝ := fun k => -(r / (k + 2 : ℝ))
  have hu_mem : ∀ k : ℕ, u k ∈ Set.Ioo 0 r := by
    intro k
    refine ⟨by dsimp [u]; positivity, ?_⟩
    dsimp [u]
    rw [div_lt_iff₀ (by positivity)]
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hu_tend : Tendsto u atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ne_of_gt (hu_mem k).1⟩
    simpa [u] using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hv_tend : Tendsto v atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have h0 : Tendsto u atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hu_tend).1
      simpa [v] using h0.neg
    · exact neg_ne_zero.mpr (ne_of_gt (hu_mem k).1)
  have hlim1 : Tendsto (fun k => (deriv y (u k) - deriv y 0) / u k) atTop
      (𝓝 (1 * heaviside 0 (y 0))) := hslope_y'.comp hu_tend
  have hlim1' : Tendsto (fun k => (deriv y (u k) - deriv y 0) / u k) atTop (𝓝 1) := by
    simp [hmvt_pos (u _) (hu_mem _)]
  have hlim0 : Tendsto (fun k => (deriv y (v k) - deriv y 0) / v k) atTop
      (𝓝 (1 * heaviside 0 (y 0))) := hslope_y'.comp hv_tend
  have hlim0' : Tendsto (fun k => (deriv y (v k) - deriv y 0) / v k) atTop (𝓝 0) := by
    have heq : ∀ k, (deriv y (v k) - deriv y 0) / v k = 0 := fun k =>
      hmvt_neg (u k) (hu_mem k)
    simp [heq]
  have hL1 : 1 * heaviside 0 (y 0) = 1 := tendsto_nhds_unique hlim1 hlim1'
  have hL0 : 1 * heaviside 0 (y 0) = 0 := tendsto_nhds_unique hlim0 hlim0'
  linarith

end OMA.P_mo_85904

open OMA.P_mo_85904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85904.main) := mo_85904_disproof
