import OMAStatements.S_mo_148548
import Mathlib

/-!
# Proof of mo-148548

Let `p = FormalMultilinearSeries.ofScalars ℂ a` and `q = FormalMultilinearSeries.ofScalars ℂ (lagged d scale a)`.

1. Assuming `1 ≤ p.radius`, if `q.radius < 1` we choose `r : ℝ≥0` with `q.radius < r < 1`
   and set `s = NNReal.sqrt r`, so `s < 1` and `s ^ 2 = r`.
2. Since `s < 1 ≤ p.radius`, `FormalMultilinearSeries.isLittleO_of_lt_radius` gives a global
   bound `‖a k‖ * s ^ k ≤ C` (with `0 ≤ C`) for all `k : ℕ`.
3. For every `k : ℕ`, either `k ≤ d` (so `lagged d scale a k = 0`) or `d < k`, in which case
   `r ^ k = s ^ k * s ^ k ≤ s ^ k * s ^ (k - d)` implies
   `‖q k‖ * r ^ k ≤ scale ^ d * (‖a k‖ * s ^ k) * (‖a (k - d)‖ * s ^ (k - d)) ≤ scale ^ d * C ^ 2`.
4. By `FormalMultilinearSeries.le_radius_of_bound`, `r ≤ q.radius`, contradicting `q.radius < r`.
   Hence `1 ≤ q.radius`, and `FormalMultilinearSeries.analyticOnNhd` restricted from
   `Metric.eball 0 q.radius` to `Metric.eball 0 1` yields analyticity of `ofScalarsSum`.
-/

open scoped NNReal ENNReal

namespace OMA_mo_148548

private lemma bound_of_lt_radius {a : ℕ → ℂ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖a k‖ * (s : ℝ) ^ k ≤ C := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  rcases p.isLittleO_of_lt_radius hs with ⟨α, ⟨hα0, hα1⟩, hlo⟩
  have hbd := hlo.bound zero_lt_one
  rw [Filter.eventually_atTop] at hbd
  rcases hbd with ⟨N, hN⟩
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, ‖a k‖ * (s : ℝ) ^ k
  have hC0 : 0 ≤ C := by
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => by positivity)
  refine ⟨C, hC0, fun k => ?_⟩
  by_cases hk : k < N
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hk
    have hle : ‖a k‖ * (s : ℝ) ^ k ≤ ∑ j ∈ Finset.range N, ‖a j‖ * (s : ℝ) ^ j :=
      Finset.single_le_sum (f := fun j : ℕ => ‖a j‖ * (s : ℝ) ^ j)
        (fun j _ => by positivity) hmem
    linarith
  · have hge : N ≤ k := Nat.le_of_not_lt hk
    have hkN := hN k hge
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hα0.le k), one_mul] at hkN
    have hpnorm : ‖p k‖ = ‖a k‖ := FormalMultilinearSeries.ofScalars_norm ℂ a k
    rw [hpnorm] at hkN
    have hα_le : α ^ k ≤ 1 := pow_le_one₀ hα0.le hα1.le
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖a j‖ * (s : ℝ) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    nlinarith

end OMA_mo_148548

theorem OMA.solution : type_of% @OMA.S_mo_148548.main := by
  intro d scale a _ hscale _ hrad
  let p := FormalMultilinearSeries.ofScalars ℂ a
  let q := FormalMultilinearSeries.ofScalars ℂ (OMA.S_mo_148548.lagged d scale a)
  have hrad_q : 1 ≤ q.radius := by
    by_contra hlt
    rw [not_le] at hlt
    have hne_top : q.radius ≠ ⊤ := ne_top_of_lt hlt
    have hto : (q.radius.toNNReal : ℝ≥0∞) = q.radius := ENNReal.coe_toNNReal hne_top
    have hto_lt : q.radius.toNNReal < 1 := by
      rw [← ENNReal.coe_lt_coe, hto]
      exact hlt
    let r : ℝ≥0 := (q.radius.toNNReal + 1) / 2
    have hqr : q.radius < (r : ℝ≥0∞) := by
      rw [← hto, ENNReal.coe_lt_coe]
      dsimp [r]
      linarith
    have hr1 : r < 1 := by
      dsimp [r]
      linarith
    let s : ℝ≥0 := NNReal.sqrt r
    have hs_sq : s * s = r := NNReal.mul_self_sqrt r
    have hs1 : s < 1 := by
      by_contra hge
      rw [not_lt] at hge
      have h1le : (1 : ℝ≥0) ≤ r := by
        rw [← hs_sq]
        simpa using mul_le_mul' hge hge
      exact (not_le_of_gt hr1) h1le
    have hs_rad : (s : ℝ≥0∞) < p.radius :=
      lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hs1) hrad
    rcases OMA_mo_148548.bound_of_lt_radius hs_rad with ⟨C, hC0, hCbd⟩
    let M : ℝ := scale ^ d * C * C
    have hM0 : 0 ≤ M := by positivity
    have hq_bd : ∀ k : ℕ, ‖q k‖ * (r : ℝ) ^ k ≤ M := by
      intro k
      rw [FormalMultilinearSeries.ofScalars_norm]
      by_cases hdk : d < k
      · have hrk : (r : ℝ) ^ k = (s : ℝ) ^ k * (s : ℝ) ^ k := by
          have hsr : (r : ℝ) = (s : ℝ) * (s : ℝ) := by exact_mod_cast hs_sq.symm
          rw [hsr, mul_pow]
        have hsk_le : (s : ℝ) ^ k ≤ (s : ℝ) ^ (k - d) :=
          pow_le_pow_of_le_one (by positivity) (NNReal.coe_le_coe.mpr hs1.le) (Nat.sub_le k d)
        have hlag : ‖OMA.S_mo_148548.lagged d scale a k‖ =
            scale ^ d * ‖a k‖ * ‖a (k - d)‖ := by
          simp only [OMA.S_mo_148548.lagged, if_pos hdk, norm_mul, norm_pow,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale, norm_star]
        rw [hlag, hrk]
        calc
          scale ^ d * ‖a k‖ * ‖a (k - d)‖ * ((s : ℝ) ^ k * (s : ℝ) ^ k)
            ≤ scale ^ d * ‖a k‖ * ‖a (k - d)‖ * ((s : ℝ) ^ k * (s : ℝ) ^ (k - d)) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hsk_le (by positivity)
          _ = scale ^ d * (‖a k‖ * (s : ℝ) ^ k) * (‖a (k - d)‖ * (s : ℝ) ^ (k - d)) := by ring
          _ ≤ scale ^ d * C * C := by
                have ha1 := hCbd k
                have ha2 := hCbd (k - d)
                have h1 : scale ^ d * (‖a k‖ * (s : ℝ) ^ k) ≤ scale ^ d * C :=
                  mul_le_mul_of_nonneg_left ha1 (by positivity)
                have h2 : scale ^ d * (‖a k‖ * (s : ℝ) ^ k) * (‖a (k - d)‖ * (s : ℝ) ^ (k - d)) ≤
                    (scale ^ d * C) * C :=
                  mul_le_mul h1 ha2 (by positivity) (by positivity)
                exact h2
      · simp [OMA.S_mo_148548.lagged, if_neg hdk, hM0]
    have hle_q : (r : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound M hq_bd
    exact (not_le_of_gt hqr) hle_q
  refine ⟨hrad_q, ?_⟩
  have han : AnalyticOnNhd ℂ q.sum (Metric.eball 0 q.radius) := q.analyticOnNhd
  change AnalyticOnNhd ℂ q.sum (Metric.eball 0 1)
  exact han.mono (Metric.eball_subset_eball hrad_q)
