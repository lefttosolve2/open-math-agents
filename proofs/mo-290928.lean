import OMAStatements.S_mo_290928
import Mathlib

/-!
As a comment on the question says, differentiability gives `|x(t) - x(τ)| = O(|t - τ|)`.
Writing `f(τ) = s(τ)^2 (t - τ)^(1 - α)` with `s` the slope of `x` between `τ` and `t`, the
slope stays bounded near `t`, so `f(τ) → 0` as `τ → t`. With the value `f(t) = 0` (division by
zero is zero) `f` is continuous on the compact interval `[t₀, t]`, hence integrable there.
-/

namespace OMA.P290928

open Filter Topology

lemma cont (x : ℝ → ℝ) (hx : Differentiable ℝ x) (t₀ t α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    ContinuousOn (fun τ => (x t - x τ) ^ 2 / (t - τ) ^ (α + 1)) (Set.Icc t₀ t) := by
  intro τ hτ
  rcases lt_or_eq_of_le hτ.2 with hlt | heq
  · apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div
    · exact ((continuous_const.sub hx.continuous).pow 2).continuousAt
    · exact (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inr (by linarith))
    · exact (Real.rpow_pos_of_pos (by linarith) _).ne'
  · subst heq
    have hd : HasDerivAt x (deriv x τ) τ := (hx τ).hasDerivAt
    have hs := hasDerivAt_iff_tendsto_slope.mp hd
    set K := |deriv x τ| + 1 with hK
    have hev : ∀ᶠ y in 𝓝[≠] τ, ‖slope x τ y‖ < K :=
      hs.norm.eventually (gt_mem_nhds (by rw [Real.norm_eq_abs]; linarith))
    have hev2 : ∀ᶠ y in 𝓝[Set.Icc t₀ τ] τ,
        ‖(x τ - x y) ^ 2 / (τ - y) ^ (α + 1)‖ ≤ K ^ 2 * (τ - y) ^ (1 - α) := by
      have hA := eventually_nhdsWithin_iff.mp hev
      have hB : ∀ᶠ y in 𝓝[Set.Icc t₀ τ] τ, y ∈ Set.Icc t₀ τ := self_mem_nhdsWithin
      filter_upwards [nhdsWithin_le_nhds hA, hB] with y hy hyI
      rcases lt_or_eq_of_le hyI.2 with hlt | rfl
      · have hd' : 0 < τ - y := by linarith
        have hsl := hy (ne_of_lt hlt)
        have hne : y - τ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hlt)
        have hD : (τ - y) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hd' _).ne'
        have heq : (x τ - x y) ^ 2 / (τ - y) ^ (α + 1) =
            (slope x τ y) ^ 2 * (τ - y) ^ (1 - α) := by
          rw [slope_def_field]
          have e1 : (τ - y) ^ (1 - α) = (τ - y) ^ (2 : ℝ) / (τ - y) ^ (α + 1) := by
            rw [← Real.rpow_sub hd']; ring_nf
          rw [e1, Real.rpow_two]
          field_simp
          ring
        rw [heq, norm_mul, norm_pow, Real.norm_eq_abs (_ ^ (1 - α)),
          abs_of_nonneg (Real.rpow_nonneg hd'.le _)]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hd'.le _)
        exact pow_le_pow_left₀ (norm_nonneg _) hsl.le 2
      · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_div, norm_zero]
        positivity
    have hlim : Tendsto (fun y => K ^ 2 * (τ - y) ^ (1 - α)) (𝓝[Set.Icc t₀ τ] τ) (𝓝 0) := by
      have hc : ContinuousAt (fun y => K ^ 2 * (τ - y) ^ (1 - α)) τ :=
        continuousAt_const.mul ((continuous_const.sub continuous_id).continuousAt.rpow_const
          (Or.inr (by linarith)))
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc t₀ τ))
      simpa [Real.zero_rpow (by linarith : (1 - α) ≠ 0)] using this
    show Tendsto _ _ _
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact squeeze_zero_norm' hev2 hlim

end OMA.P290928

open OMA.P290928 in
theorem OMA.solution : type_of% @OMA.S_mo_290928.main := by
  intro x hx t₀ t α ht h0 h1
  exact ((cont x hx t₀ t α h0 h1).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
