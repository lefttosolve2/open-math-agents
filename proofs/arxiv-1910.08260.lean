import OMAStatements.S_arxiv_1910_08260
import Mathlib

/-!
On `[t₀, t₁]`, `x` is strictly decreasing and `y` strictly increasing, so `x ≥ 0`, `y > 0` after `t₀`,
and `Δ = x * dy - dx * y > 0` everywhere (at `t₀` it is `a * dy t₀`). Then the integrand equals
`1 / β * Δ + 1 / α * Δ = dy - dx`, and the fundamental theorem of calculus for `y - x` (whose derivative
`dy - dx` is positive, hence integrable) gives `(b - 0) - (0 - a) = a + b`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_08260.main := by
  intro x y dx dy t₀ t₁ a b ht ha _ hx₀ hy₀ hx₁ hy₁ hx hy hxneg hypos Δ α β
  have hcx : ContinuousOn x (Set.Icc t₀ t₁) :=
    fun s hs => (hx s hs).continuousAt.continuousWithinAt
  have hcy : ContinuousOn y (Set.Icc t₀ t₁) :=
    fun s hs => (hy s hs).continuousAt.continuousWithinAt
  have hxs : StrictAntiOn x (Set.Icc t₀ t₁) :=
    strictAntiOn_of_deriv_neg (convex_Icc t₀ t₁) hcx (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hx s (Set.Ioo_subset_Icc_self hs)).deriv]
      exact hxneg s (Set.Ioo_subset_Icc_self hs))
  have hys : StrictMonoOn y (Set.Icc t₀ t₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁) hcy (fun s hs => by
      rw [interior_Icc] at hs
      rw [(hy s (Set.Ioo_subset_Icc_self hs)).deriv]
      exact hypos s (Set.Ioo_subset_Icc_self hs))
  have hpos : ∀ s ∈ Set.Icc t₀ t₁, 0 < Δ s := by
    intro s hs
    have hmem1 : t₁ ∈ Set.Icc t₀ t₁ := ⟨ht.le, le_rfl⟩
    have hmem0 : t₀ ∈ Set.Icc t₀ t₁ := ⟨le_rfl, ht.le⟩
    have hxn : 0 ≤ x s := by
      rw [← hx₁]
      exact hxs.antitoneOn hs hmem1 hs.2
    show 0 < x s * dy s - dx s * y s
    rcases hs.1.eq_or_lt with h | h
    · subst h
      rw [hx₀, hy₀, mul_zero, sub_zero]
      exact mul_pos ha (hypos _ hs)
    · have hyp : 0 < y s := by
        rw [← hy₀]
        exact hys hmem0 hs h
      nlinarith [mul_nonneg hxn (hypos s hs).le, mul_pos (neg_pos.mpr (hxneg s hs)) hyp]
  have alg : ∀ D q p : ℝ, D ≠ 0 → q ≠ 0 → p ≠ 0 →
      (D / q + -D / p) / (D / q * (-D / p)) * D = q - p := by
    intro D q p hD hq hp
    rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (div_ne_zero hD hq)
      (div_ne_zero (neg_ne_zero.mpr hD) hp))]
    linear_combination D ^ 2 * p⁻¹ * (mul_inv_cancel₀ hq) - D ^ 2 * q⁻¹ * (mul_inv_cancel₀ hp)
  have hEq : Set.EqOn (fun t => (α t + β t) / (α t * β t) * Δ t) (fun t => dy t - dx t)
      (Set.uIcc t₀ t₁) := by
    intro s hs
    rw [Set.uIcc_of_le ht.le] at hs
    exact alg (Δ s) (dy s) (dx s) (hpos s hs).ne' (hypos s hs).ne' (hxneg s hs).ne
  have hFicc : ∀ s ∈ Set.Icc t₀ t₁, HasDerivAt (fun t => y t - x t) (dy s - dx s) s :=
    fun s hs => (hy s hs).sub (hx s hs)
  have hFu : ∀ s ∈ Set.uIcc t₀ t₁, HasDerivAt (fun t => y t - x t) (dy s - dx s) s := by
    rw [Set.uIcc_of_le ht.le]
    exact hFicc
  have hIoo : ∀ s ∈ Set.Ioo (min t₀ t₁) (max t₀ t₁), s ∈ Set.Icc t₀ t₁ := by
    rw [min_eq_left ht.le, max_eq_right ht.le]
    exact fun s hs => Set.Ioo_subset_Icc_self hs
  have hint : IntervalIntegrable (fun t => dy t - dx t) MeasureTheory.volume t₀ t₁ :=
    intervalIntegral.intervalIntegrable_deriv_of_nonneg (HasDerivAt.continuousOn hFu)
      (fun s hs => hFicc s (hIoo s hs))
      (fun s hs => by linarith [hypos s (hIoo s hs), hxneg s (hIoo s hs)])
  have h1 : ∫ t in t₀..t₁, (α t + β t) / (α t * β t) * Δ t = ∫ t in t₀..t₁, (dy t - dx t) :=
    intervalIntegral.integral_congr hEq
  have h2 : ∫ t in t₀..t₁, (dy t - dx t) = (y t₁ - x t₁) - (y t₀ - x t₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFu hint
  rw [h1, h2, hx₀, hy₀, hx₁, hy₁]
  ring
