import OMAStatements.S_arxiv_2606_07875
import Mathlib

/-!
From `ρ ‖v‖² ≤ ‖S₀ v‖²` we get `sqrt ρ ‖v‖ ≤ ‖S₀ v‖ ≤ ‖S v‖ + ‖S - S₀‖ ‖v‖ ≤ ‖S v‖ + η ‖v‖`, hence
`(sqrt ρ - η) ‖v‖ ≤ ‖S v‖`. Squaring gives the first claim (trivial when `sqrt ρ - η ≤ 0`). If
`η < sqrt ρ` and `S v = 0`, the inequality forces `‖v‖ = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S S₀ ρ η hρ h0 hη
  have hlow : ∀ v, (Real.sqrt ρ - η) * ‖v‖ ≤ ‖S v‖ := by
    intro v
    have h1 : Real.sqrt ρ * ‖v‖ ≤ ‖S₀ v‖ := by
      by_contra hlt
      rw [not_le] at hlt
      have h2 := mul_self_lt_mul_self (norm_nonneg (S₀ v)) hlt
      have e : (Real.sqrt ρ * ‖v‖) * (Real.sqrt ρ * ‖v‖) = ρ * ‖v‖ ^ 2 := by
        rw [← pow_two, mul_pow, Real.sq_sqrt hρ.le]
      have h3 := h0 v
      rw [e] at h2
      nlinarith
    have e2 : S₀ v = S v - (S - S₀) v := by
      rw [sub_apply, sub_sub_cancel]
    have h4 : ‖S₀ v‖ ≤ ‖S v‖ + ‖(S - S₀) v‖ := by
      rw [e2]
      exact norm_sub_le _ _
    have h5 : ‖(S - S₀) v‖ ≤ η * ‖v‖ :=
      ((S - S₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg v))
    linarith
  have key : ∀ v, (max (Real.sqrt ρ - η) 0) ^ 2 * ‖v‖ ^ 2 ≤ ‖S v‖ ^ 2 := by
    intro v
    rcases le_total (Real.sqrt ρ - η) 0 with h | h
    · rw [max_eq_right h]
      have e : (0 : ℝ) ^ 2 * ‖v‖ ^ 2 = 0 := by ring
      rw [e]
      positivity
    · rw [max_eq_left h, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg h (norm_nonneg v)) (hlow v) 2
  refine ⟨key, fun hlt => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := hlow v
  rw [hv, norm_zero] at h1
  have hpos : 0 < Real.sqrt ρ - η := sub_pos.mpr hlt
  have h2 : ‖v‖ ≤ 0 := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos hpos hc]
  exact norm_eq_zero.mp (le_antisymm h2 (norm_nonneg v))
