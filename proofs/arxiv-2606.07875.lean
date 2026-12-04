import OMAStatements.S_arxiv_2606_07875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S S₀ ρ η hρ h0 hη
  have key : ∀ v, (Real.sqrt ρ - η) * ‖v‖ ≤ ‖S v‖ := by
    intro v
    have h1 : Real.sqrt ρ * ‖v‖ ≤ ‖S₀ v‖ := by
      have := h0 v
      rw [← Real.sqrt_sq (norm_nonneg (S₀ v)), ← Real.sqrt_sq (norm_nonneg v),
        ← Real.sqrt_mul hρ.le]
      exact Real.sqrt_le_sqrt this
    have h2 : ‖(S - S₀) v‖ ≤ η * ‖v‖ :=
      ((S - S₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg v))
    have h3 : ‖S₀ v‖ ≤ ‖S v‖ + ‖(S - S₀) v‖ := by
      have e : S₀ v = S v - (S - S₀) v := by simp
      rw [e]
      exact norm_sub_le _ _
    nlinarith
  constructor
  · intro v
    rcases le_or_gt (Real.sqrt ρ - η) 0 with h | h
    · rw [max_eq_right h]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [max_eq_left h.le, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (key v) 2
  · intro hlt a b hab
    have hS : S (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hk := key (a - b)
    rw [hS, norm_zero] at hk
    have hpos : 0 < Real.sqrt ρ - η := by linarith
    have hn : ‖a - b‖ ≤ 0 := by nlinarith [norm_nonneg (a - b)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
