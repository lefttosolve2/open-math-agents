import OMAStatements.S_arxiv_2606_07875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S S₀ ρ η hρ h0 hη
  have key : ∀ v, (Real.sqrt ρ - η) * ‖v‖ ≤ ‖S v‖ := by
    intro v
    have h1 : Real.sqrt ρ * ‖v‖ ≤ ‖S₀ v‖ := by
      have h2 : (Real.sqrt ρ * ‖v‖) ^ 2 ≤ ‖S₀ v‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hρ.le]
        exact h0 v
      have hnn : 0 ≤ Real.sqrt ρ * ‖v‖ := mul_nonneg (Real.sqrt_nonneg ρ) (norm_nonneg v)
      by_contra hlt
      push_neg at hlt
      have h5 := pow_lt_pow_left₀ hlt (norm_nonneg (S₀ v)) (two_ne_zero)
      linarith
    have h3 : ‖(S - S₀) v‖ ≤ η * ‖v‖ := by
      calc ‖(S - S₀) v‖ ≤ ‖S - S₀‖ * ‖v‖ := (S - S₀).le_opNorm v
        _ ≤ η * ‖v‖ := mul_le_mul_of_nonneg_right hη (norm_nonneg v)
    have h4 : ‖S₀ v‖ ≤ ‖S v‖ + ‖(S - S₀) v‖ := by
      have h6 : S₀ v = S v - (S - S₀) v := by simp
      rw [h6]
      exact norm_sub_le _ _
    linarith
  refine ⟨?_, ?_⟩
  · intro v
    have hm : max (Real.sqrt ρ - η) 0 * ‖v‖ ≤ ‖S v‖ := by
      rcases le_total (Real.sqrt ρ - η) 0 with h | h
      · rw [max_eq_right h, zero_mul]
        exact norm_nonneg _
      · rw [max_eq_left h]
        exact key v
    have hnn : 0 ≤ max (Real.sqrt ρ - η) 0 * ‖v‖ :=
      mul_nonneg (le_max_right _ _) (norm_nonneg v)
    have h7 := pow_le_pow_left₀ hnn hm 2
    rw [mul_pow] at h7
    exact h7
  · intro hlt
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h8 := key v
    rw [hv, norm_zero] at h8
    have hpos : 0 < Real.sqrt ρ - η := by linarith
    have h9 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.1 h9
