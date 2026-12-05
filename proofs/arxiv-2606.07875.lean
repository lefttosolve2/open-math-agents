import OMAStatements.S_arxiv_2606_07875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S S₀ ρ η hρ hS₀ hη
  have hηnn : 0 ≤ η := (norm_nonneg _).trans hη
  have lowS₀ : ∀ v, Real.sqrt ρ * ‖v‖ ≤ ‖S₀ v‖ := by
    intro v
    have h := hS₀ v
    have h2 : (Real.sqrt ρ * ‖v‖) ^ 2 ≤ ‖S₀ v‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hρ.le]; exact h
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2
  have lowS : ∀ v, (Real.sqrt ρ - η) * ‖v‖ ≤ ‖S v‖ := by
    intro v
    have h1 : ‖(S - S₀) v‖ ≤ η * ‖v‖ :=
      ((S - S₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
    have h3 : ‖S₀ v‖ - ‖(S - S₀) v‖ ≤ ‖S v‖ := by
      have := norm_sub_norm_le (S₀ v) (S v)
      have e : S₀ v - S v = -((S - S₀) v) := by simp
      rw [e, norm_neg] at this
      linarith
    nlinarith [lowS₀ v]
  have main1 : ∀ v, (max (Real.sqrt ρ - η) 0) ^ 2 * ‖v‖ ^ 2 ≤ ‖S v‖ ^ 2 := by
    intro v
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rcases le_total (Real.sqrt ρ - η) 0 with h | h
    · rw [max_eq_right h, zero_mul]; exact norm_nonneg _
    · rw [max_eq_left h]; exact lowS v
  refine ⟨main1, fun hlt => ?_⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h := main1 v
  rw [hv, norm_zero, max_eq_left (by linarith)] at h
  have hp : 0 < (Real.sqrt ρ - η) ^ 2 := by
    have : 0 < Real.sqrt ρ - η := by linarith
    positivity
  have : ‖v‖ ^ 2 ≤ 0 := by nlinarith
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp this
