import OMAReductions.R_oeis_a400795_R2
import Mathlib

open Filter

namespace A7BRoeis_a400795_R2_H1

theorem zero_density (c : ℕ → ℕ)
    (h : ∀ M : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, M * c N ≤ N) :
    Tendsto (fun N : ℕ => (c N : ℝ) / (N : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h (k + 1)
  refine ⟨N₀, fun N hN0 => ?_⟩
  have h1 := hN N hN0
  rw [Real.dist_eq, sub_zero]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hR : ((k : ℝ) + 1) * (c N : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  rcases Nat.eq_zero_or_pos N with hN0' | hNpos
  · subst hN0'; simpa using hε
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hNr]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  have hc0 : (0 : ℝ) ≤ c N := by positivity
  by_cases hc : (c N : ℝ) = 0
  · rw [hc]; positivity
  have hcp : (0 : ℝ) < c N := lt_of_le_of_ne hc0 (Ne.symm hc)
  nlinarith

end A7BRoeis_a400795_R2_H1

open A7BRoeis_a400795_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a400795_R2.H1 := by
  rintro ⟨hinf, h⟩
  exact ⟨hinf, zero_density (fun N => OMA.S_oeis_a400795.initialCount N) h⟩
