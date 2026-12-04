import OMAStatements.S_arxiv_2105_02686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx hrec n hn hfn hfm
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hfm
  have E1 := hrec m
  have E2 := hrec (m + 1)
  push_cast at E2
  have hxD : x₀ * (((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m
      - ((m : ℝ) + 1) * (f (m + 1)) ^ 2) = f (m + 1) * f m := by
    linear_combination (f m) * E2 - (f (m + 1)) * E1
  have hνD : ν * (((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m
      - ((m : ℝ) + 1) * (f (m + 1)) ^ 2)
      = (((m : ℝ) + 1) ^ 2 - 1) * f (m + 1 + 1) * f m
        - ((m : ℝ) + 1) ^ 2 * (f (m + 1)) ^ 2 := by
    linear_combination (((m : ℝ) + 1 + 1) * f (m + 1 + 1)) * E1
      - (((m : ℝ) + 1) * f (m + 1)) * E2
  have hD : ((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m
      - ((m : ℝ) + 1) * (f (m + 1)) ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hxD
    exact mul_ne_zero hfn hfm hxD.symm
  dsimp only
  rw [Nat.add_sub_cancel]
  push_cast
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hD]
    exact hxD
  · rw [eq_div_iff hD]
    exact hνD
