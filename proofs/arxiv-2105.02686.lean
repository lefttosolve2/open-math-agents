import OMAStatements.S_arxiv_2105_02686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx h n hn hfn hfn1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hfn1 ⊢
  have E1 := h (m + 1)
  have E2 := h m
  push_cast at E1 E2 hfn ⊢
  have key : x₀ * (((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m - ((m : ℝ) + 1) * (f (m + 1))^2)
      = f (m + 1) * f m := by
    linear_combination f m * E1 - f (m + 1) * E2
  have hD : ((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m - ((m : ℝ) + 1) * (f (m + 1))^2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at key
    exact mul_ne_zero hfn hfn1 key.symm
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff hD]
    linear_combination key
  · rw [eq_div_iff hD]
    apply mul_left_cancel₀ hx
    linear_combination (ν - ((m:ℝ) + 1)) * key + f m * E1
