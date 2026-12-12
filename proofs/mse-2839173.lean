import OMAStatements.S_mse_2839173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2839173.main := by
  intro A _ _ a
  constructor
  · intro hP
    by_contra ha
    have hmem : a ∈ Ideal.span ({a ^ 2} : Set A) := by
      have h : a * a ∈ Ideal.span ({a ^ 2} : Set A) := by
        rw [← sq]
        exact Ideal.mem_span_singleton_self _
      rcases hP.mem_or_mem h with h' | h' <;> exact h'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have hca : c * a = 1 := by
      apply mul_left_cancel₀ ha
      linear_combination hc
    apply hP.ne_top
    rw [Ideal.span_singleton_eq_top]
    exact (IsUnit.of_mul_eq_one_right c hca).pow 2
  · rintro rfl
    rw [show (0 : A) ^ 2 = 0 by ring, Ideal.span_singleton_eq_bot.mpr rfl]
    exact Ideal.bot_prime
