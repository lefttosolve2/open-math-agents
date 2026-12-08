import OMAStatements.S_mse_339732
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_339732.main := by
  intro p hp
  refine ⟨p.eval 0, ?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  have hn : ∀ n : ℕ, p.eval (3 * (n : ℝ)) = p.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [← ih, hp (3 * (k : ℝ))]
      congr 1
      push_cast
      ring
  have hsub : Set.range (fun n : ℕ => 3 * (n : ℝ)) ⊆
      {x | p.eval x = (Polynomial.C (p.eval 0)).eval x} := by
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.eval_C]
    exact hn n
  refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
  intro m n hmn
  have h3 := mul_left_cancel₀ (by norm_num : (3 : ℝ) ≠ 0) hmn
  exact_mod_cast h3
