import OMAStatements.S_mse_1911973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1911973.main := by
  intro P
  constructor
  · intro h
    refine ⟨P.eval 0, ?_⟩
    have hn : ∀ n : ℕ, P.eval (n : ℝ) = P.eval 0 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [h ((k + 1 : ℕ) : ℝ)]
        have e : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
        rw [e]
        exact ih
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℝ)) Nat.cast_injective
    intro n
    simp [hn n]
  · rintro ⟨c, rfl⟩ x
    simp
