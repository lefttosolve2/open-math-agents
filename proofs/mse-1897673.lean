import OMAStatements.S_mse_1897673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1897673.main := by
  intro P
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨a, ha0, has⟩ : ∃ a : ℕ → ℝ, a 0 = 0 ∧ ∀ n, a (n + 1) = a n ^ 2 + 1 :=
      ⟨fun n => Nat.rec 0 (fun _ y => y ^ 2 + 1) n, rfl, fun n => rfl⟩
    have hP : ∀ n, P.eval (a n) = a n := by
      intro n
      induction n with
      | zero => rw [ha0, h0]
      | succ k ih => rw [has, h, ih]
    have hmono : StrictMono a := strictMono_nat_of_lt_succ (fun n => by
      rw [has]
      nlinarith [sq_nonneg (2 * a n - 1)])
    apply Polynomial.eq_of_infinite_eval_eq P Polynomial.X
    apply Set.infinite_of_injective_forall_mem hmono.injective
    intro n
    simp only [Set.mem_setOf_eq, Polynomial.eval_X]
    exact hP n
  · rintro rfl
    simp
