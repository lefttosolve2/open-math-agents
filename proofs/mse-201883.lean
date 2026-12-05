import OMAStatements.S_mse_201883
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_201883.main := by
  intro n hn
  have key : ∀ m : ℕ, ((3 : ℝ) / 2) ^ (m + 11) < (Nat.fib (m + 11) : ℝ) ∧ ((3 : ℝ) / 2) ^ (m + 12) < (Nat.fib (m + 12) : ℝ) := by
    intro m
    induction m with
    | zero =>
      have f11 : Nat.fib 11 = 89 := by first | decide | rfl | norm_num [Nat.fib_add_two]
      have f12 : Nat.fib 12 = 144 := by first | decide | rfl | norm_num [Nat.fib_add_two]
      simp only [Nat.zero_add, f11, f12]
      norm_num
    | succ k ih =>
      have e1 : k + 1 + 11 = k + 12 := by omega
      refine ⟨by rw [e1]; exact ih.2, ?_⟩
      have e : Nat.fib (k + 1 + 12) = Nat.fib (k + 11) + Nat.fib (k + 12) := by
        rw [show k + 1 + 12 = (k + 11) + 2 by omega, Nat.fib_add_two, show k + 11 + 1 = k + 12 by omega]
      rw [e]
      push_cast
      have p : ((3 : ℝ) / 2) ^ (k + 1 + 12) = ((3 : ℝ) / 2) ^ (k + 11) * (9 / 4) := by
        rw [show k + 1 + 12 = (k + 11) + 2 by omega, pow_add]
        norm_num
      have q : ((3 : ℝ) / 2) ^ (k + 12) = ((3 : ℝ) / 2) ^ (k + 11) * (3 / 2) := by
        rw [show k + 12 = (k + 11) + 1 by omega, pow_succ]
      have hpos : 0 < ((3 : ℝ) / 2) ^ (k + 11) := by positivity
      linarith [ih.1, ih.2, p, q, hpos]
  have h := (key (n - 11)).1
  rwa [show n - 11 + 11 = n by omega] at h
