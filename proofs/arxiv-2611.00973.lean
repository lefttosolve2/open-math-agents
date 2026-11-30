import OMAStatements.S_arxiv_2611_00973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_00973.main := by
  intro n
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
    have hf : (Nat.fib (n+3) : ℤ) = Nat.fib (n+1) + Nat.fib (n+2) := by
      exact_mod_cast (show Nat.fib (n+1+2) = Nat.fib (n+1) + Nat.fib (n+1+1) from Nat.fib_add_two)
    have hf2 : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by
      exact_mod_cast (@Nat.fib_add_two n)
    simp only [Nat.add_assoc, Nat.reduceAdd, pow_succ, pow_zero, one_mul] at *
    nlinarith