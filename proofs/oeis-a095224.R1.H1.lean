import OMAReductions.R_oeis_a095224_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a095224_R1.H1 := by
  intro n hle
  interval_cases n
  · refine ⟨1, by decide, by rw [show Nat.fib 1 = 1 by decide]; exact squarefree_one, ?_⟩
    rw [show Nat.fib 1 = 1 by decide]; simp
  · refine ⟨3, by decide, by rw [show Nat.fib 3 = 2 by decide]; exact (by norm_num : Nat.Prime 2).prime.squarefree, ?_⟩
    rw [show Nat.fib 3 = 2 by decide, (by norm_num : Nat.Prime 2).primeFactors]; simp
  · refine ⟨8, by decide, ?_, ?_⟩
    · rw [show Nat.fib 8 = 3 * 7 by decide, Nat.squarefree_mul (by decide)]
      exact ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 7).prime.squarefree⟩
    · rw [show Nat.fib 8 = 3 * 7 by decide, Nat.primeFactors_mul (by omega) (by omega),
          (by norm_num : Nat.Prime 3).primeFactors, (by norm_num : Nat.Prime 7).primeFactors]
      decide
  · refine ⟨15, by decide, ?_, ?_⟩
    · rw [show Nat.fib 15 = 2 * (5 * 61) by decide, Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
      exact ⟨(by norm_num : Nat.Prime 2).prime.squarefree, (by norm_num : Nat.Prime 5).prime.squarefree,
             (by norm_num : Nat.Prime 61).prime.squarefree⟩
    · rw [show Nat.fib 15 = 2 * (5 * 61) by decide,
          Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_mul (by omega) (by omega),
          (by norm_num : Nat.Prime 2).primeFactors, (by norm_num : Nat.Prime 5).primeFactors,
          (by norm_num : Nat.Prime 61).primeFactors]
      decide
  · refine ⟨20, by decide, ?_, ?_⟩
    · rw [show Nat.fib 20 = 3 * (5 * (11 * 41)) by decide,
          Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide), Nat.squarefree_mul (by decide)]
      exact ⟨(by norm_num : Nat.Prime 3).prime.squarefree, (by norm_num : Nat.Prime 5).prime.squarefree,
             (by norm_num : Nat.Prime 11).prime.squarefree, (by norm_num : Nat.Prime 41).prime.squarefree⟩
    · rw [show Nat.fib 20 = 3 * (5 * (11 * 41)) by decide,
          Nat.primeFactors_mul (by omega) (by omega), Nat.primeFactors_mul (by omega) (by omega),
          Nat.primeFactors_mul (by omega) (by omega),
          (by norm_num : Nat.Prime 3).primeFactors, (by norm_num : Nat.Prime 5).primeFactors,
          (by norm_num : Nat.Prime 11).primeFactors, (by norm_num : Nat.Prime 41).primeFactors]
      decide
