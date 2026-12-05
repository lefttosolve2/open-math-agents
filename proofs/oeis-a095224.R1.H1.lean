import OMAReductions.R_oeis_a095224_R1

-- Step oeis-a095224.R1.H1: hypothesis H1 of reduction oeis-a095224.R1
-- Credit: @58trgrgy2s-oss
-- Witnesses fib 1 = 1, fib 3 = 2, fib 8 = 3·7, fib 15 = 2·5·61, fib 20 = 3·5·11·41: squarefree products of distinct primes with 0..4 prime factors.

namespace OMA.P_oeis_a095224_R1_H1

theorem fib1 : Nat.fib 1 = 1 := by decide
theorem fib3 : Nat.fib 3 = 2 := by decide
theorem fib8 : Nat.fib 8 = 3 * 7 := by decide
theorem fib15 : Nat.fib 15 = 2 * 5 * 61 := by decide
theorem fib20 : Nat.fib 20 = 3 * 5 * 11 * 41 := by decide

end OMA.P_oeis_a095224_R1_H1

open OMA.P_oeis_a095224_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a095224_R1.H1 := by
  have p2 : Nat.Prime 2 := by norm_num
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have p41 : Nat.Prime 41 := by norm_num
  have p61 : Nat.Prime 61 := by norm_num
  intro n hn
  interval_cases n
  · refine ⟨1, by rw [fib1], by rw [fib1]; exact squarefree_one, by rw [fib1]; simp⟩
  · refine ⟨3, by rw [fib3]; norm_num, by rw [fib3]; exact p2.squarefree, by rw [fib3, p2.primeFactors]; simp⟩
  · refine ⟨8, by rw [fib8]; norm_num, ?_, ?_⟩
    · rw [fib8, Nat.squarefree_mul_iff]
      exact ⟨by norm_num, p3.squarefree, p7.squarefree⟩
    · rw [fib8, Nat.primeFactors_mul (by norm_num) (by norm_num), p3.primeFactors, p7.primeFactors]
      decide
  · refine ⟨15, by rw [fib15]; norm_num, ?_, ?_⟩
    · rw [fib15, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
      exact ⟨by norm_num, ⟨by norm_num, p2.squarefree, p5.squarefree⟩, p61.squarefree⟩
    · rw [fib15, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num), p2.primeFactors, p5.primeFactors,
        p61.primeFactors]
      decide
  · refine ⟨20, by rw [fib20]; norm_num, ?_, ?_⟩
    · rw [fib20, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.squarefree_mul_iff]
      exact ⟨by norm_num, ⟨by norm_num, ⟨by norm_num, p3.squarefree, p5.squarefree⟩, p11.squarefree⟩,
        p41.squarefree⟩
    · rw [fib20, Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num), p3.primeFactors, p5.primeFactors,
        p11.primeFactors, p41.primeFactors]
      decide
