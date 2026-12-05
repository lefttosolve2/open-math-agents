import OMAReductions.R_oeis_a095224_R1
import Mathlib

-- Step oeis-a095224.R1.H1: explicit indices k = 1, 3, 8, 16, 20 (Fibonacci numbers 1, 2, 21, 987, 6765), factored by the primeFactorsList simproc.


open Nat in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a095224_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨1, by decide, by simp, by simp⟩
  · refine ⟨3, by decide, ?_, ?_⟩ <;> rw [show Nat.fib 3 = 2 by decide]
    · exact Nat.prime_two.squarefree
    · simp [Nat.primeFactors]
  · refine ⟨8, by decide, ?_, ?_⟩ <;> rw [show Nat.fib 8 = 21 by decide]
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · refine ⟨16, by decide, ?_, ?_⟩ <;> rw [show Nat.fib 16 = 987 by decide]
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
  · refine ⟨20, by decide, ?_, ?_⟩ <;> rw [show Nat.fib 20 = 6765 by decide]
    · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]; simp [Nat.primeFactorsList_ofNat]
    · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]
