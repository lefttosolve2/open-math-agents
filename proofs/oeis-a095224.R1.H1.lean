import OMAReductions.R_oeis_a095224_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a095224_R1.H1 := by
  intro n hn
  have sf : ∀ m : ℕ, m ≠ 0 → m.primeFactorsList.Nodup → Squarefree m := fun m hm h =>
    (Nat.squarefree_iff_nodup_primeFactorsList hm).mpr h
  have pf : ∀ m : ℕ, m.primeFactors = m.primeFactorsList.toFinset := fun m => rfl
  interval_cases n
  · exact ⟨1, by decide, by rw [Nat.fib_one]; exact squarefree_one, by simp⟩
  · refine ⟨3, by decide, ?_, ?_⟩
    · rw [show Nat.fib 3 = 2 by decide]; exact Nat.prime_two.squarefree
    · rw [show Nat.fib 3 = 2 by decide, Nat.prime_two.primeFactors]; rfl
  · refine ⟨8, by decide, ?_, ?_⟩
    · rw [show Nat.fib 8 = 21 by decide]
      exact sf 21 (by norm_num) (by simp only [Nat.primeFactorsList_ofNat]; decide)
    · rw [show Nat.fib 8 = 21 by decide, pf]; simp only [Nat.primeFactorsList_ofNat]; decide
  · refine ⟨15, by decide, ?_, ?_⟩
    · rw [show Nat.fib 15 = 610 by decide]
      exact sf 610 (by norm_num) (by simp only [Nat.primeFactorsList_ofNat]; decide)
    · rw [show Nat.fib 15 = 610 by decide, pf]; simp only [Nat.primeFactorsList_ofNat]; decide
  · refine ⟨20, by decide, ?_, ?_⟩
    · rw [show Nat.fib 20 = 6765 by decide]
      exact sf 6765 (by norm_num) (by simp only [Nat.primeFactorsList_ofNat]; decide)
    · rw [show Nat.fib 20 = 6765 by decide, pf]; simp only [Nat.primeFactorsList_ofNat]; decide
