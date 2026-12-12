import OMAReductions.R_TwinPrimes_twin_primes_R2
import Mathlib

open Filter
open TwinPrimes

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2.H1 := by
  intro h2 
  have kinf : ∀ S : Set ℕ, (∀ N : ℕ, ∃ n, N ≤ n ∧ n ∈ S) → S.Infinite := by
    intro S hS
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hS'⟩ := hS (B + 1)
    have := hB hS'
    omega
  have kfin : ∀ S : Set ℕ, (∃ N : ℕ, ∀ n, n ∈ S → n < N) → S.Finite := by
    rintro S ⟨N, hN⟩
    exact (Set.finite_lt_nat N).subset (fun n hn => hN n hn)
  have hp0 := h2
  apply kinf
  exact hp0
