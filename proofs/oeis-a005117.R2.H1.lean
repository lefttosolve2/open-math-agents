import OMAReductions.R_oeis_a005117_R2
import Mathlib

open OMA.S_oeis_a005117

theorem OMA.solution : OMA.R_oeis_a005117_R2.H1 := by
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
  intro h n hn
  obtain ⟨h1, h1b⟩ := h n hn
  refine ⟨?_, h1b⟩
  apply kinf
  exact h1
