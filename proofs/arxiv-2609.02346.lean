import OMAStatements.S_arxiv_2609_02346
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02346.main := by
  show ∀ n : ℕ, ∃ p : ℕ, n < p ∧ Nat.Prime p
  intro n
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, by omega, hpp⟩
