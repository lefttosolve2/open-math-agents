import OMAStatements.S_oeis_a077627
import Mathlib

/-! # Reduction oeis-a077627.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a077627_R1

open OMA.S_oeis_a077627

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 0<n → n ≤ 100 → (∃ z : ℤ, IsGreatest (periodTerms (3^n-1)) z ∧ (Even n → z=2*((3:ℤ)^(n/2)-1)) ∧ (0 ≤ (z:ℝ)-comparison n ∧ (z:ℝ)-comparison n < 2) ∧ ((∃ k : ℕ, n=3^(k+1)) → z=⌈comparison n⌉+1) ∧ ((¬ ∃ k : ℕ, n=3^(k+1)) → z=⌈comparison n⌉))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0<n → (∃ z : ℤ, IsGreatest (periodTerms (3^n-1)) z ∧ (Even n → z=2*((3:ℤ)^(n/2)-1)) ∧ (0 ≤ (z:ℝ)-comparison n ∧ (z:ℝ)-comparison n < 2) ∧ ((∃ k : ℕ, n=3^(k+1)) → z=⌈comparison n⌉+1) ∧ ((¬ ∃ k : ℕ, n=3^(k+1)) → z=⌈comparison n⌉))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077627.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a077627_R1
