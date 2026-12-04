import OMAStatements.S_oeis_a397128

-- Reduction oeis-a397128.R1 of A397128: Lexicographically earliest sequence of distinct numbers k that are neither squarefree nor powerful (k in A332785), such that for a
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a397128: existence of the lexicographically least valid sequence, and the permutation core

The target asks for a lexicographically least valid sequence whose range is exactly A332785. This splits it
into its two independent halves.

* `H1` (existence): some valid sequence is lexicographically least. This is a real lemma, not an assumption of
  the conjecture: every clause of `Valid` involves only finitely many coordinates (injectivity pairwise,
  membership in A332785 per term, the run condition at `n` only the terms `n - 1, n, n + 1, n + 2`). So the
  coordinatewise minimum over valid extensions of the current prefix is again valid and lexicographically
  least, once one valid sequence is known. One is explicit: `p_m ^ 2 * q_m, p_m * q_m ^ 2` for the `m`-th pair of
  distinct fresh primes (each run has length exactly `2`).
* `H2` (the open core): every lexicographically least valid sequence reaches every element of A332785. This is
  the EKG-type permutation statement of the OEIS entry (the analogous claim for A280864 is also open).

`main` combines them; the inclusion `Set.range a ⊆ A332785` comes from validity.
-/

namespace OMA.R_oeis_a397128_R1

/-- Existence: some valid sequence is lexicographically least among all valid sequences. -/
def H1 : Prop := ∃ a : ℕ → ℕ, OMA.S_oeis_a397128.IsLexLeast a

/-- The permutation core: a lexicographically least valid sequence takes every value in A332785. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a397128.IsLexLeast a →
    ∀ k : ℕ, OMA.S_oeis_a397128.S k → ∃ n : ℕ, a n = k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397128.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := h1
  refine ⟨a, ha, ?_⟩
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    exact ha.1.2.1 n
  · intro hk
    exact h2 a ha k hk

end OMA.R_oeis_a397128_R1
