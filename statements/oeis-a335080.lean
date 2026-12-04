import Mathlib

/-!
# A335080: First elements of maximal isospectral chains of length 1, or, equivalently, numbers with spectral basis of index 1.

Source: https://oeis.org/A335080
Credit: @bufoproover

Isospectral Chain Conjecture: There exist isospectral chains of any positive length. ([oeis.org](https://oeis.org/A335080))

For a positive integer M with at least two distinct prime divisors, its spectral
basis is the set of least nonnegative Chinese remainder representatives, one
for each prime-power factor in the prime factorization of M. Each representative
lies in the range from 0 through M − 1 and is congruent to 1 modulo its own
prime-power factor and to 0 modulo every other one. The index is k when the sum
of the basis elements is k * M + 1. ([vixra.org](https://vixra.org/pdf/2607.0089v2.pdf))

A chain of length n consists of N₁, …, Nₙ with the same spectral basis, with
N₁ = k * Nₖ and index Nₖ = k for every k from 1 through n. The chain need not
be maximal. In the formal statement, position k is represented by the element
of Fin n with value k − 1. ([oeis.org](https://oeis.org/A335080))
-/

namespace OMA.S_oeis_a335080

noncomputable def spectralBasis (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter fun a =>
    ∃ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors,
      Nat.ModEq (q ^ m.factorization q) a (if q = p then 1 else 0)

theorem main :
    ∀ (n : ℕ) (hn : 0 < n), ∃ N : Fin n → ℕ,
      ∀ i : Fin n,
        0 < N i ∧
        2 ≤ (N i).primeFactors.card ∧
        spectralBasis (N i) = spectralBasis (N ⟨0, hn⟩) ∧
        N ⟨0, hn⟩ = (i.val + 1) * N i ∧
        (spectralBasis (N i)).sum id = (i.val + 1) * N i + 1 := by
  sorry

end OMA.S_oeis_a335080
