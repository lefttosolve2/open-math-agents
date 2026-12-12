import OMAReductions.R_arxiv_1810_01210_R1
import Mathlib

/-!
# Decoding a square along an arithmetic progression

Credit: @tyagishubham177
Source: https://arxiv.org/abs/1810.01210, Conjecture 1

For a uniform substitution it suffices to recognize a single input
letter from any full sampled block, to exclude short squares and to
synchronize long ones. A square whose displacement is p block lengths
contains at least p-1 complete blocks in its first half. If p is at
least five, reading them contradicts the ternary repetition threshold.
-/

namespace OMA.R_arxiv_1810_01210_R1_H2_R2

open Finset OMA.S_arxiv_1810_01210

/-- Decode aligned progressions. The input avoids all periods p on
factors longer than 7p/4. A full comparison is expressed by testing
the offsets in a single residue class within a source block. -/
def H1 : Prop :=
  ∀ (k L : ℕ) (u : ℕ → Fin 3) (x : ℕ → Fin (k+2)), 0 < L →
    (∀ b p : ℕ, 0 < p → ¬ ∀ j : ℕ, 4*j ≤ 3*p → u (b+j) = u (b+p+j)) →
    (∀ (b c d i : ℕ), d ∈ Icc 1 k → i ≤ b*L →
      (∀ r j : ℕ, r < L → b*L+r = i+j*d → x (b*L+r) = x (c*L+r)) →
      u b = u c) →
    (∀ d ∈ Icc 1 k, ∀ i t : ℕ, 0 < t →
      (∀ j ∈ range t, x (i+j*d) = x (i+(j+t)*d)) → 5*L ≤ t*d ∧ L ∣ t*d) →
    ∀ n : ℕ, IsKThue k n x

/-- Substitution certificates beyond the published range. Test short
factors, then compare each full sampled block to a suffix followed by
a prefix at every nonzero displacement modulo L. -/
def H2 : Prop :=
  ∀ k : ℕ, 9 ≤ k → k ≤ 17 →
    ∃ (L : ℕ) (u : ℕ → Fin 3) (W : Fin 3 → ℕ → Fin (k+2)), 0 < L ∧
    (∀ b p : ℕ, 0 < p → ¬ ∀ j : ℕ, 4*j ≤ 3*p → u (b+j) = u (b+p+j)) ∧
    let x := fun i : ℕ => W (u (i/L)) (i%L)
    (∀ (b c d i : ℕ), d ∈ Icc 1 k → i ≤ b*L →
      (∀ r j : ℕ, r < L → b*L+r = i+j*d → x (b*L+r) = x (c*L+r)) →
      u b = u c) ∧
    (∀ d ∈ Icc 1 k, ∀ i t : ℕ, 0 < t →
      (∀ j ∈ range t, x (i+j*d) = x (i+(j+t)*d)) → 5*L ≤ t*d ∧ L ∣ t*d)

/-- The range covered by the original morphisms. -/
def H3 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 8 → ∀ n : ℕ, k+2 < n →
    ∃ x : ℕ → Fin (k+2), IsKThue k n x

/-- Remaining step limits. -/
def H4 : Prop :=
  ∀ k : ℕ, 18 ≤ k → ∀ n : ℕ, k+2 < n →
    ∃ x : ℕ → Fin (k+2), IsKThue k n x

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1810_01210_R1.H2 := by
  intro decode certificates published tailCases k hk n hn
  by_cases lo : k ≤ 8
  · exact published k hk lo n hn
  by_cases hi : 18 ≤ k
  · exact tailCases k hi n hn
  obtain ⟨L, u, W, hL, free, rest⟩ := certificates k (by omega) (by omega)
  let x := fun i : ℕ => W (u (i/L)) (i%L)
  exact ⟨x, decode k L u x hL free rest.1 rest.2 n⟩

end OMA.R_arxiv_1810_01210_R1_H2_R2
