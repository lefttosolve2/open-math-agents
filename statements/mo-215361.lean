import Mathlib

/-!
# Existence of a block design

Source: https://mathoverflow.net/questions/215361/existence-of-a-block-design
Credit: @YoInaOwO

Xi Wu asks whether a linear-size universe supports the specified ordered family
of blocks. We use the source's general definition with k chunks and specialize
it to two chunks in `main`. An order-preserving assignment of predecessors to
chunks gives consecutive chunks. A chunk outside the image is empty, as allowed
in the question. The threshold is real so that β times the block size is exact.

We interpret the forbidden fraction as strictly positive. At β = 0 both
forbidden subsets could be empty and the question would be trivial.
-/

namespace OMA.S_mo_215361

/-- An ordered family of `m` blocks of size `n` with `k` consecutive predecessor
chunks. Each chunk avoids its own forbidden subset of the incoming block. -/
def HasChunkDesign (d m n k : ℕ) (a : ℝ) : Prop :=
  ∃ blocks : Fin m → Finset (Fin d),
    (∀ t, (blocks t).card = n) ∧
    ∀ t : Fin m, ∃ (forbidden : Fin k → Finset (Fin d)) (chunk : Fin t.val → Fin k),
      Monotone chunk ∧
      (∀ c, forbidden c ⊆ blocks t ∧ a ≤ (forbidden c).card) ∧
      (∀ c c', c ≠ c' → Disjoint (forbidden c) (forbidden c')) ∧
      ∀ j : Fin t.val, Disjoint (blocks ⟨j.val, j.isLt.trans t.isLt⟩) (forbidden (chunk j))

theorem main :
    ∃ β C : ℝ, 0 < β ∧ β < 1 ∧ 0 < C ∧ ∃ L : ℕ, ∀ ℓ : ℕ, L ≤ ℓ →
      ∃ d : ℕ, (d : ℝ) ≤ C * ℓ ∧ HasChunkDesign d (ℓ ^ 2) ℓ 2 (β * ℓ) := by
  sorry

end OMA.S_mo_215361
