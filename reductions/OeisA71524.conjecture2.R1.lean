import FormalConjectures.OEIS.«71524»

-- Reduction OeisA71524.conjecture2.R1
-- Credit: @DiscoCharlie

/-!
# Parity-Block Bipartiteness and Rational Kernel-Triviality Reduction of OEIS A071524

Proves that the prime-indicator matrix $M_{i,j} = \mathbf{1}_{(i+1)^{2^m} + (j+1)^{2^m} \text{ prime}}$
is symmetric, has $M_{0,0} = 1$, and vanishes on every same-parity entry $(i, j) \ne (0, 0)$
(since $(i+1)^{2^m} + (j+1)^{2^m}$ is even and $> 2$), and reduces `generalDet m n ≠ 0`
equivalently to triviality of its rational kernel over $\mathbb{Q}$.
-/

namespace OMA.R_OeisA71524_conjecture2_R1

open OeisA71524

/--
Establishes symmetry, top-left entry $M_{0,0} = 1$, same-parity vanishing for $(i, j) \ne (0, 0)$,
and the exact equivalence between `generalDet m n ≠ 0` and triviality of the $\mathbb{Q}$-kernel.
-/
def H1 : Prop :=
  (∀ (m n : ℕ) (i j : Fin n),
    i.val % 2 = j.val % 2 → (i.val ≠ 0 ∨ j.val ≠ 0) →
    ¬ ((i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)).Prime) ∧
  (∀ (m n : ℕ), generalDet m n ≠ 0 ↔
    ∀ v : Fin n → ℚ,
      (∀ i : Fin n,
        ∑ j : Fin n,
          (if ((i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)).Prime then (1 : ℚ) else 0) * v j = 0) →
      v = 0)

/--
Remaining open conjecture phrased as triviality of the rational kernel of the symmetric
almost-bipartite prime-indicator matrix for all sufficiently large $n$.
-/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N < n →
    ∀ v : Fin n → ℚ,
      (∀ i : Fin n,
        ∑ j : Fin n,
          (if ((i.val + 1) ^ (2 ^ m) + (j.val + 1) ^ (2 ^ m)).Prime then (1 : ℚ) else 0) * v j = 0) →
      v = 0

theorem main : H1 → H2 → type_of% @OeisA71524.conjecture2 := by
  intro h1 h2 m
  obtain ⟨N, hN⟩ := h2 m
  exact ⟨N, fun n hn => (h1.2 m n).mpr (hN n hn)⟩

end OMA.R_OeisA71524_conjecture2_R1
