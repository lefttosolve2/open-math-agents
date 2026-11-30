import Mathlib

/-!
# A combinatorial contraction of a simplex over 𝔽₂

MathOverflow 454394, the simplex-homology question in part (ii).
https://mathoverflow.net/questions/454394

In a simplex every subset of the vertex set is a face. Chains are indexed by
face cardinality, with cardinality zero giving the augmentation. The boundary
coefficient at a face is the sum over its one-vertex extensions.
-/

open scoped BigOperators

namespace OMA.S_mo_454394

def boundary {V : Type*} [Fintype V] [DecidableEq V]
    (c : Finset V → ZMod 2) (s : Finset V) : ZMod 2 :=
  ∑ x ∈ Finset.univ.filter (fun x => x ∉ s), c (insert x s)

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (n : ℕ)
      (c : Finset V → ZMod 2),
      (∀ s, s.card ≠ n → c s = 0) →
      (∀ s, boundary c s = 0) →
      ∃ b : Finset V → ZMod 2,
        (∀ s, s.card ≠ n + 1 → b s = 0) ∧ ∀ s, boundary b s = c s := by
  sorry

end OMA.S_mo_454394
