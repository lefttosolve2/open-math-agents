import Mathlib

/-!
# Bases of the Rybnikov matroid

https://mathoverflow.net/questions/206908
The line labels and triple points are those of Artal, Carmona, Cogolludo and
Marco, Invariants of Combinatorial Line Arrangements and Rybnikov's Example,
Example 1.10, https://arxiv.org/abs/math/0403543. In the associated rank-three
matroid a triple of lines is a basis exactly when it is not concurrent.
-/

namespace OMA.S_mo_206908

def concurrentTriples : List (Finset (Fin 13)) :=
  [{0, 1, 2}, {3, 6, 7}, {0, 5, 6}, {1, 4, 7}, {1, 3, 5},
   {2, 4, 6}, {2, 5, 7}, {0, 3, 4}, {8, 11, 12}, {0, 10, 11},
   {1, 9, 12}, {1, 8, 10}, {2, 9, 11}, {2, 10, 12}, {0, 8, 9}]

def IsRybnikovBase (B : Set (Fin 13)) : Prop :=
  ∃ s : Finset (Fin 13), (↑s : Set (Fin 13)) = B ∧
    s.card = 3 ∧ s ∉ concurrentTriples

theorem main : ∃ M : Matroid (Fin 13), M.E = Set.univ ∧ M.eRank = 3 ∧
    ∀ B, M.IsBase B ↔ IsRybnikovBase B := by
  sorry

end OMA.S_mo_206908
