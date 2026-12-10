import Mathlib

/-!
# Binary matroids in which all triples of a ground set are independent
Source: https://mathoverflow.net/questions/26294
The asker wants, for a family B of subsets of a finite set A, the minimum rank of a binary
(or graphic) matroid in which every member of B is independent, and asks for a characterization
and min-max formulas. A binary matroid of rank r on the ground set Fin n is a map
f : Fin n -> (Fin r -> ZMod 2) (a representation over GF(2)); a set S is independent iff the
vectors f i, i in S, are linearly independent.
For the family B of all 3-element subsets (n >= 3) we give the exact answer: such a binary
matroid of rank r exists if and only if 2 * n <= 2 ^ r, i.e. the minimum rank is
ceil(log2 n) + 1.
-/

namespace OMA.S_mo_26294

theorem main : ∀ (n r : ℕ), 3 ≤ n →
    ((∃ f : Fin n → (Fin r → ZMod 2),
        ∀ S : Finset (Fin n), S.card = 3 → LinearIndependent (ZMod 2) (fun i : S => f i)) ↔
      2 * n ≤ 2 ^ r) := by
  sorry

end OMA.S_mo_26294
