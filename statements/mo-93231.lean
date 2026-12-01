import Mathlib

/-!
The concrete nine-planet puzzle in https://mathoverflow.net/questions/93231.
Consecutive letters use horizontal or vertical neighbors. Cells can be reused,
as in the original post's formulation using graph homomorphisms.
This formalizes the first paragraph as the conjecture that the reported 4 by 8
layout has minimum area 32. The post calls 4 by 8 the best answer given, rather
than proving optimality. Its broader labeled-homomorphism complexity question
and the later comment about (3,11) as another maximally impossible grid are not
encoded here.
-/

namespace OMA.S_mo_93231

def planetNames : List (List Char) :=
  [ ['m', 'e', 'r', 'c', 'u', 'r', 'y'], ['v', 'e', 'n', 'u', 's'],
    ['e', 'a', 'r', 't', 'h'], ['m', 'a', 'r', 's'],
    ['j', 'u', 'p', 'i', 't', 'e', 'r'], ['s', 'a', 't', 'u', 'r', 'n'],
    ['u', 'r', 'a', 'n', 'u', 's'], ['n', 'e', 'p', 't', 'u', 'n', 'e'],
    ['p', 'l', 'u', 't', 'o'] ]

def adjacent {m n : Nat} (a b : Fin m × Fin n) : Prop :=
  Int.natAbs ((a.1.val : Int) - b.1.val) +
    Int.natAbs ((a.2.val : Int) - b.2.val) = 1

def fits (m n : Nat) : Prop :=
  ∃ label : Fin m × Fin n → Char, ∀ word ∈ planetNames,
    ∃ walk : Fin word.length → Fin m × Fin n,
      (∀ i, label (walk i) = word.get i) ∧
      (∀ i j : Fin word.length, j.val = i.val + 1 → adjacent (walk i) (walk j))

theorem main :
    fits 4 8 ∧ ∀ m n : Nat, 0 < m → 0 < n → fits m n → 32 ≤ m * n := by
  sorry

end OMA.S_mo_93231
