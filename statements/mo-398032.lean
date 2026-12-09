import Mathlib

/-!
# A representation of a partial order by a slowly changing sequence of linear orders
Source: https://mathoverflow.net/questions/398032

The main conjecture asks whether each finite partial order and each prescribed
linear extension have a cyclic sequence of linear extensions with the required
intersection and with at most two swaps of each pair. The answer is negative.
The 16 subsets of a four-element set, ordered by inclusion, give a counterexample
when the prescribed linear extension is increasing order of their binary codes.

The labels are zero-based. A permutation gives the ranks in a linear order.
A step reverses the orientation of exactly one pair, which for linear orders
is equivalent to the symmetric difference of size two in the question.
The finite sequence is represented by its ranks at times from zero through
the final time T, with both endpoints equal to the prescribed natural order.

Firman, Kindermann, Klemz, Ravsky, Wolff, and Zink give this counterexample
by computation in Proposition 6 of DOI 10.7155/jgaa.v29i1.3053.
Here the obstruction follows from convexity of the times a pair is inverted.
The conjecture with a larger swap bound is outside the scope of the theorem.
-/

namespace OMA.S_mo_398032

def bitSubset (i j : Fin 16) : Prop := i.val ||| j.val = j.val

def reversed (orders : ℕ → Equiv.Perm (Fin 16)) (t : ℕ) (i j : Fin 16) : Prop :=
  orders t j < orders t i

def flipped (orders : ℕ → Equiv.Perm (Fin 16)) (t : ℕ) (i j : Fin 16) : Prop :=
  ¬ (reversed orders t i j ↔ reversed orders (t + 1) i j)

noncomputable def swapCount (orders : ℕ → Equiv.Perm (Fin 16)) (T : ℕ) (i j : Fin 16) : ℕ := by
  classical
  exact ((Finset.range T).filter (fun t ↦ flipped orders t i j)).card

theorem main :
    (∀ i, bitSubset i i) ∧
    (∀ i j, bitSubset i j → bitSubset j i → i = j) ∧
    (∀ i j k, bitSubset i j → bitSubset j k → bitSubset i k) ∧
    (∀ i j, bitSubset i j → i ≤ j) ∧
    ¬ (∃ (T : ℕ) (orders : ℕ → Equiv.Perm (Fin 16)),
      0 < T ∧ orders 0 = 1 ∧ orders T = 1 ∧
      (∀ t < T, ∃ i j : Fin 16, i < j ∧
        ∀ u v : Fin 16, u < v → (flipped orders t u v ↔ u = i ∧ v = j)) ∧
      (∀ i j : Fin 16, i < j → swapCount orders T i j ≤ 2) ∧
      (∀ i j : Fin 16, bitSubset i j ↔ ∀ t ≤ T, orders t i ≤ orders t j)) := by
  sorry

end OMA.S_mo_398032
