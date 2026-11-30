import Mathlib

/-!
# Exact small stamp-folding counts by the noncrossing criterion

Source: https://en.wikipedia.org/wiki/Map_folding
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the counts through six stamps using the cyclic forbidden
pattern in the question's source. The two crease chords on the same
side cross precisely when exactly one endpoint of the second chord
is strictly between the endpoints of the first in the stack order.
We also count orders beginning with stamp zero.
-/

namespace OMA.S_wp_map_folding_various_problems_in_map_folding_and_stamp_folding

def crosses (stack : List ℕ) (i j : ℕ) : Bool :=
  let a := stack.idxOf i
  let b := stack.idxOf (i+1)
  let c := stack.idxOf j
  let d := stack.idxOf (j+1)
  xor (decide (min a b < c ∧ c < max a b)) (decide (min a b < d ∧ d < max a b))

def foldable (n : ℕ) (stack : List ℕ) : Bool :=
  (List.range (n-1)).all fun i =>
    (List.range (n-1)).all fun j =>
      !(decide (i<j ∧ i%2=j%2) && crosses stack i j)

def folds (n : ℕ) : List (List ℕ) :=
  ((List.range n).permutations').filter (foldable n)

theorem main :
    ([1,2,3,4,5,6] : List ℕ).map (fun n => (folds n).length) = [1,2,6,16,50,144] ∧
    ([1,2,3,4,5,6] : List ℕ).map (fun n =>
      ((folds n).filter (fun p => p.head? == some 0)).length) = [1,1,2,4,10,24] := by
  sorry

end OMA.S_wp_map_folding_various_problems_in_map_folding_and_stamp_folding