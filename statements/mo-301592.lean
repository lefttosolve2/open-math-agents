import Mathlib

/-!
# Puzzle in 3D grid with black and white boxes, related to shelling

Source: https://mathoverflow.net/questions/301592
Credit: @zarnab222-dev

The source defines, for a set B of black boxes in the n x n x n grid, an Eulerian ordering
b_1, ..., b_(rn^2) of B: for all i > 1 and all j < i there is k < i such that b_i and b_k are in a
same line l, and if b_i and b_j are in a same slice s, then l is contained in s. It shows an example
with (r, n) = (3, 4), given by pictures of four parallel slices, and states: The above example with
(r,n) = (3,4) has an Eulerian ordering. This states that assertion for the pictured example.
Conventions: a box is (k, i, j) with slice index k (the k-th picture), row i and column j, all from
0; `pic34` transcribes the pictures with 1 for a black box. Two distinct boxes are in a same line
when they agree in exactly two coordinates; a slice fixes one coordinate, and the line through b_i
and b_k lies in the slice fixing coordinate c exactly when b_k agrees with b_i in c. An ordering of
B is a list that is a permutation of the list of black boxes.
-/

namespace OMA.S_mo_301592

/-- The four slices of the example with (r, n) = (3, 4), 1 = black, 0 = white. -/
def pic34 : List (List (List ℕ)) :=
  [[[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]],
   [[1, 1, 1, 0], [0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1]],
   [[1, 1, 0, 1], [1, 1, 1, 0], [0, 1, 1, 1], [1, 0, 1, 1]],
   [[1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0], [0, 1, 1, 1]]]

/-- The black boxes `(k, i, j)` of an `n x n x n` picture. -/
def blacks (p : List (List (List ℕ))) (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap (fun k => (List.range n).flatMap (fun i =>
    ((List.range n).filter (fun j => ((p.getD k []).getD i []).getD j 0 = 1)).map
      (fun j => (k, i, j))))

/-- Two boxes lie in a same line: they agree in exactly two coordinates. -/
def sameLine (a b : ℕ × ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 ≠ b.2.2) ∨ (a.1 = b.1 ∧ a.2.1 ≠ b.2.1 ∧ a.2.2 = b.2.2) ∨
    (a.1 ≠ b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 = b.2.2)

/-- The line through `bi` and `bk` lies in every slice containing both `bi` and `bj`. -/
def lineInSlices (bi bk bj : ℕ × ℕ × ℕ) : Prop :=
  (bi.1 = bj.1 → bk.1 = bi.1) ∧ (bi.2.1 = bj.2.1 → bk.2.1 = bi.2.1) ∧
    (bi.2.2 = bj.2.2 → bk.2.2 = bi.2.2)

/-- The Eulerian condition on a list of boxes (positions counted from 0). -/
def Eulerian (l : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ i ∈ Finset.range l.length, 0 < i → ∀ j ∈ Finset.range i, ∃ k ∈ Finset.range i,
    sameLine (l.getD i (0, 0, 0)) (l.getD k (0, 0, 0)) ∧
      lineInSlices (l.getD i (0, 0, 0)) (l.getD k (0, 0, 0)) (l.getD j (0, 0, 0))

instance (a b : ℕ × ℕ × ℕ) : Decidable (sameLine a b) := by
  unfold sameLine
  infer_instance

instance (a b c : ℕ × ℕ × ℕ) : Decidable (lineInSlices a b c) := by
  unfold lineInSlices
  infer_instance

instance (l : List (ℕ × ℕ × ℕ)) : Decidable (Eulerian l) := by
  unfold Eulerian
  infer_instance

theorem main : ∃ l : List (ℕ × ℕ × ℕ), l.Perm (blacks pic34 4) ∧ Eulerian l := by
  sorry

end OMA.S_mo_301592
