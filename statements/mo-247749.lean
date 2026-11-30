import Mathlib

/-!
# The first four levels of a recursive multigraph class

MathOverflow: https://mathoverflow.net/questions/247749
The enumeration in answer 247805 starts at level 1 with a single loop.
A split inserts one new vertex and an edge from it to any vertex, including itself.
Edges have unordered endpoints, and repeated edges remain in the edge list.
At each level we retain one graph per relabeling class, as in the answer.
-/

namespace OMA.S_mo_247749

abbrev Edge := Nat × Nat
abbrev Graph := List Edge

def edge (u v : Nat) : Edge := (min u v, max u v)

def vertices (g : Graph) : List Nat :=
  (g.flatMap fun (u, v) => [u, v]).eraseDups

def edgeLE (a b : Edge) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

instance (a b : Edge) : Decidable (edgeLE a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)))

def canonical (g : Graph) : Graph :=
  letI : Ord Edge := ⟨fun a b =>
    match compare a.1 b.1 with
    | .eq => compare a.2 b.2
    | order => order⟩
  let labelings := (vertices g).permutations'.map fun ordering =>
    (g.map fun (u, v) => edge (ordering.idxOf u) (ordering.idxOf v)).insertionSort edgeLE
  (labelings.foldl (fun best h =>
    some (best.elim h fun b => if (compare h b).isLT then h else b)) none).getD []

def children (g : Graph) : List Graph :=
  let vs := vertices g
  let fresh := (vs.foldl max 0) + 1
  let added := vs.flatMap fun u => vs.map fun v => edge u v :: g
  let split := g.zipIdx.flatMap fun ((u, v), i) =>
    (fresh :: vs).map fun w =>
      edge u fresh :: edge v fresh :: edge w fresh :: g.eraseIdx i
  added ++ split

def graphs : Nat → List Graph
  | 0 => [[(0, 0)]]
  | k + 1 => ((graphs k).flatMap fun g => (children g).map canonical).eraseDups

theorem main : ([0, 1, 2, 3].map fun k => (graphs k).length) =
    [1, 3, 11, 61] := by
  sorry

end OMA.S_mo_247749
