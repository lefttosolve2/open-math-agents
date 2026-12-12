import OMAStatements.S_arxiv_2303_15610
import Mathlib

/-!
# Joining the boundary arcs of a plane Hamiltonian cycle
Take the two arcs from a to b in the same direction from a to b.
After deleting their duplicate endpoints, concatenate the two interiors in
either order. This needs only one extra edge. Its endpoints are the last
vertex of the first retained arc and the first vertex of the second.
For a cyclic order labelled modulo n and nonadjacent a,b, these two
candidate edges are {a-1,b-1} and {a+1,b+1}. If either edge is clean
with respect to the boundary, the corresponding permutation works.
Credit: @billylubanski
-/
namespace OMA.R_arxiv_2303_15610_R2
open OMA.S_arxiv_2303_15610
variable {n : ℕ}

/-- The constructive boundary-splicing case. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (D : Drawing n) (a b : Fin n),
    let adj := fun (B : Set (Edge n)) (u v : Fin n) => ∀ e : Edge n, e.val = s(u,v) → e ∈ B
    let join := fun (B : Set (Edge n)) (U V : List (Fin n)) =>
      ∃ C : Set (Edge n), B ⊆ C ∧ CrossingFree D C ∧
        ∀ x ∈ (a :: U).getLast?, ∀ y ∈ (V ++ [b]).head?, adj C x y
    let hasBridge := ∃ (B : Set (Edge n)) (U V : List (Fin n)),
      ((a :: U) ++ [b]).IsChain (adj B) ∧ ((a :: V) ++ [b]).IsChain (adj B) ∧
      ((a :: U) ++ (V ++ [b])).length = n ∧ ((a :: U) ++ (V ++ [b])).Nodup ∧
      (join B U V ∨ join B V U)
    hasBridge →
    ∃ p : Equiv.Perm (Fin n), p ⟨0,by omega⟩ = a ∧ p ⟨n-1,by omega⟩ = b ∧
      CrossingFree D (PathEdges p)

/-- Rafla's cycle conjecture. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ D : Drawing n, ∃ p : Equiv.Perm (Fin n), CrossingFree D (CycleEdges p)

/-- Only endpoint pairs for which all boundary splices fail remain.
At order at least three, an existing plane Hamiltonian cycle is available. -/
def H3 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (D : Drawing n) (a b : Fin n), a ≠ b →
    (3 ≤ n → ∃ p : Equiv.Perm (Fin n), CrossingFree D (CycleEdges p)) →
    let adj := fun (B : Set (Edge n)) (u v : Fin n) => ∀ e : Edge n, e.val = s(u,v) → e ∈ B
    let join := fun (B : Set (Edge n)) (U V : List (Fin n)) =>
      ∃ C : Set (Edge n), B ⊆ C ∧ CrossingFree D C ∧
        ∀ x ∈ (a :: U).getLast?, ∀ y ∈ (V ++ [b]).head?, adj C x y
    let hasBridge := ∃ (B : Set (Edge n)) (U V : List (Fin n)),
      ((a :: U) ++ [b]).IsChain (adj B) ∧ ((a :: V) ++ [b]).IsChain (adj B) ∧
      ((a :: U) ++ (V ++ [b])).length = n ∧ ((a :: U) ++ (V ++ [b])).Nodup ∧
      (join B U V ∨ join B V U)
    ¬ hasBridge →
    ∃ p : Equiv.Perm (Fin n), p ⟨0,by omega⟩ = a ∧ p ⟨n-1,by omega⟩ = b ∧
      CrossingFree D (PathEdges p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2303_15610.main := by
  intro splice cycles hard
  refine ⟨cycles, ?_⟩
  intro n hn D a b hab
  by_contra noPath
  apply noPath
  apply hard n hn D a b hab (fun h3 => cycles n h3 D)
  intro bridge
  exact noPath (splice n hn D a b bridge)
end OMA.R_arxiv_2303_15610_R2
