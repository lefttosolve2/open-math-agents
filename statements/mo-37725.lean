import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Source: https://mathoverflow.net/questions/37725

An ordered simple triangulation is specified by its lists of forward neighbors.
Store a polygon by its undirected edges, each in its lower endpoint's row.
At vertex i, earlier decisions determine how many further edges are needed
to make its degree two. Number the subsets of that size in a fixed order.
Draw one independent uniform slot per vertex, reject unused slots and check
connectivity at the end. Any ordering of the subsets works, e.g. lexicographic
order on the empty set, singletons, or pairs. A trial only needs these small
subsets and one graph search. All accepted polygons have the same probability.
Multiplying the acceptance fraction by the product of the slot counts gives
an unbiased Monte Carlo count. The running time for relative precision depends
on the acceptance probability, which may be small.
-/
namespace OMA.S_mo_37725
open Finset

abbrev Rows (n : ℕ) := Fin n → Finset (Fin n)
def before {n} (r : Rows n) (i : Fin n) : ℕ :=
  (univ.filter (fun j => j < i ∧ i ∈ r j)).card

def Cycle {n} (g r : Rows n) : Prop :=
  (∀ i, r i ⊆ g i ∧ before r i + (r i).card = 2) ∧
  ∀ i j, Relation.ReflTransGen (fun u v => v ∈ r u ∨ u ∈ r v) i j

def slots (d : ℕ) := max 1 (max d (d.choose 2))
abbrev Word {n} (g : Rows n) := (i : Fin n) → Fin (slots (g i).card)

noncomputable def unrank {n} (s : Finset (Fin n)) (k j : ℕ) : Finset (Fin n) :=
  let t := s.powersetCard k
  if h : j < t.card then (t.equivFin.symm ⟨j,h⟩).val else ∅

noncomputable def scan {n} (g : Rows n) (w : Word g) : ℕ → Rows n
  | 0 => fun _ => ∅
  | t+1 =>
    let r := scan g w t
    fun i => if i.val = t then unrank (g i) (2-before r i) (w i).val else r i

def Accept {n} (g : Rows n) (w : Word g) : Prop :=
  let r := scan g w n
  Cycle g r ∧ ∀ i, (w i).val < ((g i).powersetCard (2-before r i)).card

theorem main : ∀ {n : ℕ}, 3 ≤ n → ∀ (g : Rows n), (∀ i j, j ∈ g i → i < j) →
    (∀ r : Rows n, Cycle g r → ∃! w : Word g, Accept g w ∧ scan g w n = r) ∧
    ((@Finset.filter _ (Accept g) (fun _ => Classical.propDecidable _) univ).card =
      (@Finset.filter _ (Cycle g) (fun _ => Classical.propDecidable _) univ).card) ∧
    Fintype.card (Word g) = ∏ i, slots (g i).card := by
  sorry
end OMA.S_mo_37725
