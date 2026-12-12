import OMAReductions.R_arxiv_2001_06995_R1
import Mathlib

/-!
# Strong Novák conjecture, prime orders via unsigned Heffter triples

Credit: @tyagishubham177
Source: https://arxiv.org/abs/2001.06995, Conjecture 4

Each block orbit has three distinct differences modulo sign. Sorting
them gives a < b < c with c = min (a+b) (v-a-b). Up to translation,
the block is either {0,a,a+b} or its negative. A packing in the pairs
{x,-x} therefore works for all independent choices of orientation.
-/

namespace OMA.R_arxiv_2001_06995_R1_H1_R2

open Finset OMA.S_arxiv_2001_06995
open scoped Classical

/-- Lift simultaneous placements for the unsigned shapes, reversing
the shift independently at every reflected block. -/
def H1 : Prop :=
  ∀ (v n : ℕ) (blocks : Finset (Finset (ZMod v))),
    IsCyclicSteinerTripleSystem blocks →
    ∀ A B : Fin n → Finset (ZMod v), (∀ i, B i ∈ blocks) →
    (∀ C ∈ blocks, ∃! i, ∃ u, translate u (B i) = C) →
    (∀ i, B i = A i ∨ ∀ x ∈ B i, -x ∈ A i) →
    (∃ t : Fin n → ZMod v, ∀ i j, ∀ x ∈ translate (t i) (A i),
      ∀ y ∈ translate (t j) (A j), (x = y → i = j) ∧ x ≠ -y) →
    ∃ reps : Finset (Finset (ZMod v)), IsSymmetricRepresentativeFamily blocks reps

/-- Extract the disjoint unsigned differences and one oriented
representative per translation orbit. -/
def H2 : Prop :=
  ∀ v : ℕ, 13 ≤ v → v % 6 = 1 → v.Prime →
    ∀ blocks : Finset (Finset (ZMod v)), IsCyclicSteinerTripleSystem blocks →
    ∃ a b c : Fin (v/6) → ℕ,
    ((∀ i, 0 < a i ∧ a i < b i ∧ b i < c i ∧ c i ≤ v/2 ∧
      c i = min (a i + b i) (v - (a i + b i))) ∧
      (∀ i j, i ≠ j → Disjoint ({a i, b i, c i} : Finset ℕ) {a j, b j, c j})) ∧
    let A := fun i => ({(0 : ZMod v), (a i : ZMod v), (a i : ZMod v) + (b i : ZMod v)} : Finset (ZMod v))
    ∃ B : Fin (v/6) → Finset (ZMod v), (∀ i, B i ∈ blocks) ∧
      (∀ C ∈ blocks, ∃! i, ∃ u, translate u (B i) = C) ∧
      (∀ i, B i = A i ∨ ∀ x ∈ B i, -x ∈ A i)

/-- Finite exact cover instances. -/
def H3 : Prop :=
  ∀ v : ℕ, 13 ≤ v → v ≤ 73 → v % 6 = 1 → v.Prime →
    ∀ a b c : Fin (v/6) → ℕ,
    ((∀ i, 0 < a i ∧ a i < b i ∧ b i < c i ∧ c i ≤ v/2 ∧
      c i = min (a i + b i) (v - (a i + b i))) ∧
      (∀ i j, i ≠ j → Disjoint ({a i, b i, c i} : Finset ℕ) {a j, b j, c j})) →
    let A := fun i => ({(0 : ZMod v), (a i : ZMod v), (a i : ZMod v) + (b i : ZMod v)} : Finset (ZMod v))
    ∃ t : Fin (v/6) → ZMod v, ∀ i j, ∀ x ∈ translate (t i) (A i),
      ∀ y ∈ translate (t j) (A j), (x = y → i = j) ∧ x ≠ -y

/-- Large unsigned instances. There is no given Steiner system or
orientation in this problem. -/
def H4 : Prop :=
  ∀ v : ℕ, 73 < v → v % 6 = 1 → v.Prime →
    ∀ a b c : Fin (v/6) → ℕ,
    ((∀ i, 0 < a i ∧ a i < b i ∧ b i < c i ∧ c i ≤ v/2 ∧
      c i = min (a i + b i) (v - (a i + b i))) ∧
      (∀ i j, i ≠ j → Disjoint ({a i, b i, c i} : Finset ℕ) {a j, b j, c j})) →
    let A := fun i => ({(0 : ZMod v), (a i : ZMod v), (a i : ZMod v) + (b i : ZMod v)} : Finset (ZMod v))
    ∃ t : Fin (v/6) → ZMod v, ∀ i j, ∀ x ∈ translate (t i) (A i),
      ∀ y ∈ translate (t j) (A j), (x = y → i = j) ∧ x ≠ -y

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2001_06995_R1.H1 := by
  intro liftPack extractData small large v hv hmod hp blocks hs
  obtain ⟨a, b, c, hd, rest⟩ := extractData v hv hmod hp blocks hs
  obtain ⟨B, mem, uniq, orient⟩ := rest
  refine liftPack v (v/6) blocks hs
    (fun i => {(0 : ZMod v), (a i : ZMod v), (a i : ZMod v) + (b i : ZMod v)})
    B mem uniq orient ?_
  by_cases h : v ≤ 73
  · exact small v hv h hmod hp a b c hd
  · exact large v (lt_of_not_ge h) hmod hp a b c hd

end OMA.R_arxiv_2001_06995_R1_H1_R2
