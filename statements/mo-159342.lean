import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Counting edge totals and symmetry classes in two-colored rectangular grids
Source: https://mathoverflow.net/questions/159342
Credit: @siddsg7

A, B, C count vertices along the coordinate axes. A coloring is determined
by its k1 red vertices. There are k2 = ABC - k1 blue vertices. The colors
are distinguished. The graph has unit lattice edges without wraparound.
We store both directions of each edge, so half the number of arcs is the
edge count and the red-to-blue arcs count unlike edges exactly once.

We count the distinct attainable pairs (like edges, unlike edges) by the
support of an explicit polynomial computed from subsets of directed edges.
We also count colorings up to all rigid symmetries of the grid, allowing
both rotations and reflections. We use the induced permutations preserving
all squared Euclidean distances. The orbit formula uses Burnside's lemma,
as suggested in a comment on the source question.
-/

namespace OMA.S_mo_159342
open scoped Classical
open Equiv Finset Polynomial

abbrev Box (A B C : ℕ) := Fin A × Fin B × Fin C

def distSq {A B C : ℕ} (u v : Box A B C) : ℤ :=
  ((u.1.val : ℤ) - v.1.val)^2 + ((u.2.1.val : ℤ) - v.2.1.val)^2 +
  ((u.2.2.val : ℤ) - v.2.2.val)^2

def arcs (A B C : ℕ) : Finset (Box A B C × Box A B C) :=
  univ.filter fun e => distSq e.1 e.2 = 1

def symmetries (A B C : ℕ) : Subgroup (Perm (Box A B C)) where
  carrier := {g | ∀ x y, distSq (g x) (g y) = distSq x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro g h hg hh x y
    exact (hg (h x) (h y)).trans (hh x y)
  inv_mem' := by
    intro g hg x y
    simpa using (hg (g⁻¹ x) (g⁻¹ y)).symm

variable {V : Type} [Fintype V] [DecidableEq V]

def cut (E : Finset (V × V)) (S : Finset V) : Finset (V × V) :=
  E.filter fun e => e.1 ∈ S ∧ e.2 ∉ S

def totals (E : Finset (V × V)) (k : ℕ) : Finset (ℕ × ℕ) :=
  (univ.powersetCard k).image fun S : Finset V =>
    (E.card / 2 - (cut E S).card, (cut E S).card)

noncomputable def completions (T : Finset (V × V)) (k : ℕ) : ℕ :=
  let R := T.image Prod.fst
  let B := T.image Prod.snd
  if Disjoint R B ∧ R.card ≤ k then
    (Fintype.card V - (R ∪ B).card).choose (k - R.card)
  else 0

noncomputable def distribution (E : Finset (V × V)) (k : ℕ) : Polynomial ℤ :=
  ∑ T ∈ E.powerset, (completions T k) • (X - 1 : Polynomial ℤ)^T.card

noncomputable def orbitFormula (A B C k : ℕ) : ℕ :=
  let G := symmetries A B C
  let _ := Fintype.ofFinite G
  (∑ g : G, Nat.card (MulAction.fixedBy (Set.powersetCard (Box A B C) k) g)) / Nat.card G

def Claim : Prop :=
  ∀ A B C k1 k2 : ℕ, 0 < A → 0 < B → 0 < C → k1 + k2 = A * B * C →
    (totals (arcs A B C) k1).card = (distribution (arcs A B C) k1).support.card ∧
    Nat.card (Quotient (MulAction.orbitRel (symmetries A B C)
      (Set.powersetCard (Box A B C) k1))) = orbitFormula A B C k1

theorem main : Claim := by
  sorry

end OMA.S_mo_159342
