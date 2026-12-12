import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset

/-!
# Counting and recognizing region–halfplane incidence graphs
Source: https://mathoverflow.net/questions/311641
Credit: @siddsg7

Write a line as ax + by + c = 0, with the positive side selected. The
genericity tests exclude constant forms, parallel pairs and concurrent
triples. Regions are nonempty strict sign cells. Each cell is convex,
so it is a single region. A graph with the two sides distinguished is
specified by its columns, up to column order and row permutation.
Duplicate columns cannot represent different regions.

The formula for I(n) enumerates finite Boolean tables indexed by sets
of at most three rows with a choice of signs on them. Keep tables
passing real feasibility, decode, and count distinct row orbits.
For each entry the feasibility test involves a point in the plane and
at most three strict linear inequalities. Quantifier elimination of
these two coordinates has fixed size independent of n.

For recognition, start with the empty row prefix, extend each present
prefix by either bit, and check presence against the small tests.
There are at most two candidates per input column per step, since the
tests depend only on the extended prefix. Thus the criterion gives a
polynomial-size reduction to existential real feasibility in the line
coefficients. A sample of the solution set gives a reconstruction.
-/

namespace OMA.S_mo_311641
open Finset
abbrev Pt := ℝ × ℝ
abbrev Line := ℝ × ℝ × ℝ
abbrev Lines (n : ℕ) := Fin n → Line
abbrev Col (n : ℕ) := Fin n → Bool
abbrev Slot (n : ℕ) := {s : Finset (Fin n) // s.card ≤ 3}
abbrev Table (n : ℕ) := (s : Slot n) → (s.val → Bool) → Prop
variable {n : ℕ}

def val (l : Line) (p : Pt) : ℝ := l.1 * p.1 + l.2.1 * p.2 + l.2.2
def side (l : Line) (b : Bool) : Set Pt :=
  if b then {p | 0 < val l p} else {p | val l p < 0}

def generic (L : Lines n) : Prop :=
  (∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) ∧
  (∀ i j, i ≠ j → (L i).1 * (L j).2.1 ≠ (L j).1 * (L i).2.1) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ ∃ p, val (L i) p = 0 ∧ val (L j) p = 0 ∧ val (L k) p = 0

def fits (L : Lines n) (s : Finset (Fin n)) (v : Col n) : Prop :=
  ∃ p : Pt, ∀ i ∈ s, p ∈ side (L i) (v i)

def regions (L : Lines n) : Set (Col n) := {v | fits L univ v}

def orbit (C : Set (Col n)) : Set (Set (Col n)) :=
  Set.range (fun σ : Equiv.Perm (Fin n) => (fun v : Col n => v ∘ σ) '' C)

noncomputable def I (n : ℕ) : ℕ :=
  {O | ∃ L : Lines n, generic L ∧ O = orbit (regions L)}.ncard

def table (L : Lines n) : Table n :=
  fun s b => ∃ p : Pt, ∀ i : s.val, p ∈ side (L i) (b i)

def decode (T : Table n) : Set (Col n) :=
  {v | ∀ s : Slot n, T s (fun i => v i.val)}

noncomputable def tableCount (n : ℕ) : ℕ :=
  ((fun T : Table n => orbit (decode T)) '' {T | ∃ L, generic L ∧ T = table L}).ncard

def occurs (C : Set (Col n)) (s : Finset (Fin n)) (v : Col n) : Prop :=
  ∃ w ∈ C, ∀ i ∈ s, w i = v i

def initialRows (n j : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < j

def check (C : Set (Col n)) (L : Lines n) : Prop :=
  generic L ∧ C.Nonempty ∧ ∀ j : ℕ, j < n → ∀ v : Col n,
    occurs C (initialRows n j) v →
    (occurs C (initialRows n (j+1)) v ↔
      ∀ s ⊆ initialRows n (j+1), s.card ≤ 3 → fits L s v)

def Claim : Prop :=
  (∀ n : ℕ, I n = tableCount n) ∧
  (∀ n (L : Lines n), regions L = decode (table L)) ∧
  (∀ n m (G : Fin m → Col n) (L : Lines n),
    (generic L ∧ Function.Injective G ∧ Set.range G = regions L) ↔
      Function.Injective G ∧ check (Set.range G) L)

theorem main : Claim := by
  sorry

end OMA.S_mo_311641
