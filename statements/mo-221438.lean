import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# A use-dimension hierarchy for BSS machines

Source: https://mathoverflow.net/questions/221438
Question by Noah Schweber, solution by @siddsg7.

The question asks for a natural resource particular to computation over
structures. Take its span dimension on vector spaces over the binary field,
in the first-order language of addition, zero and equality, allowing
finitely many machine parameters as usual. Inputs here are single vectors.

At cost d on any infinite such space, the decidable sets are exactly those
constant off a subspace of dimension strictly less than d. Thus they are
finite or cofinite, and the exact cost is one plus the rank of the finite
exceptional set. Every consecutive pair of levels differs. Over the binary
field itself, all decision problems on one cell are already at level one.

A finite controller operates on a two-way tape. At a nonhalting label it
reads its parameter c (charged to the use set), tests whether the left
cell is the right cell plus c, optionally writes the sum of two cells and
c, then shifts the tape and follows the branch. These are grouped BSS
instructions. Ordinary tests and additions use c = 0. A reserved zero cell
allows copying and literal loads. The grouping adds no dimension cost:
all temporary sums are in the same span. Boolean control lives off tape.

Run M W means that W contains every parameter read during the run. The
input must also be in W in Level. Since each update is linear in the old
cells and the parameter, this bounds the span of all values ever on tape,
including overwritten data. There is no bound on running time or tape size.
-/

namespace OMA.S_mo_221438

abbrev K := ZMod 2
variable {V Q : Type} [AddCommGroup V] [Module K V]

structure Action (Q : Type) where
  left : ℤ
  right : ℤ
  store : Option (ℤ × ℤ × ℤ)
  shift : ℤ
  yes : Q
  no : Q

structure Machine (Q V : Type) where
  start : Q
  parameter : Q → V
  code : Q → Bool ⊕ Action Q

def initial (x : V) (i : ℤ) : V := if i = 0 then x else 0

noncomputable def jump (a : Action Q) (c : V) (t : ℤ → V) : Q := by
  classical
  exact if t a.left = t a.right + c then a.yes else a.no

def update (a : Action Q) (c : V) (t : ℤ → V) (i : ℤ) : V :=
  match a.store with
  | none => t (i + a.shift)
  | some (k,l,r) => if i + a.shift = k then t l + t r + c else t (i + a.shift)

inductive Run (M : Machine Q V) (W : Submodule K V) : Q → (ℤ → V) → Bool → Prop
  | halt {q t b} : M.code q = .inl b → Run M W q t b
  | move {q t b a} : M.code q = .inr a → M.parameter q ∈ W →
      Run M W (jump a (M.parameter q) t) (update a (M.parameter q) t) b → Run M W q t b

def Level (d : ℕ) (f : V → Bool) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : Machine Q V),
    ∀ x, ∃ W : Submodule K V, FiniteDimensional K W ∧ Module.finrank K W ≤ d ∧
      x ∈ W ∧ Run M W M.start (initial x) (f x)

def Exceptional (d : ℕ) (f : V → Bool) : Prop :=
  ∃ (U : Submodule K V) (b : Bool), FiniteDimensional K U ∧ Module.finrank K U < d ∧
    ∀ x, x ∉ U → f x = b

def Claim : Prop :=
  (∀ (V : Type) [AddCommGroup V] [Module K V] [Infinite V],
    (∀ d (f : V → Bool), Level d f ↔ Exceptional d f) ∧
    ∀ d, ∃ f : V → Bool, Level (d + 1) f ∧ ¬ Level d f) ∧
  ∀ f : K → Bool, Level 1 f

theorem main : Claim := by
  sorry
end OMA.S_mo_221438
