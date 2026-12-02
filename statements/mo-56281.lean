import Mathlib

/-! Dave Pritchard, MathOverflow 56281, "Domination in Nice Lattices".
https://mathoverflow.net/questions/56281

Reduction from perfect three-dimensional matching for the usual explicitly
listed triples. E indexes triples and V indexes each color class. Right
inverses select one incident triple per vertex. Isolated vertices can be
detected before the reduction and give a fixed negative instance. There are
at most three nonzero generator columns per triple and their only absolute
nonzero entries are 6, 10 or 15. Each column sends that many units between
two coordinates. A zero column, produced by a loop, may simply be omitted.
The product of a matrix with arbitrary integer coefficients ranges over its
integer column lattice. Feasibility therefore has its usual lattice meaning.
-/

namespace OMA.S_mo_56281

open Finset
variable {E V W : Type*} [Fintype E] [Fintype V] [Fintype W]
variable [DecidableEq E] [DecidableEq V] [DecidableEq W]

def push (p : E → V) (f : E → ℤ) (v : V) := ∑ i, if p i = v then f i else 0

def anchor (r : V → E) := push r (fun _ => (1 : ℤ))

def lower (r s t : V → E) (e : E) :=
  -15 * anchor r e + 20 * anchor s e - 6 * anchor t e

def column (k : ℤ) (i j e : E) : ℤ :=
  k*((if i=e then 1 else 0) - (if j=e then 1 else 0))

def combination (a b c : E → V) (r s t : V → E) (f g h : E → ℤ) (e : E) :=
  ∑ i, (f i * column 15 i (r (a i)) e + g i * column 10 i (s (b i)) e +
        h i * column 6 i (t (c i)) e)

def Perfect (a b c : E → V) : Prop :=
  ∃ z : E → ℤ, (∀ e, z e = 0 ∨ z e = 1) ∧
    (∀ v, push a z v = 1) ∧ (∀ v, push b z v = 1) ∧ (∀ v, push c z v = 1)

/-- A bounded-alphabet reduction to coordinatewise domination. -/
theorem main : ∀ (m n : ℕ) (a b c : Fin m → Fin n) (r s t : Fin n → Fin m),
    Function.RightInverse r a → Function.RightInverse s b → Function.RightInverse t c →
    (∀ e, -21 ≤ lower r s t e ∧ lower r s t e ≤ 20) ∧
    (Perfect a b c ↔ ∃ f g h : Fin m → ℤ,
      ∀ e, lower r s t e ≤ combination a b c r s t f g h e) := by
  sorry

end OMA.S_mo_56281
