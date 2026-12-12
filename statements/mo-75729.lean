import Mathlib

/-!
# Topological dynamics and Turing complete automata

Source: https://mathoverflow.net/questions/75729
Credit: @0u-Y

The question does not specify the allowed input representations. We
distinguish two meanings, both with the actual Game of Life update on the
product of binary cells indexed by the integer lattice.

First, suppose a finite input must be loaded as a finitely supported tape
in the target's given coordinates, or even a finite prefix followed by any
periodic background. Faithful universal simulation must at least implement
a program that counts indefinitely. Even with arbitrary sampling times
and an arbitrary fixed readout this is impossible in the conjugate system
defined here. In fact every such orbit repeats within an explicit bound.
Given the prefix length and period, the function `reaches` decides
whether the orbit ever passes any given Boolean test.

Second, if the input and output conventions may themselves be transported
by the conjugacy, all observed computations transfer exactly. This is an
identity for arbitrary homeomorphisms. Its effective use requires effective
encoders and readouts. An arbitrary conjugacy need not supply those.

Both coordinate changes in this example and the update are explicit Lean
functions using bounded loops, arithmetic and finite coordinate queries.
Thus a requested bit can be obtained algorithmically, with no infinite
search or oracle beyond the supplied configuration. For the finite search,
the Boolean test must of course itself be executable to run the search.
No complexity bound for evaluating a bit is asserted.
-/

namespace OMA.S_mo_75729

abbrev Tape := ℕ → Bool
abbrev Plane := ℤ × ℤ
abbrev Board := Plane → Bool
def eventual (x : Tape) : Prop := ∃ n p : ℕ, 0 < p ∧ ∀ i, n ≤ i → x (i+p) = x i
def tri (r : ℕ → Tape → Bool) (x : Tape) : Tape := fun i => xor (x i) (r i x)
def periodic (M : ℕ) (y : Board) : Prop :=
  ∀ p q : Plane, p.1 ≡ q.1 [ZMOD (M:ℤ)] → p.2 ≡ q.2 [ZMOD (M:ℤ)] → y p = y q

/-- Forward substitution for a triangular binary change of coordinates. -/
def prefixBits (r : ℕ → Tape → Bool) (y : Tape) : ℕ → Tape
  | 0 => fun _ => false
  | i+1 => let z := prefixBits r y i
           fun j => if j = i then xor (y i) (r i z) else z j

def unpack (r : ℕ → Tape → Bool) (y : Tape) : Tape :=
  fun i => xor (y i) (r i (prefixBits r y i))

/-- A fixed effective enumeration of integer lattice sites. -/
def site (i : ℕ) : Plane := Denumerable.ofNat Plane i

/-- A period separating this site from every earlier site. -/
def span (i : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range i,
    (((site i).1 - (site j).1).natAbs + ((site i).2 - (site j).2).natAbs)

/-- XOR the first n masks, each a full residue class in the plane,
using the corresponding tape bits as coefficients. -/
def blend (x : Tape) (p : Plane) : ℕ → Bool
  | 0 => false
  | i+1 =>
    let m : ℤ := span i
    xor (if p.1 ≡ (site i).1 [ZMOD m] ∧ p.2 ≡ (site i).2 [ZMOD m] then x i else false)
      (blend x p i)

def mask (i : ℕ) (x : Tape) : Bool := blend x (site i) i

def flatten (x : Board) : Tape := fun i => x (site i)
def grid (x : Tape) : Board := fun p => x (Encodable.encode p)

/-- Common period of the first N masks. -/
def period (N : ℕ) := ∏ i ∈ Finset.range N, span i

/-- The eight cells sharing an edge or corner with the origin. -/
def offset : Fin 8 → Plane :=
  ![(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

/-- Birth with three live neighbors, survival with two or three. -/
def rule (s : Bool × (Fin 8 → Bool)) : Bool :=
  let k := (Finset.univ.filter (fun i => s.2 i = true)).card
  decide (k = 3 ∨ (s.1 = true ∧ k = 2))

def game (y : Board) : Board := fun p => rule (y p, fun i => y (p + offset i))
/-- Bounded search for the largest factorial index with twice its factorial at most i. -/
def lagIndex (i : ℕ) : ℕ := Nat.findGreatest (fun k ↦ 2 * k.factorial ≤ i) i

/-- Read an earlier bit at a factorial distance. At zero there is no earlier bit. -/
def lag (i : ℕ) (x : Tape) : Bool := if i = 0 then false else x (i - (lagIndex i).factorial)


/-- Explicit maps in both directions. Computing an output bit uses only
finite loops, integer arithmetic, and finitely many input bits. -/
def encode (x : Tape) : Board := grid (tri mask (tri lag x))

def decode (y : Board) : Tape := unpack lag (unpack mask (flatten y))

def step (x : Tape) : Tape := decode (game (encode x))

/-- Bound on the number of different states from a tape with a periodic
tail starting at n with positive period p. -/
def bound (n p : ℕ) : ℕ :=
  let m := period (2*n + p + 2*p.factorial)
  2^(m*m)

/-- Finite search for a designated event along the trajectory. -/
def reaches (x : Tape) (n p : ℕ) (test : Tape → Bool) : Bool :=
  (List.range (bound n p)).any (fun i => test (step^[i] x))

/-- Even a clock with arbitrary sampling times and a fixed readout
needs infinitely many distinct states. -/
def runsCounter (S : Tape → Tape) : Prop :=
  ∃ (x : Tape) (read : Tape → ℕ) (time : ℕ → ℕ), eventual x ∧
    ∀ i, read (S^[time i] x) = i

theorem main :
    (∃ h : Tape ≃ₜ Board, ⇑h = encode ∧ ⇑h.symm = decode ∧
      ∀ x, h (step x) = game (h x)) ∧
    Continuous step ∧
    (∀ (x : Tape) (n p : ℕ), 0 < p → (∀ i, n ≤ i → x (i+p) = x i) →
      (∃ i j : ℕ, i < j ∧ j ≤ bound n p ∧ step^[i] x = step^[j] x) ∧
      ∀ test : Tape → Bool, reaches x n p test = true ↔ ∃ i, test (step^[i] x) = true) ∧
    ¬runsCounter step ∧
    (∀ (S : Tape → Tape) (h : Tape ≃ₜ Board), (∀ x, h (S x) = game (h x)) →
      ∀ (e : ℕ → Board) (o : Board → ℕ) (a t : ℕ),
        (o ∘ h) (S^[t] ((h.symm ∘ e) a)) = o (game^[t] (e a))) := by
  sorry

end OMA.S_mo_75729
