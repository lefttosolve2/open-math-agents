import Mathlib

/-! MathOverflow 265373, by reference to Destainville, Mosseri and Bailly,
"Fixed-boundary octagonal random tilings: a combinatorial approach",
sections 3.3 and 4.2, arXiv:cond-mat/0004145. We use their generalized
descent theorem: the coefficients count maximal walks in the graph of
three-letter words. A walk interchanges adjacent unequal letters in ascending
order. The three letters, read along a boundary path, have displacements
-e₂, +e₁, -e₃. The middle letter thus uses the x coordinate. Each swap crosses
one unit facet of the box. Facets are ordered by their doubled centers as
in section 3.3. The word at the start is sorted, and the other endpoint is
its reverse. There are a*b+a*c+b*c steps in every maximal walk. -/

namespace OMA.S_mo_265373

/-- Add coefficient lists, treating implicit trailing coefficients as zero. -/
def add : List Nat → List Nat → List Nat
  | [], q => q
  | p, [] => p
  | x::p, y::q => (x+y) :: add p q

abbrev Endings := List (Nat × List Nat)
def axisX (s : Nat) := if s = 1 then 1 else 0
def axisY (s : Nat) := if s = 0 then 1 else 0
def axisZ (s : Nat) := if s = 2 then 1 else 0

/-- Coordinates are doubled to represent facet centers without fractions.
Labels increase with decreasing z, then increasing y, then increasing x
on a horizontal layer and decreasing x on a vertical layer. Zero is reserved
for the empty walk. -/
def label (a b c x y z : Nat) : Nat :=
  1 + ((2*c-z)*(2*a+1)+y)*(2*b+1) + (if z%2 = 0 then x else 2*b-x)


abbrev Word := List Nat

/-- All possible final swaps into the word, with their facet labels. -/
def predecessors (a b c x y z : Nat) (revPrefix : Word) : Word → List (Nat × Word)
  | u::v::rest =>
    let tail := predecessors a b c (x+2*axisX u) (y-2*axisY u) (z-2*axisZ u)
      (u::revPrefix) (v::rest)
    if u ≤ v then tail else
      let k := label a b c (x+axisX u+axisX v) (y-(axisY u+axisY v)) (z-(axisZ u+axisZ v))
      (k,revPrefix.reverse ++ v::u::rest) :: tail
  | _ => []

def first (a b c : Nat) : Word := List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

def extend (k : Nat) (ends : Endings) : List Nat :=
  ends.foldl (fun p e => add p (if k < e.1 then 0::e.2 else e.2)) []

/-- Count walks of length t ending at w, classified by last facet and number
of descents. The empty walk has a sentinel smaller than every facet label. -/
def walks (a b c : Nat) : Nat → Word → Endings
  | 0,w => if w = first a b c then [(0,[1])] else []
  | t+1,w => (predecessors a b c 0 (2*a) (2*c) [] w).map
      (fun (k,v) => (k,extend k (walks a b c t v)))

def coefficients (a b c : Nat) :=
  (walks a b c (a*b+a*c+b*c) (first a b c).reverse).foldl (fun p e => add p e.2) []

theorem main : coefficients 4 2 4 = [1764, 438588, 31604590, 1001223980, 16833293408, 167222851122, 1050627430483, 4369025205563, 12407611780060, 24592706692282, 34534946298152, 34700396201462, 25084878079496, 13061241224332, 4880314927844, 1296323817688, 240816734432, 30520492582, 2546788726, 133094144, 4055494, 64752, 455, 1] := by
  sorry

end OMA.S_mo_265373
