import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod

/-!
# Deciding semantic isomorphism of ordered binary decision diagrams

Source: joro, MathOverflow 227610, https://mathoverflow.net/questions/227610

The question gives vertex counts and does not specify a complexity model.
Here are three quantitative bounds. The first is a polynomial verifier for
a proposed permutation, with an explicit bound on product-table entries.
The second is a local graph reduction.
The third is sharp deterministic input access complexity by diagram size.
A probe reads one decision vertex (variable and both successors). The root
pointers and the two constant terminals are public. Computation between
probes is free in the probe bound only. No reduction of the DAG is assumed.

Renumber variables in each diagram in its own order. This loses no generality
since the bijection between the two orders is unrestricted. Levels with no
test on the current path leave the state unchanged. Each state space includes
both terminals, so the two sizes are m+2 and k+2.

For prior qualitative bounds see J. Molony (2000), Theorem 6.6.1.
-/

namespace OMA.S_mo_227610

abbrev Input (n : ℕ) := Fin n → Bool
abbrev State (m : ℕ) := Fin m ⊕ Bool
abbrev Entry (n m : ℕ) := Fin n × (Bool → State m)
abbrev Table (n m : ℕ) := Fin m → Entry n m
abbrev Row (n m : ℕ) := State m × Input n

variable {n m k : ℕ}

def Ordered (A : Table n m) : Prop :=
  ∀ u b v, (A u).2 b = Sum.inl v → (A u).1 < (A v).1

def step (A : Table n m) (i : Fin n) (q : State m) (b : Bool) : State m :=
  match q with
  | .inl u => if (A u).1 = i then (A u).2 b else q
  | .inr _ => q

def output : State m → Bool
  | .inl _ => false
  | .inr b => b

def walk (A : Table n m) (x : Input n) : List (Fin n) → State m → Bool
  | [], q => output q
  | i :: t, q => walk A x t (step A i q (x i))

def value (A : Table n m) (u : State m) (x : Input n) : Bool :=
  walk A x (List.finRange n) u

def Iso (A : Table n m) (u : State m) (B : Table n k) (v : State k) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ x : Input n, value A u x = value B v (x ∘ π)

-- The row for a suffix of the second order is a set of pairs of states.
-- Each new row scans the full square of the state space just once.
def pairs (B : Table n k) (g h : Fin n → Bool → Bool) :
    List (Fin n) → Finset (State k × State k)
  | [] => Finset.univ.filter fun p => output p.1 = output p.2
  | i :: t =>
    let R := pairs B g h t
    Finset.univ.filter fun p =>
      (step B i p.1 (g i false), step B i p.2 (h i false)) ∈ R ∧
      (step B i p.1 (g i true), step B i p.2 (h i true)) ∈ R

def mask (π : Equiv.Perm (Fin n)) (L : List (Fin n)) (a : Input n)
    (j : Fin n) (b : Bool) : Bool := if π j ∈ L then b else a (π j)

-- Compare two restrictions of B, leaving precisely the variables of L free.
def equalOn (B : Table n k) (v : State k) (π : Equiv.Perm (Fin n))
    (L : List (Fin n)) (a d : Input n) : Bool :=
  decide ((v,v) ∈ pairs B (mask π L a) (mask π L d) (List.finRange n))

def extendRow (A : Table n m) (i : Fin n) (r : Row n m) (b : Bool) : Row n m :=
  (step A i r.1 b, Function.update r.2 i b)

def expandRows (A : Table n m) (i : Fin n) (rows : List (Row n m)) : List (Row n m) :=
  rows.flatMap fun r => [extendRow A i r false, extendRow A i r true]

-- Keep the last representative of each state.
def thin : List (Row n m) → List (Row n m)
  | [] => []
  | r :: rs =>
    let t : List (Row n m) := thin rs
    if t.any (fun z => decide (z.1 = r.1)) then t else r :: t

def sameRow (B : Table n k) (v : State k) (π : Equiv.Perm (Fin n))
    (L : List (Fin n)) (reps : List (Row n m)) (r : Row n m) : Bool :=
  match reps.find? (fun z => decide (z.1 = r.1)) with
  | none => false
  | some z => equalOn B v π L r.2 z.2

-- The second component charges one full product table for each expanded
-- row, including redundant comparisons and even if testing stops early.
def scan (A : Table n m) (B : Table n k) (v : State k) (π : Equiv.Perm (Fin n)) :
    List (Fin n) → List (Row n m) → Bool × ℕ
  | [], rows => (rows.all (fun r => output r.1 == value B v (r.2 ∘ π)), 0)
  | i :: t, rows =>
    let E := expandRows A i rows
    let R := thin E
    let next := scan A B v π t R
    (E.all (sameRow B v π t R) && next.1,
      E.length * ((n+1) * ((k+2)*(k+2))) + next.2)

def verify (A : Table n m) (u : State m) (B : Table n k) (v : State k)
    (π : Equiv.Perm (Fin n)) : Bool × ℕ :=
  scan A B v π (List.finRange n) [(u, fun _ => false)]

-- A deterministic adaptive algorithm. The two types of query distinguish
-- which table is read. Leaves report a yes or no answer.
inductive Test (n m k : ℕ) : Type
  | done (b : Bool)
  | left (u : Fin m) (cont : Entry n m → Test n m k)
  | right (v : Fin k) (cont : Entry n k → Test n m k)

def play (A : Table n m) (B : Table n k) : Test n m k → Bool × ℕ
  | .done b => (b, 0)
  | .left u c => let r := play A B (c (A u)); (r.1, r.2 + 1)
  | .right v c => let r := play A B (c (B v)); (r.1, r.2 + 1)

def Correct (u : State m) (v : State k) (T : Test n m k) : Prop :=
  ∀ (A : Table n m) (B : Table n k), Ordered A → Ordered B →
    ((play A B T).1 = true ↔ Iso A u B v)

-- Labelled simple graphs given by their adjacency matrices.
abbrev GraphBits (n : ℕ) := Fin n → Fin n → Bool
def Simple (G : GraphBits n) : Prop :=
  (∀ i, G i i = false) ∧ (∀ i j, G i j = G j i)

-- A projection from graph isomorphism. Each output record is determined
-- by at most one fixed input bit. The induced functions are monotone.
-- This preserves every permutation witness, in both directions.
def Projection (n : ℕ) : Prop :=
  ∃ (u : State (n*(n+2))) (build : GraphBits n → Table n (n*(n+2))),
    (∀ r, ∃ i j, ∀ G H : GraphBits n, G i j = H i j → build G r = build H r) ∧
    (∀ G, Ordered (build G)) ∧
    (∀ G, Simple G → ∀ x y : Input n, (∀ i, x i = true → y i = true) →
      value (build G) u x = true → value (build G) u y = true) ∧
    (∀ G H, Simple G → Simple H → ∀ π : Equiv.Perm (Fin n),
      (∀ x, value (build G) u x = value (build H) u (x ∘ π)) ↔
      ∀ i j, G (π i) (π j) = H i j)

-- For positive decision counts, the worst case over the common variable
-- count attains the general upper bound as soon as n dominates both counts.
theorem main :
    (∀ (n m k : ℕ) (A : Table n m) (u : State m) (B : Table n k) (v : State k)
        (π : Equiv.Perm (Fin n)), Ordered A → Ordered B →
        ((verify A u B v π).1 = true ↔ ∀ x, value A u x = value B v (x ∘ π)) ∧
        (verify A u B v π).2 ≤ n * (2 * (m+2) * ((n+1) * ((k+2)*(k+2))))) ∧
    (∀ n, Projection n) ∧
    (∀ (n m k : ℕ) (u : State m) (v : State k), ∃ T : Test n m k,
        Correct u v T ∧ ∀ A B, (play A B T).2 ≤ m + k) ∧
    (∀ (n m k : ℕ), 0 < m → 0 < k → m ≤ n → k ≤ n →
      ∃ (u : State m) (v : State k) (A : Table n m) (B : Table n k),
        Ordered A ∧ Ordered B ∧ Iso A u B v ∧
        ∀ T : Test n m k, Correct u v T → m + k ≤ (play A B T).2) := by
  sorry

end OMA.S_mo_227610
