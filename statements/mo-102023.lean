import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

/-!
# A sparse rectangular solver with a sharp input access bound

Source: Star, MathOverflow 102023, 12 July 2012
https://mathoverflow.net/questions/102023/large-scale-sparse-system-of-linear-equations
Credit: @MacChan1203

There is no time or machine model in the question. We interpret best in
terms of worst-case scalar reads from the external input, for each fixed
sparsity pattern. Index lists are known. Each nonzero and each right hand
side is a separate scalar. Local arithmetic and workspace are not charged. The sharp cost is the
number of rows plus the number of stored matrix entries.

Use exact arithmetic, for example rationals for integer inputs or reals.
Integer describes the matrix, with no integrality constraint on the unknowns.
To resolve nonuniqueness we ask for the closest solution to a supplied start
(in particular the minimum norm solution at zero). There is no rank,
shape, definiteness or consistency assumption.
-/

namespace OMA.S_mo_102023

abbrev Vec (n : ℕ) (K : Type) := Fin n → K
abbrev Pattern (m n : ℕ) := Fin m → List (Fin n)
abbrev Cell (m n : ℕ) := Fin m × Option (Fin n)
abbrev Row (n : ℕ) (K : Type) := List (Fin n × K) × K

variable {m n : ℕ} {K : Type} [Field K]

def ip (x y : Vec n K) : K := ∑ j, x j * y j

def normal : List (Fin n × K) → Vec n K
  | [] => 0
  | (j,c) :: t => fun k => (if j = k then c else 0) + normal t k

def applyRow (r : Row n K) (x : Vec n K) : K :=
  (r.1.map fun a => a.2 * x a.1).sum

/-- Read the right hand side and the stored coefficients of each row once.
The subsequent projection routine has no access to the input oracle. -/
def fetch (S : Pattern m n) (w : Cell m n → K) (i : Fin m) : Row n K :=
  let b := w (i, none)
  ((S i).map (fun j => (j, w (i, some j))), b)

def schedule (S : Pattern m n) : List (Cell m n) :=
  (List.finRange m).flatMap fun i => (i, none) :: (S i).map fun j => (i, some j)

def Fits (S : Pattern m n) (w : Cell m n → K) (x : Vec n K) : Prop :=
  ∀ i, ((S i).map fun j => w (i, some j) * x j).sum = w (i, none)

variable [DecidableEq K]

/-- Extend the old affine projection by one sparse equation. -/
def extend (r : Row n K) (P : Vec n K → Vec n K) : Option (Vec n K → Vec n K) :=
  let u := P 0
  let v := P (normal r.1) - u
  let d := applyRow r v
  if d = 0 then
    if applyRow r u = r.2 then some P else none
  else
    some fun z =>
      let p := P z
      p + ((r.2 - applyRow r p) / d) • v

def build : List (Row n K) → Option (Vec n K → Vec n K)
  | [] => some id
  | r :: rs => (build rs).bind (extend r)

def solve (S : Pattern m n) (w : Cell m n → K) : Option (Vec n K → Vec n K) :=
  build ((List.finRange m).map (fetch S w))

variable [LinearOrder K] [IsStrictOrderedRing K]

def Best (S : Pattern m n) (w : Cell m n → K) (z x : Vec n K) : Prop :=
  Fits S w x ∧ ∀ y, Fits S w y → y ≠ x → ip (z-x) (z-x) < ip (z-y) (z-y)

/-- The hard inputs have only nonzero integer coefficients on the pattern. -/
def Legal (S : Pattern m n) (w : Cell m n → K) : Prop :=
  ∀ i, ∀ j ∈ S i, ∃ a : ℤ, a ≠ 0 ∧ w (i, some j) = a

/-- Even at start zero, every list of inspected cells that certifies the
answer on one particular consistent input must be at least as long as our
schedule. This includes the transcript of any exact deterministic solver. -/
def Sharp (S : Pattern m n) (K : Type) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : Prop :=
  ∃ (w : Cell m n → K) (x : Vec n K), Legal S w ∧ Best S w 0 x ∧
    ∀ L : List (Cell m n),
      (∀ u : Cell m n → K, Legal S u → (∀ c ∈ L, u c = w c) → Fits S u x) →
      (schedule S).length ≤ L.length

theorem main : ∀ {m n : ℕ} {K : Type} [Field K] [DecidableEq K] [LinearOrder K]
    [IsStrictOrderedRing K] (S : Pattern m n), (∀ i, (S i).Nodup) →
    (schedule S).Nodup ∧
    (schedule S).length = m + ∑ i, (S i).length ∧
    (∀ w u : Cell m n → K, (∀ c ∈ schedule S, w c = u c) → solve S w = solve S u) ∧
    Sharp S K ∧
    ∀ w : Cell m n → K,
      (solve S w = none ∧ ¬ ∃ x, Fits S w x) ∨
      ∃ P, solve S w = some P ∧ ∀ z, Best S w z (P z) := by
  sorry

end OMA.S_mo_102023
