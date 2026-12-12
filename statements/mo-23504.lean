import Mathlib.Data.Fintype.Card

/-!
# Minimal Backtracking Proof Tree

Source: Opt, MathOverflow 23504, https://mathoverflow.net/questions/23504
Formalization by @MacChan1203.

The question measures the cost of *finding* a minimum tree by its size S
alone. We give a negative answer already for unsatisfiable binary CNFs.
The input is an explicit array of clauses. A deterministic algorithm can
read arbitrary clauses adaptively, with all other computation free.
Even when promised that S = 3, its worst-case number of reads is unbounded.

For a binary clause, a value survives propagation if it has support at the
other endpoint of every incident clause. We use the fixed-point formulation.
A nonempty supported subdomain survives every pruning round. Conversely, if
pruning terminates without an empty domain, the remaining domains themselves
are such a subdomain. Termination follows from finiteness. Branch choices
are recorded in the domains, so recomputing propagation from those choices
also accounts for propagation at previous nodes.
-/

namespace OMA.S_mo_23504

/-- A binary clause excludes the simultaneous values x = a and y = b. -/
structure Clause (V : Type) where
  x : V
  y : V
  a : Bool
  b : Bool

variable {I V : Type}

def Allows (c : Clause V) (u v : Bool) : Prop :=
  u ≠ c.a ∨ v ≠ c.b

def Unsat (F : I → Clause V) : Prop :=
  ¬ ∃ f : V → Bool, ∀ i, Allows (F i) (f (F i).x) (f (F i).y)

abbrev Dom (V : Type) := V → Bool → Prop

def full : Dom V := fun _ _ => True

def fixAt (D : Dom V) (x : V) (b : Bool) : Dom V :=
  fun y c => D y c ∧ (y = x → c = b)

/-- Local support in each constraint separately, with no global witness required. -/
def Stable (F : I → Clause V) (D E : Dom V) : Prop :=
  (∀ x b, E x b → D x b) ∧
  (∀ x, ∃ b, E x b) ∧
  ∀ i, (∀ u, E (F i).x u → ∃ v, E (F i).y v ∧ Allows (F i) u v) ∧
       (∀ v, E (F i).y v → ∃ u, E (F i).x u ∧ Allows (F i) u v)

inductive Tree (V : Type) where
  | leaf
  | split (x : V) (no yes : Tree V)

def nodes : Tree V → Nat
  | .leaf => 1
  | .split _ l r => 1 + nodes l + nodes r

/-- A leaf requires a conflict under propagation. Both choices must still
be available at an internal node, and both children must refute. -/
def Refutes (F : I → Clause V) (D : Dom V) : Tree V → Prop
  | .leaf => ¬ ∃ E, Stable F D E
  | .split x l r =>
    (∀ b, ∃ E, Stable F D E ∧ E x b) ∧
    Refutes F (fixAt D x false) l ∧ Refutes F (fixAt D x true) r

def Optimal (F : I → Clause V) (t : Tree V) : Prop :=
  Refutes F full t ∧ ∀ u, Refutes F full u → nodes t ≤ nodes u

/-- An adaptive input algorithm with a budget of at most q clause reads.
It may depend on the dimensions of the instance and the promised optimum. -/
inductive Algorithm (I V : Type) : Nat → Type where
  | output {q : Nat} (t : Tree V) : Algorithm I V q
  | read {q : Nat} (i : I) (next : Clause V → Algorithm I V q) : Algorithm I V (q + 1)

def run (F : I → Clause V) : {q : Nat} → Algorithm I V q → Tree V
  | _, .output t => t
  | _, .read i next => run F (next (F i))

abbrev Var (n : Nat) := Fin n × Option Bool
abbrev Slot (n : Nat) := Fin n × Bool × Bool
abbrev Formula (n : Nat) := Slot n → Clause (Var n)

/-- For every n there is a family of n unsatisfiable 2-CNFs on 3n variables
with 4n clauses each. All have minimum tree size three. No algorithm making
q reads can find a minimum tree on more than q+1 members of the family.
In particular, every algorithm using fewer than n-1 reads fails somewhere. -/
theorem main :
    ∀ n : Nat, ∃ F : Fin n → Formula n,
      (∀ j, (∀ i, (F j i).x ≠ (F j i).y) ∧ Unsat (F j) ∧
        ∃ t, Optimal (F j) t ∧ nodes t = 3) ∧
      ∀ q : Nat, ∀ A : Algorithm (Slot n) (Var n) q,
        ∃ T : Finset (Fin n), T.card ≤ q + 1 ∧
          (∀ j, Optimal (F j) (run (F j) A) → j ∈ T) ∧
          (q + 1 < n → ∃ j, ¬ Optimal (F j) (run (F j) A)) := by
  sorry

end OMA.S_mo_23504
