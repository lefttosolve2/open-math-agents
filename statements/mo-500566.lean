import Mathlib

/-!
# The complexity of transfinite comparison sorting

Source: https://mathoverflow.net/questions/500566
Credit: @0u-Y

We consider the source's distinct characters, with direct access, insertion
at a supplied ordinal index, and the eventual membership and precedence
rule for lists. A orders the input positions and B orders the characters
that occur. An arbitrary bijection x is the input list. The bounds concern
all infinite input order types, without requiring either order to be initial.

The trace records the list and ordinal registers at loop headers. Use an
initially empty output and zero input index. In every outer iteration scan
the sorted output from its beginning, starting both scan index and rank
counter at zero. Reload the input character and the current output character
after each length test. Increment rank if the latter is smaller. Increment
the scan index in either case. At the end marker reload the input character,
insert at rank, advance the input pointer, and repeat. Thus no character
register must survive a limit. Arrange the outer header before the inner
header and each body after its header. The least cofinally repeated line
is the relevant header. Within a loop the advancing ordinal registers are
nondecreasing, so their lim inf is their supremum. The list does not change
during a scan. The trace checks the eventual list rule across insertions.

Pairs counts the comparisons in order. Clock allows k instructions per
scanned character and k per row marker. For instance, padding these blocks
to 16 instructions suffices for the tests, reads, resets, increments,
branches, insertion and loop control. The final failed outer test and halt
are separate finite overhead. This models the loop at the register level
without assigning machine-dependent costs to individual lines.

A correct comparison sorter on distinct inputs must certify the output
order on each run. On another permutation giving the same answers to its
comparisons it takes the same branches, moving the same input positions.
This remains true at limits by the stated list rule. Thus even adaptive
comparison transcripts are covered. Insertion sort attains the optimal
infinite cardinal cost. For initial input ordinals it also attains the
optimal ordinal comparison count, including singular cardinals.
-/

namespace OMA.S_mo_500566
open Ordinal Cardinal
noncomputable section
universe u

variable {A B : Type u} [LinearOrder A] [LinearOrder B] [WellFoundedLT A] [WellFoundedLT B]

/-- The ordinal register pointing at a given position, including a possible end marker. -/
def ptr {X : Type u} [LinearOrder X] [WellFoundedLT X] (z : WithTop X) : Ordinal.{u} :=
  typein (α := WithTop X) LT.lt z

/-- Values written by all preceding steps. Taking the supremum of these values
starts the register at zero, takes the last write at successors, and implements
the limit rule for a nondecreasing register. -/
def writes {X : Type u} [LinearOrder X] (z : WithTop X)
    (w : X → Ordinal.{u}) : Set Ordinal.{u} :=
  {t | ∃ j : X, (j : WithTop X) < z ∧ w j = t}

/-- The sorted characters available at the beginning of row i. -/
abbrev Row (x : A ≃ B) (i : A) := {b : B // x.symm b < i}

/-- Scan the current list, incrementing a separate ordinal counter only
when the old character precedes the character being inserted. -/
def Scan (x : A ≃ B) (i : A) (c : WithTop (Row x i) → Ordinal.{u}) : Prop :=
  Monotone c ∧ ∀ z,
    IsLUB (writes z (fun p : Row x i => Order.succ (ptr (p : WithTop (Row x i))))) (ptr z) ∧
    IsLUB (writes z (fun p : Row x i =>
        if p.val < x i then Order.succ (c p) else c p)) (c z)

/-- A list of distinct characters is specified by membership and precedence. -/
structure Tape (B : Type u) where
  has : B → Prop
  before : B → B → Prop

/-- The proposed register at the beginning of an outer iteration, including
the terminal test when z is the end marker. -/
def initial (x : A ≃ B) (z : WithTop A) : Tape B where
  has b := (x.symm b : WithTop A) < z
  before b c := (x.symm b : WithTop A) < z ∧ (x.symm c : WithTop A) < z ∧ b < c

/-- A character lies to the left of insertion index r precisely if it occurs
at an index strictly below r in the old sorted output. -/
def leftOf (x : A ≃ B) (i : A) (r : Ordinal.{u}) (b : B) : Prop :=
  ∃ p : Row x i, p.val = b ∧ ptr (p : WithTop (Row x i)) < r

/-- Insert one new character by index, preserving every old comparison. -/
def place (x : A ≃ B) (i : A) (r : Ordinal.{u}) : Tape B where
  has b := (initial x i).has b ∨ b = x i
  before b c := (initial x i).before b c ∨
    (c = x i ∧ leftOf x i r b) ∨
    (b = x i ∧ (initial x i).has c ∧ ¬leftOf x i r c)

/-- Eventual truth before an outer stage. At a successor this checks
the preceding completed row. At the first stage it is false. -/
def settled (z : WithTop A) (P : A → Prop) : Prop :=
  ∃ j : A, (j : WithTop A) < z ∧ ∀ k : A, j ≤ k → (k : WithTop A) < z → P k

/-- Register transitions for insertion sort. The input pointer advances once
per insertion. The scanned list is unchanged inside the inner loop. At
the end marker the final counter is used as an insertion index. -/
def Trace (x : A ≃ B) (count : ∀ i, WithTop (Row x i) → Ordinal.{u}) : Prop :=
  (∀ i, Scan x i (count i) ∧ count i ⊤ ≤ ptr (⊤ : WithTop (Row x i))) ∧
  (∀ z : WithTop A,
    IsLUB (writes z (fun p : A => Order.succ (ptr (p : WithTop A)))) (ptr z) ∧
    (∀ b, (initial x z).has b ↔ settled z (fun i => (place x i (count i ⊤)).has b)) ∧
    (∀ b c, (initial x z).before b c ↔
      settled z (fun i => (place x i (count i ⊤)).before b c))) ∧
  (∀ b, (initial x ⊤).has b) ∧
  ∀ b c, (initial x ⊤).before b c ↔ b < c

/-- One comparison for each previously inserted character, in scan order. -/
abbrev Pairs (x : A ≃ B) :=
  {p : A ×ₗ B // x.symm (ofLex p).2 < (ofLex p).1}

def query (x : A ≃ B) (p : Pairs x) : A × A := (x.symm (ofLex p.val).2, (ofLex p.val).1)

/-- Any other assignment agreeing with the transcript must induce the
same precedence order on the input positions. -/
def Certifies {T : Type u} (x : A ≃ B) (q : T → A × A) : Prop :=
  ∀ y : A ≃ B, (∀ t, x (q t).1 < x (q t).2 ↔ y (q t).1 < y (q t).2) →
    ∀ i j, x i < x j ↔ y i < y j

/-- The full rectangular clock and the actual clock, where the output
characters at stage i are restricted to those at earlier input positions.
The top element ends each row. -/
abbrev Frame (A B : Type u) (k : ℕ) := A ×ₗ ((WithTop B) ×ₗ Fin k)
abbrev Clock (x : A ≃ B) (k : ℕ) :=
  {z : Frame A B k // ∀ b : B, (ofLex (ofLex z).2).1 = (b : WithTop B) → x.symm b < (ofLex z).1}

theorem main :
    ∀ {A B : Type u} [LinearOrder A] [LinearOrder B] [WellFoundedLT A] [WellFoundedLT B]
      [Infinite A] (x : A ≃ B),
    (∃ count, Trace x count) ∧
    Certifies x (query x) ∧
    (∀ (T : Type u) (q : T → A × A), Certifies x q → #A ≤ #T) ∧
    #(Pairs x) = #A ∧
    ∀ k : ℕ, 0 < k →
      typeLT A ≤ typeLT (Clock x k) ∧
      typeLT (Clock x k) ≤ typeLT (Frame A B k) ∧
      typeLT (Pairs x) ≤ typeLT (Clock x k) ∧
      #(Clock x k) = #A ∧
      ((#A).ord = typeLT A →
        typeLT (Pairs x) = typeLT A ∧ typeLT (Clock x k) = typeLT A) := by
  sorry

end
end OMA.S_mo_500566
