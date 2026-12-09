import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_51819

/-!
# MathOverflow #51819
"Can lattice join be an element of residuated pair?"

We formalize classic algebraic lattices `(L, ∨, ∧)` with the standard partial order
`a ≤ b ↔ a ∧ b = a` (equivalently `a ∨ b = b`) and strict order `a < b ↔ a ≤ b ∧ a ≠ b`,
using only `Mathlib.Logic.Equiv.Defs`.

We resolve both the main question (for both the standard lattice order `≤` and the
literal strict order `<`) and the Edit question (whether every lattice admits a right
adjoint to meet `∧`):
1. Under `≤`, a classic lattice admits a binary operation `/` with
   `(x ∨ y) ≤ z ↔ x ≤ (y / z)` if and only if the lattice is trivial (`∀ a b, a = b`).
   In particular, no nontrivial lattice admits a right adjoint to join.
2. Under strict `<`, a finite classic lattice admits `/` with
   `(x ∨ y) < z ↔ x < (y / z)` if and only if it is linearly ordered (a chain);
   in particular, nontrivial finite examples exist (e.g. the 2-element chain).
3. For meet `∧`, every classic lattice admitting a right adjoint `→` with
   `(x ∧ y) ≤ z ↔ x ≤ (y → z)` must be distributive; consequently, not every lattice
   admits a meet adjoint (witnessed by the 5-element diamond lattice `M₃`), whereas
   nontrivial finite lattices admitting one exist (e.g. the 2-element chain).
-/

/-- A classic algebraic lattice `(α, join, meet)` satisfying commutativity,
    associativity, idempotence, and absorption for both operations. -/
structure ClassicLattice (α : Type) where
  join : α → α → α
  meet : α → α → α
  join_comm : ∀ a b, join a b = join b a
  join_assoc : ∀ a b c, join (join a b) c = join a (join b c)
  join_idem : ∀ a, join a a = a
  meet_comm : ∀ a b, meet a b = meet b a
  meet_assoc : ∀ a b c, meet (meet a b) c = meet a (meet b c)
  meet_idem : ∀ a, meet a a = a
  join_absorb_meet : ∀ a b, join a (meet a b) = a
  meet_absorb_join : ∀ a b, meet a (join a b) = a

/-- The standard partial order of a classic lattice: `a ≤ b` iff `a ∧ b = a`. -/
def ClassicLattice.le {α : Type} (L : ClassicLattice α) (a b : α) : Prop :=
  L.meet a b = a

/-- The strict order induced by the standard partial order: `a < b` iff `a ≤ b ∧ a ≠ b`. -/
def ClassicLattice.lt {α : Type} (L : ClassicLattice α) (a b : α) : Prop :=
  L.le a b ∧ a ≠ b

/-- Right adjoint (residuated pair) for lattice join under `≤`:
    `(x ∨ y) ≤ z ↔ x ≤ (y / z)`. -/
def ClassicLattice.HasJoinAdjoint {α : Type} (L : ClassicLattice α) : Prop :=
  ∃ div : α → α → α, ∀ x y z : α, L.le (L.join x y) z ↔ L.le x (div y z)

/-- Strict Galois equivalence for lattice join under `<`:
    `(x ∨ y) < z ↔ x < (y / z)`. -/
def ClassicLattice.HasStrictJoinAdjoint {α : Type} (L : ClassicLattice α) : Prop :=
  ∃ div : α → α → α, ∀ x y z : α, L.lt (L.join x y) z ↔ L.lt x (div y z)

/-- Right adjoint (Heyting implication) for lattice meet under `≤`:
    `(x ∧ y) ≤ z ↔ x ≤ (y → z)`. -/
def ClassicLattice.HasMeetAdjoint {α : Type} (L : ClassicLattice α) : Prop :=
  ∃ imp : α → α → α, ∀ x y z : α, L.le (L.meet x y) z ↔ L.le x (imp y z)

/-- A lattice is linearly ordered (a chain) if every pair of elements is comparable. -/
def ClassicLattice.IsLinear {α : Type} (L : ClassicLattice α) : Prop :=
  ∀ a b : α, L.le a b ∨ L.le b a

/-- A lattice is distributive if meet distributes over join. -/
def ClassicLattice.IsDistributive {α : Type} (L : ClassicLattice α) : Prop :=
  ∀ a b c : α, L.meet a (L.join b c) = L.join (L.meet a b) (L.meet a c)

/-- Main theorem (MathOverflow #51819): complete resolution of join-residuatedness
    (under both `≤` and `<`) and meet-residuatedness in classic lattices. -/
theorem main :
    (∀ (α : Type) (L : ClassicLattice α),
      L.HasJoinAdjoint ↔ (∀ a b : α, a = b)) ∧
    (∀ (n : Nat) (L : ClassicLattice (Fin n)),
      L.HasStrictJoinAdjoint ↔ L.IsLinear) ∧
    (∃ (L : ClassicLattice (Fin 2)), L.HasStrictJoinAdjoint) ∧
    (∀ (α : Type) (L : ClassicLattice α),
      L.HasMeetAdjoint → L.IsDistributive) ∧
    (∃ (n : Nat) (L : ClassicLattice (Fin n)), ¬ L.HasMeetAdjoint) ∧
    (∃ (L : ClassicLattice (Fin 2)), L.HasMeetAdjoint) := by
  sorry

end OMA.S_mo_51819
