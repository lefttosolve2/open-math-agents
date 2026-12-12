import Mathlib

/-!
# Quantum surreal numbers with moves labelled by their destinations

Source https://mathoverflow.net/questions/369918 by IS4
Credit @0u-Y

We give one construction using Ruleset D of Dorbec and Mhalla,
*Toward Quantum Combinatorial Games*, §3, https://arxiv.org/abs/1701.02193.
Both positions and moves can be in superposition. The result is specific
to the move labels below. No claim about other quantizations or a larger
ordered field is intended.

The construction takes forms as inputs. The last example shows why this
matters: replacing zero by the equal form {-1 | 1} in a superposition with
+1 changes the result. Labels 0, 1, 2 and 3 are respectively zero, plus
one, minus one and the alternative form of zero. Thus a construction on
values would require a choice of representatives or a different rule.

An arena is any set of normal-play game forms closed under taking options.
Ordinal ranks certify well-foundedness, allowing infinite branching and
transfinite birthdays. The edge index is true for Left and false for Right.
For either player, label a classical move by the resulting position. Thus
a label is legal at a realization exactly when that realization has the
given option, and it always produces that option when legal.

In a quantum position `superp s`, select any finite nonempty set of labels
each legal in some realization. Ruleset D includes one-label moves. Taking
all successful results on all realizations gives exactly the selected set,
so the predicate `Move` describes the full quantum transition rule.

In the ordinary game `merged s` both players get the union of their
respective option sets over all members of s, followed by ordinary play.
In particular `basic a` recovers a itself. Empty sets play no role in the
claimed class and are inert as auxiliary positions.

`Conway` is the recursion for game comparison ≤. Equivalence means ≤ in both
directions. A classical form is a number if at every follower, including
itself, all Left options are strictly below all Right options.

The theorem identifies the value of every finite nonempty superposition
of number forms with its ordinary merged game. It lies between the least
and greatest constituents. Singletons preserve and reflect comparison,
yet some superpositions are incomparable with an ordinary number.
-/

namespace OMA.S_mo_369918

universe u
open Ordinal

structure Arena (α : Type u) where
  edge : Bool → α → α → Prop
  rank : α → Ordinal.{u}
  drops : ∀ {b x y}, edge b x y → rank y < rank x

variable {α : Type u}

abbrev Pos (α : Type u) := Bool × Finset α

def basic (a : α) : Pos α := (false, {a})
def merged (s : Finset α) : Pos α := (false, s)
def superp (s : Finset α) : Pos α := (true, s)

def Move (G : Arena α) (b : Bool) (x y : Pos α) : Prop :=
  y.1 = x.1 ∧ y.2.Nonempty ∧ (x.1 = false → y.2.card = 1) ∧
    ∀ a ∈ y.2, ∃ c ∈ x.2, G.edge b c a

def Conway (G : Arena α) (R : Pos α → Pos α → Prop) : Prop :=
  ∀ x y, R x y ↔ (∀ l, Move G true x l → ¬ R y l) ∧
    (∀ r, Move G false y r → ¬ R r x)

def Number (G : Arena α) (R : Pos α → Pos α → Prop) (a : α) : Prop :=
  ∀ c, Relation.ReflTransGen (fun x y => ∃ b, G.edge b x y) a c →
    ∀ l r, G.edge true c l → G.edge false c r →
      R (basic l) (basic r) ∧ ¬ R (basic r) (basic l)

def Richer (G : Arena α) (R : Pos α → Pos α → Prop) : Prop :=
  ∃ (z : α) (s : Finset α), Number G R z ∧ s.Nonempty ∧ (∀ a ∈ s, Number G R a) ∧
    ¬ R (superp s) (basic z) ∧ ¬ R (basic z) (superp s)

theorem main :
    ∀ {A : Type u} (G : Arena A),
      (∃! R, Conway G R) ∧
      (∀ R, Conway G R →
        (∀ x, R x x) ∧
        (∀ x y z, R x y → R y z → R x z) ∧
        (∀ a c, Number G R a → Number G R c →
          (R (basic a) (basic c) ∨ R (basic c) (basic a)) ∧
          (R (superp {a}) (superp {c}) ↔ R (basic a) (basic c))) ∧
        (∀ s : Finset A, s.Nonempty → (∀ a ∈ s, Number G R a) →
          R (superp s) (merged s) ∧ R (merged s) (superp s) ∧
          ∃ m ∈ s, ∃ M ∈ s,
            R (basic m) (superp s) ∧ R (superp s) (basic M) ∧
            ∀ a ∈ s, R (basic m) (basic a) ∧ R (basic a) (basic M))) ∧
      (∃ H : Arena (Fin 3), ∀ R, Conway H R → Richer H R) ∧
      (∃ H : Arena (Fin 4), ∀ R, Conway H R →
        (∀ x, Number H R x) ∧
        R (basic 0) (basic 3) ∧ R (basic 3) (basic 0) ∧
        ¬ R (superp {0, 1}) (superp {3, 1})) := by
  sorry

end OMA.S_mo_369918
