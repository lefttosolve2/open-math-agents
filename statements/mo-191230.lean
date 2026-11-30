import Mathlib

/-!
# Reachability in a Markov-driven finite automaton

MathOverflow question 191230 and answer 191239.
https://mathoverflow.net/questions/191230
The positive-transition graph of the product chain gives a finite test for
access to every automaton state. The communicating classes in the test are
the closed classes, since a transient class can be left.
-/

namespace OMA.S_mo_191230

def JointReach {Q G E : Type*} (P : Q → Q → ℝ)
    (label : Q → E) (step : G → E → G) : Q × G → Q × G → Prop :=
  Relation.ReflTransGen fun a b => 0 < P a.1 b.1 ∧ step a.2 (label b.1) = b.2

theorem main :
    ∀ {Q G E : Type*} [Fintype Q] [Fintype G]
      (P : Q → Q → ℝ) (label : Q → E) (step : G → E → G),
      (∀ a : Q × G, ∀ g : G, ∃ q : Q, JointReach P label step a (q, g)) ↔
      (∀ a : Q × G, (∀ b, JointReach P label step a b → JointReach P label step b a) →
        ∀ g : G, ∃ q : Q,
          JointReach P label step a (q, g) ∧ JointReach P label step (q, g) a) := by
  sorry

end OMA.S_mo_191230
