import Mathlib

/-!
# Counting words of a fixed length in a language given by a grammar

Source: https://mathoverflow.net/questions/162186

The reduction uses a right-linear grammar, represented by its nondeterministic
automaton, with one length-n branch per clause. A branch accepts precisely the
assignments falsifying its clause. Counting distinct accepted words therefore
recovers the number of satisfying assignments, and length-n universality
recovers unsatisfiability. The same reductions apply to context-free grammars.
-/

namespace OMA.S_mo_162186

open Finset

abbrev State (m n : ℕ) := Fin m × Fin (n + 1)

abbrev CNF (m n : ℕ) := Fin m → Fin n → Bool → Bool

def rejectsClause {m n : ℕ} (f : CNF m n) (j : Fin m) (a : Fin n → Bool) : Prop :=
  ∀ i, f j i (a i) = false

def satisfies {m n : ℕ} (f : CNF m n) (a : Fin n → Bool) : Prop :=
  ∀ j, ∃ i, f j i (a i) = true

def rejectedMachine {m n : ℕ} (f : CNF m n) : NFA Bool (State m n) where
  start := {s | s.2.val = 0}
  accept := {s | s.2.val = n}
  step s bit := {t | t.1 = s.1 ∧ t.2.val = s.2.val + 1 ∧
    ∃ h : s.2.val < n, f s.1 ⟨s.2.val, h⟩ bit = false}

theorem main : ∀ (m n : ℕ) (f : CNF m n),
    (∀ a : Fin n → Bool, List.ofFn a ∈ (rejectedMachine f).accepts ↔
      ∃ j, rejectsClause f j a) ∧
    (Nat.card {a : Fin n → Bool // List.ofFn a ∈ (rejectedMachine f).accepts} +
      Nat.card {a : Fin n → Bool // satisfies f a} = 2 ^ n) ∧
    ((∀ a : Fin n → Bool, List.ofFn a ∈ (rejectedMachine f).accepts) ↔
      ¬ ∃ a : Fin n → Bool, satisfies f a) := by
  sorry

end OMA.S_mo_162186
