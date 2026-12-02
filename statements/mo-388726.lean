import Mathlib

/-!
# Deciding equality of total computable functions

Source: https://mathoverflow.net/questions/388726

The inputs to the proposed decision procedure are programs for functions from the natural
numbers to the natural numbers, with a promise that both programs are total. The procedure must terminate and decide whether their outputs agree on every input.
Its behavior is unconstrained for pairs outside that promise.
-/

namespace OMA.S_mo_388726

open Nat.Partrec Nat.Partrec.Code

theorem main : ∃ test : Code × Code →. Bool, Partrec test ∧
    ∀ p q : Code, (∀ n, (eval p n).Dom) → (∀ n, (eval q n).Dom) →
      ((test (p, q)).Dom ∧ (true ∈ test (p, q) ↔ eval p = eval q)) := by
  sorry

end OMA.S_mo_388726
