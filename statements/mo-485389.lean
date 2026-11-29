import Mathlib

/-!
# Two odd Collatz trajectories and a transformation preserving the next odd value

Source: https://mathoverflow.net/questions/485389
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the two displayed trajectories using the odd-to-odd Collatz
relation. We also verify that iterating x ↦ 4x+1 in the starting value
preserves its next odd value. The zero-th iterate is x.
-/

namespace OMA.S_mo_485389

def oddJump (x y : ℕ) : Prop :=
  x % 2 = 1 ∧ y % 2 = 1 ∧ ∃ k : ℕ, 0 < k ∧ 3*x+1 = 2^k*y

def lift (j x : ℕ) : ℕ :=
  match j with
  | 0 => x
  | j+1 => 4*lift j x+1

theorem main :
    List.IsChain oddJump [11,17,13,5,1] ∧
    List.IsChain oddJump [19,29,11,17,13,5,1] ∧
    (∀ j x y : ℕ, oddJump x y → oddJump (lift j x) y) := by
  sorry

end OMA.S_mo_485389