import Mathlib

/-!
# Up or down at every integer

Source: https://arxiv.org/abs/2611.20344, Lemma 2.1(f)
Author: Oleg Vasilyev.
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The upward and downward steps are the ceilings of 3x/2 and x/2. Lemma 2.1(f)
states that adding 2m to a positive input adds 3m and m to the respective steps.
-/
namespace OMA.S_arxiv_2611_20344

def up (x : ℕ) : ℕ := (3*x+1)/2
def down (x : ℕ) : ℕ := (x+1)/2

theorem main : ∀ x m : ℕ, 1 ≤ x →
    up (x+2*m) = up x + 3*m ∧ down (x+2*m) = down x + m := by
  sorry
end OMA.S_arxiv_2611_20344