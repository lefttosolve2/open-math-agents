import Mathlib

/-!
# The integer values of a reciprocal gcd sum

Source: https://arxiv.org/abs/2610.10572, Lemma 1, assertion 1
Authors: Jean-Marie De Koninck and Patrick Letendre.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For a finite functional directed graph, every orbit has entered a cycle by
at most n steps, where n is the number of vertices. The displayed repeated
orbit states express this assertion; the connectivity assumption and the
other assertions of the lemma are not needed or formalized here.
-/
namespace OMA.S_arxiv_2610_10572

theorem main : ∀ (V : Type) [Fintype V] (f : V → V) (v : V),
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card V ∧ (f^[i]) v = (f^[j]) v := by
  sorry
end OMA.S_arxiv_2610_10572