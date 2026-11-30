import Mathlib

/-!
# Formal matrix rings with the involution property

Source: https://arxiv.org/abs/2610.04709, Lemma 1
Author: Valeriya Kirova.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

An upper triangular two-by-two matrix is an involution exactly when both
of its diagonal entries square to one and rm = -ms. This formalizes the
case in which the two diagonal rings and the bimodule are the same ring;
the paper states the lemma for a general upper triangular formal matrix ring.
-/
namespace OMA.S_arxiv_2610_04709

theorem main : ∀ (R : Type) [Ring R] (r m s : R),
    (!![r,m; 0,s] : Matrix (Fin 2) (Fin 2) R) ^ 2 = 1 ↔
      r*r = 1 ∧ s*s = 1 ∧ r*m = -(m*s) := by
  sorry
end OMA.S_arxiv_2610_04709