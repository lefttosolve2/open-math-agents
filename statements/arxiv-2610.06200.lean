import Mathlib

/-!
# Reversible rings and quasi-idempotent elements

Source: https://arxiv.org/abs/2610.06200, Theorem 2.6
Author: Vivek Bhabani Lama.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

An element e is quasi-idempotent if e² = ke for some central unit k. An
associative unital ring is reversible exactly when quasi-idempotence of ab
implies quasi-idempotence of ba for all a and b. Multiplication is not
assumed commutative.
-/
namespace OMA.S_arxiv_2610_06200

def quasi {R : Type} [Ring R] (e : R) : Prop :=
  ∃ k : R, IsUnit k ∧ (∀ r : R, k*r = r*k) ∧ e*e = k*e

theorem main : ∀ (R : Type) [Ring R],
    (∀ a b : R, a*b = 0 → b*a = 0) ↔
    (∀ a b : R, quasi (a*b) → quasi (b*a)) := by
  sorry
end OMA.S_arxiv_2610_06200