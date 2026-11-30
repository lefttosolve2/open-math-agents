import Mathlib

/-!
# Perfect squares in reciprocal-sum sequences

Source: https://arxiv.org/abs/2610.00765, Lemma 2.2, coprimality assertion
Authors: Mateo Matijasevick, Santiago Rodríguez, Gregorio Salazar.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The lemma's first assertion says that one step of the recurrence
(u,v) ↦ (u²+v²,uv) preserves coprimality; hence no cancellation occurs.
The remaining assertions about distinct iterates and their prime factors
are not included.
-/
namespace OMA.S_arxiv_2610_00765

theorem main : ∀ u v : ℕ, Nat.Coprime u v → Nat.Coprime (u^2 + v^2) (u*v) := by
  sorry
end OMA.S_arxiv_2610_00765