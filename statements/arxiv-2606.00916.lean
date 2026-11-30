import Mathlib

/-!
# Algebraic properties of overflow semirings

Source: https://arxiv.org/abs/2606.00916, Lemma 1.2
Author: Peyman Nasehpour.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

On the disjoint union of an additive commutative monoid A and a join
semilattice L, overflow addition uses A's addition on A, L's join on L,
and returns the L argument on mixed pairs. It is associative, commutative,
and has A's zero as identity. These assumptions are weaker than the paper's
positive information algebra assumptions and do not require disjointness.
-/
namespace OMA.S_arxiv_2606_00916

def overflowAdd {A L : Type} [AddCommMonoid A] [SemilatticeSup L] : A ⊕ L → A ⊕ L → A ⊕ L
  | Sum.inl a, Sum.inl b => Sum.inl (a+b)
  | Sum.inl a, Sum.inr b => Sum.inr b
  | Sum.inr a, Sum.inl b => Sum.inr a
  | Sum.inr a, Sum.inr b => Sum.inr (a ⊔ b)

theorem main : ∀ (A L : Type) [AddCommMonoid A] [SemilatticeSup L],
    (∀ x y z : A ⊕ L, overflowAdd (overflowAdd x y) z = overflowAdd x (overflowAdd y z)) ∧
    (∀ x y : A ⊕ L, overflowAdd x y = overflowAdd y x) ∧
    (∀ x : A ⊕ L, overflowAdd (Sum.inl 0) x = x ∧ overflowAdd x (Sum.inl 0) = x) := by
  sorry
end OMA.S_arxiv_2606_00916