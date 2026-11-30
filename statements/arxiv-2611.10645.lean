import Mathlib

/-!
# Automorphism of reduced finitary power monoids

Source: https://arxiv.org/abs/2611.10645, Lemma 3.1(2)
Authors: Yongjie Peng and Guixin Deng.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For a finite subset of a commutative cancellative monoid, its correlation
count at z is unchanged by translation. We use additive notation; the other
parts of Lemma 3.1 are not included.
-/
namespace OMA.S_arxiv_2611_10645

def correlation {H : Type} [AddCancelCommMonoid H] [DecidableEq H]
    (z : H) (A : Finset H) : ℕ := (A.filter fun x => z+x ∈ A).card

theorem main : ∀ (H : Type) [AddCancelCommMonoid H] [DecidableEq H]
    (z y : H) (A : Finset H),
    correlation z (A.image (fun x => y+x)) = correlation z A := by
  sorry
end OMA.S_arxiv_2611_10645