import Mathlib

/-!
# The theory of (λ, μ)-fold factorizations of groups

Source: https://arxiv.org/abs/2610.15826, Lemma 3.1
Authors: Donald L. Kreher, Shuxing Li, and Douglas R. Stinson.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

A pair of subsets is a (λ, μ)-fold factorization precisely when the reversed
pair of inverse subsets is, with the two cardinalities interchanged.
-/
namespace OMA.S_arxiv_2610_15826

def reps {G : Type*} [Group G] [DecidableEq G] (S T : Finset G) (g : G) : ℕ :=
  ((S ×ˢ T).filter (fun x => x.1*x.2 = g)).card

def factor {G : Type*} [Group G] [DecidableEq G]
    (S T : Finset G) (s t lam mu : ℕ) : Prop :=
  S.card = s ∧ T.card = t ∧ ∀ g, reps S T g = if g = 1 then mu else lam

theorem main : ∀ (G : Type*) [Group G] [DecidableEq G]
    (S T : Finset G) (s t lam mu : ℕ),
    factor S T s t lam mu ↔
    factor (T.image Inv.inv) (S.image Inv.inv) t s lam mu := by
  sorry
end OMA.S_arxiv_2610_15826