import Mathlib

/-!
# A sharp discrete Sobolev inequality

Source: https://arxiv.org/abs/2610.19010, Lemma 5
Authors: Raul Hindov, Shahaf Nitzan, Jan-Fredrik Olsen, Eskil Rydhe.
Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the normalized rising-factorial polynomials rₖ(x) = ∏(x+j)/k!,
1 ≤ j ≤ k, we have rₖ(0)=1 and the backward difference
rₖ₊₁(x)-rₖ₊₁(x-1)=rₖ(x).
-/
namespace OMA.S_arxiv_2610_19010

noncomputable def r (k : ℕ) (x : ℝ) : ℝ :=
  (∏ i ∈ Finset.range k, (x + (i : ℝ) + 1)) / (k.factorial : ℝ)

theorem main : ∀ k : ℕ, r k 0 = 1 ∧ ∀ x : ℝ,
    r (k+1) x - r (k+1) (x-1) = r k x := by
  sorry
end OMA.S_arxiv_2610_19010