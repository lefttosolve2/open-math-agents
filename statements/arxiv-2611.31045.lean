import Mathlib

open scoped BigOperators

/-!
# Energy of a difference of finite signed measures

Source: https://arxiv.org/abs/2611.31045, Lemma A.4, Steven Finch.

This is Lemma A.4 for finitely supported signed measures in Euclidean space.
The real weights describe the measures on a common finite support, so each
integral in the energy identity becomes a finite sum.
-/

namespace OMA.S_arxiv_2611_31045

noncomputable def potential {ι : Type} [Fintype ι] {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (w : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, w j * dist (x i) (x j)

noncomputable def energy {ι : Type} [Fintype ι] {d : ℕ} (x : ι → EuclideanSpace ℝ (Fin d))
    (w : ι → ℝ) : ℝ :=
  ∑ i, w i * potential x w i

theorem main : ∀ (ι : Type) [Fintype ι] (d : ℕ) (x : ι → EuclideanSpace ℝ (Fin d))
    (u v : ι → ℝ),
    energy x u = energy x v + 2 * (∑ i, (u i - v i) * potential x v i) +
      energy x (fun i => u i - v i) := by
  sorry

end OMA.S_arxiv_2611_31045