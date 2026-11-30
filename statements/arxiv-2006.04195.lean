import Mathlib

/-!
# Structure constants in a Killing-orthonormal basis

Maciej Bocheński and Aleksy Tralle,
*On locally homogeneous pseudo-Riemannian compact Einstein manifolds*, Lemma 3.
https://arxiv.org/abs/2006.04195

For a compact semisimple real Lie algebra, fix a basis orthonormal for the
negative Killing form. For each basis vector the sum of the squared structure
constants equals the sum of the squared bracket lengths, which equals its
negative Killing squared length, namely one. The orthonormal basis supplies
the positive-definiteness condition on the negative Killing form.
-/

namespace OMA.S_arxiv_2006_04195

open scoped BigOperators

noncomputable def negativeKilling (L : Type*) [LieRing L] [LieAlgebra ℝ L] :
    LinearMap.BilinForm ℝ L :=
  -killingForm ℝ L

theorem main : ∀ {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    {c : ℕ} (b : Module.Basis (Fin c) ℝ L),
    (∀ j k, negativeKilling L (b j) (b k) = if j = k then 1 else 0) →
    ∀ i : Fin c,
    let B := negativeKilling L
    let s := ∑ j, ∑ k, (B ⁅b i, b j⁆ (b k)) ^ 2
    let t := ∑ j, B ⁅b i, b j⁆ ⁅b i, b j⁆
    s = t ∧ t = B (b i) (b i) ∧ B (b i) (b i) = 1 := by
  sorry

end OMA.S_arxiv_2006_04195
