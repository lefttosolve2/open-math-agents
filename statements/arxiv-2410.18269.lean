import Mathlib

/-!
# Diameter of the weighted spanning tree WST^{β_n}(K_n) for β_n = n^α, 1 < α < 4/3

Source: https://arxiv.org/abs/2410.18269
-- Credit: @max-otc

Claim (conjecture in the abstract): for `β_n = n^α` with `1 < α < 4/3`, the typical diameter
of `WST^{β_n}(K_n)` has an exponent strictly between `1/3` and `1/2`.

Model: `U_e` are i.i.d. `Unif[0,1]` for the edges `e` of `K_n`, and the conductances are
`exp(-β_n U_e)`. Given `U`, `WST^{β}(K_n)` is the random spanning tree of `K_n` that takes
each spanning tree `T` with probability proportional to `∏_{e ∈ T} exp(-β U_e)`.

Conventions (my reading):
* Vertices are `Fin n`. The `U` family is indexed by all of `Sym2 (Fin n)`. The diagonal
  entries are never used, so they do not affect the law.
* Spanning trees of `K_n` are the `T : SimpleGraph (Fin n)` with `T.IsTree`.
* "Typical diameter has exponent `γ`" is read as: for every `ε > 0`, with probability tending
  to `1` as `n → ∞`, `n^(γ-ε) ≤ diam ≤ n^(γ+ε)`. The probability is over both `U` and the tree.
* The conjecture is read as: for every `α ∈ (1, 4/3)` such an exponent `γ` exists and
  satisfies `1/3 < γ < 1/2`.
-/

namespace OMA.S_arxiv_2410_18269

open scoped Classical

/-- Law of the i.i.d. `Unif[0,1]` family `(U_e)` indexed by the edges of `K_n`. -/
noncomputable def uniformLaw (n : ℕ) : MeasureTheory.Measure (Sym2 (Fin n) → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Sym2 (Fin n) => MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- Weight `∏_{e ∈ T} exp(-β U_e)` of a graph `T` on `Fin n`. -/
noncomputable def treeWeight (n : ℕ) (β : ℝ) (U : Sym2 (Fin n) → ℝ)
    (T : SimpleGraph (Fin n)) : ℝ :=
  ∏ e ∈ T.edgeFinset, Real.exp (-β * U e)

/-- Given `U`, the probability that the weighted spanning tree `WST^β(K_n)` satisfies `P`. -/
noncomputable def condProb (n : ℕ) (β : ℝ) (U : Sym2 (Fin n) → ℝ)
    (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  (∑ T ∈ Finset.univ.filter (fun T : SimpleGraph (Fin n) => T.IsTree ∧ P T),
      treeWeight n β U T) /
    (∑ T ∈ Finset.univ.filter (fun T : SimpleGraph (Fin n) => T.IsTree),
      treeWeight n β U T)

/-- Annealed probability (over `U` and over the tree) that `WST^β(K_n)` satisfies `P`. -/
noncomputable def wstProb (n : ℕ) (β : ℝ) (P : SimpleGraph (Fin n) → Prop) : ℝ :=
  ∫ U, condProb n β U P ∂(uniformLaw n)

theorem main :
    ∀ α : ℝ, 1 < α → α < 4 / 3 →
      ∃ γ : ℝ, 1 / 3 < γ ∧ γ < 1 / 2 ∧
        ∀ ε : ℝ, 0 < ε →
          Filter.Tendsto
            (fun n : ℕ =>
              wstProb n ((n : ℝ) ^ α)
                (fun T => (n : ℝ) ^ (γ - ε) ≤ (T.diam : ℝ) ∧
                  (T.diam : ℝ) ≤ (n : ℝ) ^ (γ + ε)))
            Filter.atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2410_18269
