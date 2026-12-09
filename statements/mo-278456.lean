import Mathlib

/-!
# Regular surfaces with boundary and $C^1$ domains

Source: https://mathoverflow.net/questions/278456
Credit: @SirMacke

The question compares two definitions.

* Definition 8.2.1 (Galbis–Maestre, *Vector Analysis Versus Vector Calculus*). Let
  `ℍᵏ = {t ∈ ℝᵏ : t_k ≥ 0}`, `2 ≤ k ≤ n`, and `M ⊆ ℝⁿ` nonempty. `M` is a regular `k`-surface
  with boundary of class `Cᵖ` if every `x ∈ M` lies in `φ(A)` for some injective `Cᵖ` map
  `φ : A ⊆ ℍᵏ → M` such that `φ` sends relatively open subsets of `A` to relatively open
  subsets of `M`, and the partial derivatives `∂_{t_1}φ(t), …, ∂_{t_k}φ(t)` are linearly
  independent at every `t ∈ A`.
* Evans, *PDE*, Appendix C. For `U ⊆ ℝⁿ` open and bounded, `∂U` is `C¹` if every
  `x⁰ ∈ ∂U` has some `r > 0` and a `C¹` function `γ : ℝⁿ⁻¹ → ℝ` such that, after relabeling
  and reorienting the coordinate axes if necessary,
  `U ∩ B(x⁰, r) = {x ∈ B(x⁰, r) : x_n > γ(x_1, …, x_{n-1})}`.

Question: "Are both definitions equivalent? (when k = n and p = 1)".

Reading used here (the source compares definitions of different objects, so the comparison has
to be made precise):
* The domain `U` (open, bounded, nonempty) of Evans' definition is compared with its closure
  `closure U`, the candidate regular `n`-surface with boundary. `U` must be nonempty because
  Definition 8.2.1 requires `M ≠ ∅`; for `U = ∅` the comparison is meaningless.
* The parameter domain `A` is taken relatively open in `ℍᵏ`. Definition 8.2.1 speaks of
  `φ` being of class `Cᵖ` in `A` and of the partial derivatives at every point of `A`; these
  only make sense on such sets. Class `Cᵖ` on `A` is `ContDiffOn ℝ p φ A`, and the partial
  derivatives are those of `fderivWithin ℝ φ A t`.
* "Relabeling and reorienting the coordinate axes" is an orthogonal change of coordinates
  (a linear isometry of `ℝⁿ`). We write `n = m + 1`, so `n ≥ 2` means `m ≥ 1`;
  the first `m` coordinates are indexed by `Fin.castSucc` and the last one is `Fin.last m`.

The second question of the source (a Lipschitz version of Definition 8.2.1) asks for a
definition, not a statement, and is not formalized.
-/

namespace OMA.S_mo_278456

open Set

/-- The closed half-space `ℍᵏ = {t ∈ ℝᵏ : t_k ≥ 0}`, here with `k = m + 1`. -/
def halfSpace (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {t | 0 ≤ t (Fin.last m)}

/-- Definition 8.2.1 of Galbis–Maestre: `M ⊆ ℝⁿ` is a regular `k`-surface with boundary of class
`Cᵖ` (with `k = m + 1`; the source assumes `2 ≤ k ≤ n`). -/
def IsRegularSurfaceWithBoundary (m n : ℕ) (p : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) :
    Prop :=
  M.Nonempty ∧
  ∀ x ∈ M, ∃ (A : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin n)),
    -- `A` is a relatively open subset of `ℍᵏ`
    (∃ O, IsOpen O ∧ A = O ∩ halfSpace m) ∧
    -- `φ : A → M` is injective and of class `Cᵖ` in `A`
    MapsTo φ A M ∧ InjOn φ A ∧ ContDiffOn ℝ p φ A ∧
    -- `x ∈ φ(A)`
    x ∈ φ '' A ∧
    -- relatively open subsets of `A` go to relatively open subsets of `M`
    (∀ B ⊆ A, (∃ O, IsOpen O ∧ B = O ∩ A) → ∃ O', IsOpen O' ∧ φ '' B = O' ∩ M) ∧
    -- the partial derivatives are linearly independent at every point of `A`
    ∀ t ∈ A, LinearIndependent ℝ
      (fun i : Fin (m + 1) => fderivWithin ℝ φ A t (EuclideanSpace.single i (1 : ℝ)))

/-- Evans, Appendix C: the boundary of the open bounded set `U ⊆ ℝⁿ` is `C¹` (with
`n = m + 1`). The linear isometry `L` is the relabeling and reorientation of the axes. -/
def HasC1Boundary (m : ℕ) (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) : Prop :=
  ∀ x₀ ∈ frontier U, ∃ r : ℝ, 0 < r ∧
    ∃ (γ : EuclideanSpace ℝ (Fin m) → ℝ) (L : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (m + 1))),
      ContDiff ℝ 1 γ ∧
      U ∩ Metric.ball x₀ r =
        {x ∈ Metric.ball x₀ r |
          γ (WithLp.toLp 2 (fun i : Fin m => L x (Fin.castSucc i))) < L x (Fin.last m)}

/-- MathOverflow 278456: for `n ≥ 2` and `U ⊆ ℝⁿ` open, bounded and nonempty, `∂U` is `C¹` in
Evans' sense if and only if `closure U` is a regular `n`-surface with boundary of class `C¹`. -/
theorem main :
    ∀ m : ℕ, 1 ≤ m → ∀ U : Set (EuclideanSpace ℝ (Fin (m + 1))),
      IsOpen U → Bornology.IsBounded U → U.Nonempty →
      (HasC1Boundary m U ↔ IsRegularSurfaceWithBoundary m (m + 1) 1 (closure U)) := by
  sorry

end OMA.S_mo_278456
