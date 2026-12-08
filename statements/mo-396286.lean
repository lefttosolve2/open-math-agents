import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Topology.Metrizable.Basic

/-!
# MathOverflow 396286: Evolution PDE in dual space — generalization of a result of Gelfand

Source: https://mathoverflow.net/questions/396286
Author: Desura (2021-06-27)

Let `Φ` be a complex Fréchet space with continuous dual `Φ' = WeakDual ℂ Φ` endowed with the
weak-* topology, let `T > 0`, let `A : ℝ → (Φ →L[ℂ] Φ)` be a family of continuous linear
operators such that `t ↦ A t φ` is continuous on `[0, T]` for every `φ : Φ`, with transpose
`A_t* : Φ' → Φ'` given by `⟨A_t* f, φ⟩ = ⟨f, A_t φ⟩`, and let `P ∈ ℂ[X]` be a nonconstant
polynomial of degree `k = P.natDegree ≥ 1`. Assuming that the primal Cauchy problem
`P(∂_t) u(t) = A_t u(t)` on `[0, T]` with initial jet `(∂_t^j u)(t₀) = u₀ j` (`0 ≤ j < k`) is
uniquely solvable in `C^k([0, T], Φ)` for all `t₀ ∈ [0, T]` and `u₀ ∈ Φ^k`, with Cauchy
propagator `Q t₀ t : Φ^k →L[ℂ] Φ^k` continuous in `u₀` for each `t₀, t ∈ [0, T]` and with
`t₀ ↦ Q t₀ 0 u₀` continuous on `[0, T]`, does the formal-adjoint dual Cauchy problem
`P(-∂_t) f(t) = A_t* f(t)` on `[0, T]` with initial jet `(∂_t^j f)(0) = f₀ j` (`0 ≤ j < k`)
admit a unique solution `f ∈ C^k([0, T], Φ')` (in the weak-* topology) for every
`f₀ ∈ (Φ')^k`, depending weak-* continuously and linearly on `f₀` for every fixed `t ∈ [0, T]`?
-/

namespace OMA.S_mo_396286

/-- Strong continuity on `[0, T]` of an operator family `A : ℝ → (Φ →L[ℂ] Φ)`: for every test
vector `φ : Φ`, the trajectory `t ↦ A t φ` is continuous on `[0, T]`. -/
def IsStronglyContinuousFamily {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (T : ℝ) (A : ℝ → Φ →L[ℂ] Φ) : Prop :=
  ∀ φ : Φ, ContinuousOn (fun t : ℝ => A t φ) (Set.Icc 0 T)

/-- The transpose (adjoint) `L* : Φ' → Φ'` of a continuous linear operator `L : Φ →L[ℂ] Φ` on the
weak-* dual `WeakDual ℂ Φ`, satisfying `⟨L* f, φ⟩ = ⟨f, L φ⟩`. -/
noncomputable def dualAdjoint {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (L : Φ →L[ℂ] Φ) (f : WeakDual ℂ Φ) : WeakDual ℂ Φ :=
  WeakDual.toStrongDual.symm ((WeakDual.toStrongDual f).comp L)

/-- Difference-quotient differentiability within `s ⊆ ℝ` at `t` with derivative `v : E` for a
curve `u : ℝ → E` valued in a topological real vector space `E` (such as a Fréchet space `Φ` or
its weak-* dual `WeakDual ℂ Φ`). -/
def HasTVSDerivWithinAt {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (u : ℝ → E) (v : E) (s : Set ℝ) (t : ℝ) : Prop :=
  ContinuousWithinAt u s t ∧
    Filter.Tendsto (fun r : ℝ => (r - t)⁻¹ • (u r - u t)) (nhdsWithin t (s \ {t})) (nhds v)

/-- `u ∈ C^k([0, T], E)` with successive derivatives `D 0, D 1, ..., D k` on `[0, T]`. -/
def HasDerivJet {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (T : ℝ) (k : ℕ) (u : ℝ → E) (D : Fin (k + 1) → ℝ → E) : Prop :=
  (∀ t ∈ Set.Icc 0 T, D 0 t = u t) ∧
    (∀ j : Fin k, ∀ t ∈ Set.Icc 0 T,
      HasTVSDerivWithinAt (D j.castSucc) (D j.succ t) (Set.Icc 0 T) t) ∧
    ContinuousOn (D (Fin.last k)) (Set.Icc 0 T)

/-- Evaluation of the polynomial differential operator `P(∂_t) = ∑_{j=0}^k c_j ∂_t^j` on a
derivative jet `D` of order `k = P.natDegree` at time `t`. -/
noncomputable def evalPolyJet {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P : Polynomial ℂ) (D : Fin (P.natDegree + 1) → ℝ → E) (t : ℝ) : E :=
  ∑ j : Fin (P.natDegree + 1), P.coeff j.1 • D j t

/-- Evaluation of the formal-adjoint polynomial differential operator
`P(-∂_t) = ∑_{j=0}^k (-1)^j c_j ∂_t^j` on a derivative jet `F` of order `k = P.natDegree` at `t`
(for `P(X) = X`, `P(-∂_t) f = A_t* f` is `∂_t f = -A_t* f`; for `P(X) = X^k`, it is
`∂_t^k f = (-1)^k A_t* f`). -/
noncomputable def evalAdjointPolyJet {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P : Polynomial ℂ) (F : Fin (P.natDegree + 1) → ℝ → E) (t : ℝ) : E :=
  ∑ j : Fin (P.natDegree + 1), ((-1 : ℂ) ^ j.1 * P.coeff j.1) • F j t

/-- `u ∈ C^k([0, T], Φ)` (with derivative jet `D`) solves the primal Cauchy problem
`P(∂_t) u(t) = A_t u(t)` on `[0, T]` with Cauchy data `(∂_t^j u)(t₀) = u₀ j` (`0 ≤ j < k`). -/
def IsPrimalCauchySolution {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [Module ℝ Φ]
    [TopologicalSpace Φ] (T : ℝ) (P : Polynomial ℂ) (A : ℝ → Φ →L[ℂ] Φ)
    (t₀ : ℝ) (u₀ : Fin P.natDegree → Φ) (u : ℝ → Φ)
    (D : Fin (P.natDegree + 1) → ℝ → Φ) : Prop :=
  HasDerivJet T P.natDegree u D ∧
    (∀ t ∈ Set.Icc 0 T, evalPolyJet P D t = A t (u t)) ∧
    ∀ j : Fin P.natDegree, D j.castSucc t₀ = u₀ j

/-- Gelfand–Shilov well-posedness of the primal Cauchy problem on `[0, T]` with Cauchy propagator
`Q t₀ t : Φ^k →L[ℂ] Φ^k`: unique `C^k([0, T], Φ)` solvability for all `t₀ ∈ [0, T]` and
`u₀ ∈ Φ^k`, continuous linear dependence on `u₀` via `Q t₀ t`, and continuity of `t₀ ↦ Q t₀ 0 u₀`
on `[0, T]`. -/
def IsPrimalWellPosed {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [Module ℝ Φ]
    [TopologicalSpace Φ] (T : ℝ) (P : Polynomial ℂ) (A : ℝ → Φ →L[ℂ] Φ)
    (Q : ℝ → ℝ → (Fin P.natDegree → Φ) →L[ℂ] (Fin P.natDegree → Φ)) : Prop :=
  (∀ t₀ ∈ Set.Icc 0 T, ∀ u₀ : Fin P.natDegree → Φ,
    ∃ u : ℝ → Φ, ∃ D : Fin (P.natDegree + 1) → ℝ → Φ,
      IsPrimalCauchySolution T P A t₀ u₀ u D ∧
        ∀ t ∈ Set.Icc 0 T, ∀ j : Fin P.natDegree, D j.castSucc t = Q t₀ t u₀ j) ∧
    (∀ t₀ ∈ Set.Icc 0 T, ∀ u₀ : Fin P.natDegree → Φ,
      ∀ u₁ : ℝ → Φ, ∀ D₁ : Fin (P.natDegree + 1) → ℝ → Φ,
        ∀ u₂ : ℝ → Φ, ∀ D₂ : Fin (P.natDegree + 1) → ℝ → Φ,
          IsPrimalCauchySolution T P A t₀ u₀ u₁ D₁ →
            IsPrimalCauchySolution T P A t₀ u₀ u₂ D₂ →
              Set.EqOn u₁ u₂ (Set.Icc 0 T)) ∧
    ∀ u₀ : Fin P.natDegree → Φ, ContinuousOn (fun t₀ : ℝ => Q t₀ 0 u₀) (Set.Icc 0 T)

/-- `f ∈ C^k([0, T], WeakDual ℂ Φ)` (with weak-* derivative jet `F`) solves the dual Cauchy
problem `P(-∂_t) f(t) = A_t* f(t)` on `[0, T]` with initial data `(∂_t^j f)(0) = f₀ j`
(`0 ≤ j < k`). -/
def IsDualCauchySolution {Φ : Type*} [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ]
    (T : ℝ) (P : Polynomial ℂ) (A : ℝ → Φ →L[ℂ] Φ)
    (f₀ : Fin P.natDegree → WeakDual ℂ Φ) (f : ℝ → WeakDual ℂ Φ)
    (F : Fin (P.natDegree + 1) → ℝ → WeakDual ℂ Φ) : Prop :=
  HasDerivJet T P.natDegree f F ∧
    (∀ t ∈ Set.Icc 0 T, evalAdjointPolyJet P F t = dualAdjoint (A t) (f t)) ∧
    ∀ j : Fin P.natDegree, F j.castSucc 0 = f₀ j

/-- Generalization of Gelfand's dual evolution theorem to `P(∂_t) u(t) = A_t u(t)` for every
nonconstant `P ∈ ℂ[X]` on every complex Fréchet space `Φ`: the dual Cauchy problem
`P(-∂_t) f(t) = A_t* f(t)` on `[0, T]` with initial jet `f₀ ∈ (Φ')^k` admits a unique weak-*
`C^k([0, T], Φ')` solution for all `f₀`, given for each fixed `t ∈ [0, T]` by a weak-* continuous
linear solution operator `S t : (Φ')^k →L[ℂ] Φ'`. -/
theorem main :
    ∀ (Φ : Type*) [AddCommGroup Φ] [Module ℂ Φ] [Module ℝ Φ] [IsScalarTower ℝ ℂ Φ]
      [UniformSpace Φ] [IsUniformAddGroup Φ] [ContinuousSMul ℂ Φ]
      [LocallyConvexSpace ℝ Φ] [CompleteSpace Φ] [TopologicalSpace.MetrizableSpace Φ]
      (T : ℝ), 0 < T →
      ∀ (P : Polynomial ℂ), 1 ≤ P.natDegree →
      ∀ (A : ℝ → Φ →L[ℂ] Φ), IsStronglyContinuousFamily T A →
      ∀ (Q : ℝ → ℝ → (Fin P.natDegree → Φ) →L[ℂ] (Fin P.natDegree → Φ)),
        IsPrimalWellPosed T P A Q →
        ∃ S : ℝ → (Fin P.natDegree → WeakDual ℂ Φ) →L[ℂ] WeakDual ℂ Φ,
          ∀ f₀ : Fin P.natDegree → WeakDual ℂ Φ,
            (∃ F : Fin (P.natDegree + 1) → ℝ → WeakDual ℂ Φ,
              IsDualCauchySolution T P A f₀ (fun t : ℝ => S t f₀) F) ∧
            ∀ f₁ : ℝ → WeakDual ℂ Φ,
              ∀ F₁ : Fin (P.natDegree + 1) → ℝ → WeakDual ℂ Φ,
                IsDualCauchySolution T P A f₀ f₁ F₁ →
                  ∀ t ∈ Set.Icc 0 T, f₁ t = S t f₀ := by
  sorry

end OMA.S_mo_396286
