import Mathlib

/-!
# Borel's lemma versus its Peano-derivative form in locally convex spaces

Source: MathOverflow question 379467, https://mathoverflow.net/questions/379467

Borel's lemma for Fréchet spaces `V` says:

(i) for every sequence `(v_j)` in `V` there is a smooth `f : ℝ → V` with `f^{(j)}(0) = v_j`
for all `j`.

This fails for general locally convex spaces. The weaker form asked about is:

(ii) for every sequence `(v_j)` in `V` there is a map `f : ℝ → V` such that for every `N`,
`f(t) = ∑_{j ≤ N} t^j / j! • v_j + o(|t^N|)` (the `v_j` are the Peano derivatives of `f` at `0`).

Question: is there a space `V` for which (ii) holds but (i) does not? `main` states that such a
space exists.

Formalization. A space is a real Hausdorff locally convex topological vector space. The
derivative of a curve `f : ℝ → V` at `x` is the limit of the difference quotients
`(t - x)⁻¹ • (f t - f x)` as `t → x` with `t ≠ x`. A smooth curve is recorded together with its
derivatives: `F 0 = f` and `F (j + 1)` is the derivative of `F j` at every point, so every `F j`
is differentiable and in particular continuous, which is smoothness of a curve in a locally convex
space. In (ii), `o(|t^N|)` means that the remainder divided by `|t| ^ N` tends to `0` as `t → 0`
with `t ≠ 0`, and `f 0 = v 0` records the zeroth Peano derivative (the value at `0`).
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_379467

open Filter Topology

/-- `v` is the derivative of the curve `f` at `x`. -/
def HasCurveDeriv {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (f : ℝ → V) (v : V) (x : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (t - x)⁻¹ • (f t - f x)) (𝓝[≠] x) (𝓝 v)

/-- Property (i): every sequence of vectors is the sequence of derivatives at `0` of a smooth
curve `F 0`, whose `j`-th derivative is `F j`. -/
def SmoothBorel (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ F : ℕ → ℝ → V,
    (∀ j : ℕ, ∀ x : ℝ, HasCurveDeriv (F j) (F (j + 1) x) x) ∧ ∀ j : ℕ, F j 0 = v j

/-- Property (ii): every sequence of vectors is the sequence of Peano derivatives at `0` of some
map `f : ℝ → V`. -/
def PeanoBorel (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] : Prop :=
  ∀ v : ℕ → V, ∃ f : ℝ → V, f 0 = v 0 ∧ ∀ N : ℕ,
    Tendsto
      (fun t : ℝ => (|t| ^ N)⁻¹ •
        (f t - ∑ j ∈ Finset.range (N + 1), (t ^ j / (Nat.factorial j : ℝ)) • v j))
      (𝓝[≠] 0) (𝓝 0)

theorem main :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V) (_ : TopologicalSpace V)
      (_ : IsTopologicalAddGroup V) (_ : ContinuousSMul ℝ V) (_ : LocallyConvexSpace ℝ V)
      (_ : T2Space V), PeanoBorel V ∧ ¬ SmoothBorel V := by
  sorry

end OMA.S_mo_379467
