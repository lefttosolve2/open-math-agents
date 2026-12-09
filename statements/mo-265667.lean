import Mathlib

/-!
# Is the group $\operatorname{Diff}^1_0(\mathbb R^d)$ connected?

Source: https://mathoverflow.net/questions/265667
Credit: @nlhoahiep

Question, as the source states it: "Is the group
$\operatorname{Diff}^1_0(\mathbb R^d) = \operatorname{Diff}^1(\mathbb R^d) \cap (\operatorname{Id}_{\mathbb R^d} + C^1_0(\mathbb R^d,\mathbb R^d))$
connected? Here
$C^1_0(\mathbb R^d,\mathbb R^d) = \{ f \in C^1(\mathbb R^d,\mathbb R^d) : |f(x)|\to 0,\, |Df(x)| \to 0\text{ as } x \to \infty \}$,
and we equip $\operatorname{Diff}^1_0(\mathbb R^d)$ with the uniform $C^1$-topology."

Conventions (standard readings, none stated otherwise in the source):
* $\mathbb R^d$ is modeled as `E d := EuclideanSpace ℝ (Fin d)` (standard Euclidean norm; any
  equivalent norm on $\mathbb R^d$ yields the same $C^1$-maps, cocompact filter, and uniform
  $C^1$-topology).
* A $C^1$-diffeomorphism of $\mathbb R^d$ is a bijection `toEquiv : E d ≃ E d` such that both
  `toEquiv` and `toEquiv.symm` satisfy `ContDiff ℝ 1`.
* The decay conditions $|f(x)| \to 0$ and $|Df(x)| \to 0$ as $x \to \infty$ for $f = \varphi - \operatorname{Id}$
  are encoded as `Filter.Tendsto` along `Filter.cocompact (E d)` to `nhds 0`, using the Fréchet
  derivative `fderiv ℝ (fun x => toEquiv x - x)` with the operator norm on `E d →L[ℝ] E d`.
  (Since `toEquiv` is `ContDiff ℝ 1`, `fun x => toEquiv x - x` is `ContDiff ℝ 1` and everywhere
  differentiable, so `fderiv ℝ` is its genuine derivative everywhere.)
* The uniform $C^1$-topology on `Diff1Zero d` is defined via `TopologicalSpace.induced` along the
  embedding `φ ↦ (φ - id, D(φ - id))` into
  `ZeroAtInftyContinuousMap (E d) (E d) × ZeroAtInftyContinuousMap (E d) (E d →L[ℝ] E d)`, where
  each factor carries its supremum-norm topology.
* Connectedness of the topological group is stated as `ConnectedSpace (Diff1Zero d)` (forgetting
  the group operations, which do not affect connectedness).
* Dimension `d` ranges over `ℕ`; for `d = 0`, `Diff1Zero 0` is a singleton and trivially
  connected, so quantifying over `d : ℕ` is equivalent to `d ≥ 1`.

`main` states the positive answer.
-/

namespace OMA.S_mo_265667

/-- Euclidean space `ℝᵈ`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The space `Diff¹₀(ℝᵈ)` of `C¹`-diffeomorphisms `φ` of `ℝᵈ` such that
`φ - id ∈ C¹₀(ℝᵈ, ℝᵈ)`. -/
structure Diff1Zero (d : ℕ) where
  toEquiv : E d ≃ E d
  contDiff_toFun : ContDiff ℝ 1 toEquiv
  contDiff_invFun : ContDiff ℝ 1 toEquiv.symm
  tendsto_sub_zero : Filter.Tendsto (fun x => toEquiv x - x) (Filter.cocompact (E d)) (nhds 0)
  tendsto_fderiv_sub_zero :
    Filter.Tendsto (fderiv ℝ (fun x => toEquiv x - x)) (Filter.cocompact (E d)) (nhds 0)

/-- Embeds `Diff¹₀(ℝᵈ)` into `C₀(ℝᵈ, ℝᵈ) × C₀(ℝᵈ, ℝᵈ →L[ℝ] ℝᵈ)` via `φ ↦ (φ - id, D(φ - id))`. -/
noncomputable def Diff1Zero.toC0Pair {d : ℕ} (φ : Diff1Zero d) :
    ZeroAtInftyContinuousMap (E d) (E d) ×
      ZeroAtInftyContinuousMap (E d) (E d →L[ℝ] E d) :=
  ( { toFun := fun x => φ.toEquiv x - x
      continuous_toFun := (φ.contDiff_toFun.sub contDiff_id).continuous
      zero_at_infty' := φ.tendsto_sub_zero },
    { toFun := fderiv ℝ (fun x => φ.toEquiv x - x)
      continuous_toFun := (φ.contDiff_toFun.sub contDiff_id).continuous_fderiv one_ne_zero
      zero_at_infty' := φ.tendsto_fderiv_sub_zero } )

/-- The uniform `C¹`-topology on `Diff¹₀(ℝᵈ)`. -/
noncomputable instance instTopologicalSpaceDiff1Zero (d : ℕ) : TopologicalSpace (Diff1Zero d) :=
  TopologicalSpace.induced Diff1Zero.toC0Pair inferInstance

theorem main : ∀ d : ℕ, ConnectedSpace (Diff1Zero d) := by
  sorry

end OMA.S_mo_265667
