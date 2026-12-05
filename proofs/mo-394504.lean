import OMAStatements.S_mo_394504
import Mathlib

namespace Mo394504

theorem part1 {X : Type*} [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
    Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
  have hug : IsUniformAddGroup D :=
    IsUniformInducing.isUniformAddGroup D.subtype (isUniformInducing_val (D : Set X))
  have hdense : DenseRange (D.subtypeL : D → X) := hD.denseRange_val
  have hui : IsUniformInducing (D.subtypeL : D → X) := isUniformInducing_val (D : Set X)
  constructor
  · intro f g hfg
    apply ContinuousLinearMap.coeFn_injective
    refine Continuous.ext_on hD f.continuous g.continuous ?_
    intro x hx
    exact congrArg (fun h : D →L[ℝ] ℝ => h ⟨x, hx⟩) hfg
  · intro g
    refine ⟨g.extend D.subtypeL, ?_⟩
    ext x
    exact ContinuousLinearMap.extend_eq g hdense hui x

theorem part2 {X : Type*} [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (D : Set X) (hD : Dense D) :
    Function.Injective (fun (f : Submodule.span ℝ D →L[ℝ] ℝ) (x : D) =>
      f ⟨x, Submodule.subset_span x.property⟩) ∧
    Set.range (fun (f : Submodule.span ℝ D →L[ℝ] ℝ) (x : D) =>
      f ⟨x, Submodule.subset_span x.property⟩)
      = Set.range (fun f : X →L[ℝ] ℝ => fun x : D => f x) := by
  constructor
  · intro f g hfg
    apply ContinuousLinearMap.coe_injective
    apply LinearMap.ext_on (Submodule.span_span_coe_preimage (R := ℝ) (s := D))
    intro z hz
    have h1 := congrFun hfg ⟨z.1, hz⟩
    exact h1
  · ext φ
    constructor
    · rintro ⟨f, rfl⟩
      have hS : Dense ((Submodule.span ℝ D : Submodule ℝ X) : Set X) :=
        hD.mono Submodule.subset_span
      obtain ⟨F, hF⟩ := (part1 (Submodule.span ℝ D) hS).2 f
      refine ⟨F, ?_⟩
      funext x
      have h2 := congrArg (fun h : Submodule.span ℝ D →L[ℝ] ℝ =>
        h ⟨x, Submodule.subset_span x.property⟩) hF
      exact h2
    · rintro ⟨F, rfl⟩
      exact ⟨F.comp (Submodule.span ℝ D).subtypeL, rfl⟩

end Mo394504

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := fun _ _ _ _ _ _ _ _ _ => ⟨fun D hD => Mo394504.part1 D hD, fun D hD => Mo394504.part2 D hD⟩
