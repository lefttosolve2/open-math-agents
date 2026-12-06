import OMAStatements.S_mo_394504

/-!
# Proof for MathOverflow 394504

Proves both parts of `OMA.S_mo_394504.main`:
1. If `D` is a dense linear subspace of `X`, restriction `f ↦ f.comp D.subtypeL` is a bijection
   from `X →L[ℝ] ℝ` to `D →L[ℝ] ℝ` by uniqueness of continuous extensions (`Continuous.ext_on`)
   and uniform extension (`ContinuousLinearMap.extend`).
2. For any dense subset `D ⊆ X`, restriction to `D` is injective on `(Submodule.span ℝ D) →L[ℝ] ℝ`
   by linearity (`Submodule.span_induction`), and its range equals the set of restrictions of
   ambient functionals `X →L[ℝ] ℝ` by applying (1) to `Submodule.span ℝ D`.
-/

namespace OMA.P_mo_394504

open Topology OMA.S_mo_394504

private lemma dense_submodule_bijective
    (X : Type*) [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X]
    (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
    Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
  constructor
  · intro f₁ f₂ hcomp
    have heq : Set.EqOn f₁ f₂ (D : Set X) :=
      fun y hy => congrArg (fun h => h ⟨y, hy⟩) hcomp
    exact DFunLike.coe_injective (Continuous.ext_on hD f₁.continuous f₂.continuous heq)
  · intro g
    let e : D →L[ℝ] X := D.subtypeL
    have he_dense : DenseRange e :=
      denseRange_iff_closure_range.mpr (by simpa [e, Subtype.range_coe_subtype] using hD.closure_eq)
    have he_ind : IsUniformInducing e := ⟨rfl⟩
    have : IsUniformAddGroup ↥D :=
      ⟨he_ind.uniformContinuous_iff.mpr
        ((uniformContinuous_subtype_val.comp uniformContinuous_fst).sub
          (uniformContinuous_subtype_val.comp uniformContinuous_snd))⟩
    refine ⟨g.extend e, ?_⟩
    ext y
    exact g.extend_eq he_dense he_ind y

theorem solution_main : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  refine ⟨fun D hD => dense_submodule_bijective X D hD, fun D hD => ?_⟩
  let S := Submodule.span ℝ D
  let value (f : S →L[ℝ] ℝ) (x : D) := f ⟨x, Submodule.subset_span x.property⟩
  have hS_dense : Dense (S : Set X) := hD.mono Submodule.subset_span
  constructor
  · intro f₁ f₂ hval
    ext y
    have hall : ∀ z : X, ∀ hz : z ∈ S, f₁ ⟨z, hz⟩ = f₂ ⟨z, hz⟩ := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx => exact congrArg (fun φ => φ ⟨x, hx⟩) hval
      | zero => exact (map_zero f₁).trans (map_zero f₂).symm
      | add x y hx hy ihx ihy =>
        have h1 : (⟨x + y, S.add_mem hx hy⟩ : S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [h1, map_add, map_add, ihx, ihy]
      | smul c x hx ihx =>
        have h1 : (⟨c • x, S.smul_mem c hx⟩ : S) = c • ⟨x, hx⟩ := rfl
        rw [h1, map_smul, map_smul, ihx]
    exact hall y.1 y.2
  · ext φ
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨f, hf⟩ := (dense_submodule_bijective X S hS_dense).2 g
      refine ⟨f, funext fun x => ?_⟩
      change f x.1 = g ⟨x.1, Submodule.subset_span x.2⟩
      simpa using congrArg (fun h => h ⟨x.1, Submodule.subset_span x.2⟩) hf
    · rintro ⟨f, rfl⟩
      exact ⟨f.comp S.subtypeL, rfl⟩

end OMA.P_mo_394504

theorem OMA.solution : type_of% @OMA.S_mo_394504.main :=
  OMA.P_mo_394504.solution_main
