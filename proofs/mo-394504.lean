import OMAStatements.S_mo_394504
import Mathlib

lemma OMA.ext_dense {X : Type*} [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X]
    [Module ℝ X] [ContinuousSMul ℝ X] (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
    Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
  have hU : IsUniformAddGroup D := IsUniformAddGroup.comap D.subtype
  constructor
  · intro f g h
    apply ContinuousLinearMap.coeFn_injective
    apply Continuous.ext_on hD f.continuous g.continuous
    intro x hx
    exact congrArg (fun φ : D →L[ℝ] ℝ => φ ⟨x, hx⟩) h
  · intro g
    refine ⟨g.extend D.subtypeL, ?_⟩
    show (g.extend D.subtypeL).comp D.subtypeL = g
    ext x
    exact ContinuousLinearMap.extend_eq g hD.denseRange_val
      isUniformEmbedding_subtype_val.isUniformInducing x

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  refine ⟨fun D hD => OMA.ext_dense D hD, ?_⟩
  intro D hD
  dsimp only
  have hS : Dense ((Submodule.span ℝ D : Submodule ℝ X) : Set X) :=
    hD.mono Submodule.subset_span
  constructor
  · intro f g h
    ext ⟨y, hy⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact congrFun h ⟨x, hx⟩
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add x y hx hy ihx ihy =>
      have e : (⟨x + y, Submodule.add_mem _ hx hy⟩ : Submodule.span ℝ D) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [e, map_add, map_add, ihx, ihy]
    | smul a x hx ih =>
      have e : (⟨a • x, Submodule.smul_mem _ a hx⟩ : Submodule.span ℝ D) = a • ⟨x, hx⟩ := rfl
      rw [e, map_smul, map_smul, ih]
  · ext φ
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨F, hF⟩ := (OMA.ext_dense (Submodule.span ℝ D) hS).2 f
      refine ⟨F, ?_⟩
      funext x
      exact congrArg (fun ψ : (Submodule.span ℝ D) →L[ℝ] ℝ =>
        ψ ⟨x, Submodule.subset_span x.property⟩) hF
    · rintro ⟨F, rfl⟩
      exact ⟨F.comp (Submodule.span ℝ D).subtypeL, rfl⟩
