import OMAStatements.S_mo_394504

namespace OMA.X_mo_394504
open OMA.S_mo_394504

universe u

theorem X_main : type_of% @OMA.S_mo_394504.main.{u} := by
  intro X _ _ _ _ _ _ _ _
  have key : ∀ S : Submodule ℝ X, Dense (S : Set X) →
      Function.Injective (fun f : X →L[ℝ] ℝ => f.comp S.subtypeL) ∧
      ∀ f : S →L[ℝ] ℝ, ∃ g : X →L[ℝ] ℝ, g.comp S.subtypeL = f := by
    intro S hS
    haveI : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup
    have hd : DenseRange S.subtypeL := by
      simpa [DenseRange, Subtype.range_coe] using hS
    have hu : IsUniformInducing S.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
    constructor
    · intro f g hfg
      have h1 := ContinuousLinearMap.extend_unique (f.comp S.subtypeL) hd hu f rfl
      have h2 := ContinuousLinearMap.extend_unique (f.comp S.subtypeL) hd hu g hfg.symm
      rw [← h1, h2]
    · intro f
      refine ⟨f.extend S.subtypeL, ?_⟩
      ext x
      exact ContinuousLinearMap.extend_eq f hd hu x
  refine ⟨fun D hD => ⟨(key D hD).1, fun f => (key D hD).2 f⟩, ?_⟩
  intro D hD
  dsimp only
  have hS : Dense ((Submodule.span ℝ D : Submodule ℝ X) : Set X) := hD.mono Submodule.subset_span
  refine ⟨?_, ?_⟩
  · intro f g hfg
    ext ⟨y, hy⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact congr_fun hfg ⟨x, hx⟩
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add a b ha hb iha ihb =>
      have e : (⟨a + b, Submodule.add_mem _ ha hb⟩ : Submodule.span ℝ D) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      rw [e, map_add, map_add, iha, ihb]
    | smul c a ha iha =>
      have e : (⟨c • a, Submodule.smul_mem _ c ha⟩ : Submodule.span ℝ D) = c • ⟨a, ha⟩ := rfl
      rw [e, map_smul, map_smul, iha]
  · ext φ
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := (key _ hS).2 f
      exact ⟨g, funext fun x => by rw [← hg]; rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g.comp (Submodule.span ℝ D).subtypeL, funext fun x => rfl⟩

end OMA.X_mo_394504

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := OMA.X_mo_394504.X_main
