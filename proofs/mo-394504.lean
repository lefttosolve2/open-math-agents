import OMAStatements.S_mo_394504

open Topology

theorem OMA.solution : type_of% @OMA.S_mo_394504.main := by
  intro X _ _ _ _ _ _ _ _
  have restrict_bijective (D : Submodule ℝ X) (hD : Dense (D : Set X)) :
      Function.Bijective (fun f : X →L[ℝ] ℝ => f.comp D.subtypeL) := by
    let : IsUniformAddGroup D := IsUniformAddGroup.comap D.subtype.toAddMonoidHom
    have hd : DenseRange D.subtypeL := hD.denseRange_val
    have he : IsUniformInducing D.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
    constructor
    · intro f g h
      exact ((f.comp D.subtypeL).extend_unique hd he f rfl).symm.trans
        ((f.comp D.subtypeL).extend_unique hd he g h.symm)
    · intro f
      refine ⟨f.extend D.subtypeL, ?_⟩
      ext x
      exact f.extend_eq hd he x
  refine ⟨restrict_bijective, ?_⟩
  intro D hD S value
  have hS : Dense (S : Set X) := hD.mono Submodule.subset_span
  constructor
  · intro f g h
    ext ⟨x, hx⟩
    change f ⟨x, hx⟩ = g ⟨x, hx⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact congrFun h ⟨x, hx⟩
    | zero => exact f.map_zero.trans g.map_zero.symm
    | add x y hx hy ihx ihy =>
      change f (⟨x, hx⟩ + ⟨y, hy⟩) = g (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, map_add, ihx, ihy]
    | smul a x hx ih =>
      change f (a • ⟨x, hx⟩) = g (a • ⟨x, hx⟩)
      rw [map_smul, map_smul, ih]
  · ext v
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨g, hg⟩ := (restrict_bijective S hS).surjective f
      exact ⟨g, funext fun x => congrArg (fun l : S →L[ℝ] ℝ =>
        l ⟨x, Submodule.subset_span x.property⟩) hg⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g.comp S.subtypeL, rfl⟩
