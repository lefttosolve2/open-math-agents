import OMAStatements.S_mo_34750
import Mathlib

/-!
The label of a point of the limit is the infimum of the labels of its components; the label of a
point of the colimit is the supremum of the labels of the points mapped to it. The universal
morphisms are the ones given by the limit and colimit properties in the category of types.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label _
  refine ⟨?_, ?_⟩
  · intro c hc hglb
    choose l hl using hglb
    refine ⟨l, fun j x => (hl x).1 ⟨j, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j x, c.π.app j (hc.lift s x) = s.π.app j x := fun j x =>
      types_congr_hom (hc.fac s j) x
    refine ⟨fun x => hc.lift s x, ⟨hfac, fun x => (hl (hc.lift s x)).2 ?_⟩, ?_⟩
    · rintro _ ⟨j, rfl⟩
      show ls x ≤ label j (c.π.app j (hc.lift s x))
      rw [hfac]
      exact hls j x
    · rintro f' ⟨hf', -⟩
      have h := hc.uniq s (TypeCat.ofHom f')
        (fun j => ConcreteCategory.hom_ext _ _ fun x => hf' j x)
      funext x
      exact types_congr_hom h x
  · intro c hc hlub
    choose l hl using hlub
    refine ⟨l, fun j y => (hl (c.ι.app j y)).1 ⟨j, y, rfl, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j y, hc.desc s (c.ι.app j y) = s.ι.app j y := fun j y =>
      types_congr_hom (hc.fac s j) y
    refine ⟨fun x => hc.desc s x, ⟨hfac, fun x => (hl x).2 ?_⟩, ?_⟩
    · rintro _ ⟨j, y, rfl, rfl⟩
      show label j y ≤ ls (hc.desc s (c.ι.app j y))
      rw [hfac]
      exact hls j y
    · rintro f' ⟨hf', -⟩
      have h := hc.uniq s (TypeCat.ofHom f')
        (fun j => ConcreteCategory.hom_ext _ _ fun y => hf' j y)
      funext x
      exact types_congr_hom h x
