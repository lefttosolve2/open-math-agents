import OMAStatements.S_mo_34750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label _
  refine ⟨?_, ?_⟩
  · intro c hc hglb
    choose l hl using hglb
    refine ⟨l, fun j x => (hl x).1 ⟨j, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j x, c.π.app j (hc.lift s x) = s.π.app j x := by
      intro j x
      exact CategoryTheory.types_congr_hom (hc.fac s j) x
    refine ⟨fun x => hc.lift s x, ⟨hfac, ?_⟩, ?_⟩
    · intro x
      refine (hl _).2 ?_
      rintro _ ⟨j, rfl⟩
      show ls x ≤ label j (c.π.app j (hc.lift s x))
      rw [hfac]
      exact hls j x
    · rintro f' ⟨hf', _⟩
      have key : TypeCat.ofHom f' = hc.lift s := by
        refine hc.uniq s (TypeCat.ofHom f') ?_
        intro j
        ext x
        exact hf' j x
      funext x
      rw [← key]
      rfl
  · intro c hc hlub
    choose l hl using hlub
    refine ⟨l, fun j y => (hl _).1 ⟨j, y, rfl, rfl⟩, ?_⟩
    intro s ls hls
    have hfac : ∀ j y, hc.desc s (c.ι.app j y) = s.ι.app j y := by
      intro j y
      exact CategoryTheory.types_congr_hom (hc.fac s j) y
    refine ⟨fun x => hc.desc s x, ⟨hfac, ?_⟩, ?_⟩
    · intro x
      refine (hl x).2 ?_
      rintro a ⟨j, y, rfl, rfl⟩
      show label j y ≤ ls (hc.desc s (c.ι.app j y))
      rw [hfac]
      exact hls j y
    · rintro f' ⟨hf', _⟩
      have key : TypeCat.ofHom f' = hc.desc s := by
        refine hc.uniq s (TypeCat.ofHom f') ?_
        intro j
        ext y
        exact hf' j y
      funext x
      rw [← key]
      rfl
