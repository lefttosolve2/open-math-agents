import OMAStatements.S_mo_34750
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label _
  refine ⟨?_, ?_⟩
  · intro c hc h
    refine ⟨fun x => Classical.choose (h x), ?_, ?_⟩
    · intro j x
      exact (Classical.choose_spec (h x)).1 ⟨j, rfl⟩
    · intro s ls hls
      have hfac : ∀ j x, c.π.app j (hc.lift s x) = s.π.app j x := fun j x =>
        by rw [← hc.fac s j]; rfl
      refine ⟨hc.lift s, ⟨hfac, ?_⟩, ?_⟩
      · intro x
        apply (Classical.choose_spec (h (hc.lift s x))).2
        rintro _ ⟨j, rfl⟩
        simp only [hfac]
        exact hls j x
      · rintro g ⟨hg, _⟩
        have : TypeCat.ofHom g = hc.lift s := by
          apply hc.hom_ext
          intro j
          ext x
          simpa [hfac] using hg j x
        funext x
        exact congrFun (congrArg (fun m => (ConcreteCategory.hom m : _ → _)) this) x
  · intro c hc h
    refine ⟨fun x => Classical.choose (h x), ?_, ?_⟩
    · intro j y
      exact (Classical.choose_spec (h (c.ι.app j y))).1 ⟨j, y, rfl, rfl⟩
    · intro s ls hls
      have hfac : ∀ j y, hc.desc s (c.ι.app j y) = s.ι.app j y := fun j y =>
        by rw [← hc.fac s j]; rfl
      refine ⟨hc.desc s, ⟨hfac, ?_⟩, ?_⟩
      · intro x
        apply (Classical.choose_spec (h x)).2
        rintro _ ⟨j, y, rfl, rfl⟩
        rw [hfac]
        exact hls j y
      · rintro g ⟨hg, _⟩
        have : TypeCat.ofHom g = hc.desc s := by
          apply hc.hom_ext
          intro j
          ext y
          simpa [hfac] using hg j y
        funext x
        exact congrFun (congrArg (fun m => (ConcreteCategory.hom m : _ → _)) this) x
