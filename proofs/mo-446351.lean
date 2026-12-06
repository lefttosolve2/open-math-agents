import OMAStatements.S_mo_446351
import Mathlib

open CategoryTheory CategoryTheory.CartesianMonoidalCategory CategoryTheory.Limits Topology in
theorem OMA.solution : type_of% @OMA.S_mo_446351.main := by
  intro S
  letI := Over.cartesianMonoidalCategory S
  intro G X _ _
  refine ⟨coequalizer (ModObj.smul (M := G) (X := X)) (snd G X),
    coequalizer.π (ModObj.smul (M := G) (X := X)) (snd G X), ?_,
    coequalizer.condition _ _, ?_⟩
  · have hc := isColimitOfPreserves (Over.forget S)
      (coequalizerIsCoequalizer (ModObj.smul (M := G) (X := X)) (snd G X))
    exact TopCat.isQuotientMap_of_isColimit_cofork _
      ((isColimitMapCoconeCoforkEquiv (Over.forget S) _) hc)
  · intro Y f hf
    refine ⟨coequalizer.desc f hf, coequalizer.π_desc _ _, fun d hd => ?_⟩
    apply coequalizer.hom_ext
    rw [hd, coequalizer.π_desc]
