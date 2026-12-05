import OMAStatements.S_mo_428636
import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun i => inferInstance, ?_, ?_, ?_⟩
  · exact D.ι_jointly_surjective
  · intro i j x y
    simpa [Scheme.GlueData.Rel] using D.ι_eq_iff i j x y
  · intro Y g hc
    let c : Multicofork D.diagram := Multicofork.ofπ _ Y g (by intro p; exact hc p.1 p.2)
    refine ⟨colimit.desc _ c, ?_, ?_⟩
    · intro i
      exact colimit.ι_desc c _
    · intro h hh
      apply Multicoequalizer.hom_ext
      intro i
      change D.ι i ≫ h = D.ι i ≫ colimit.desc D.diagram.multispan c
      trans g i
      · exact hh i
      · symm
        exact colimit.ι_desc c _
