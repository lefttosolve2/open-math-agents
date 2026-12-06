import OMAStatements.S_mo_428636
import Mathlib

/-!
# Proof for MathOverflow 428636

Proves all four conjuncts of `OMA.S_mo_428636.main` for any `D : Scheme.GlueData` directly from
the Mathlib gluing API (`ι_isOpenImmersion`, `ι_jointly_surjective`, `ι_eq_iff`, and the
universal property of `multicoequalizer D.toGlueData.diagram`).
-/

namespace OMA.P_mo_428636

end OMA.P_mo_428636

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Proves `OMA.S_mo_428636.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_428636.main := by
  intro D
  refine ⟨fun i => D.ι_isOpenImmersion i, fun z => D.ι_jointly_surjective z,
    fun i j x y => D.ι_eq_iff i j x y, ?_⟩
  intro Y g hg
  refine ⟨Multicoequalizer.desc D.toGlueData.diagram Y g (fun p => hg p.1 p.2),
    fun i => Multicoequalizer.π_desc D.toGlueData.diagram Y g _ i, ?_⟩
  intro h hh
  exact Multicoequalizer.hom_ext D.toGlueData.diagram h _ fun i =>
    (hh i).trans (Multicoequalizer.π_desc D.toGlueData.diagram Y g (fun p => hg p.1 p.2) i).symm
