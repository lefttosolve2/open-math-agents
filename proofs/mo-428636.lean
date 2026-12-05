import OMAStatements.S_mo_428636

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.P_mo_428636
open OMA.S_mo_428636

theorem solution :
    ∀ (D : Scheme.GlueData),
      (∀ i, IsOpenImmersion (D.ι i)) ∧
      (∀ z : D.glued, ∃ (i : D.J) (x : D.U i), D.ι i x = z) ∧
      (∀ (i j : D.J) (x : D.U i) (y : D.U j),
        D.ι i x = D.ι j y ↔ ∃ w : D.V (i, j),
          D.f i j w = x ∧ (D.t i j ≫ D.f j i) w = y) ∧
      (∀ (Y : Scheme) (g : ∀ i, D.U i ⟶ Y),
        (∀ i j, D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j) →
        ∃! h : D.glued ⟶ Y, ∀ i, D.ι i ≫ h = g i) := by
  intro D
  refine ⟨fun i => inferInstance, D.ι_jointly_surjective, fun i j x y => D.ι_eq_iff i j x y, ?_⟩
  intro Y g hg
  refine ⟨Multicoequalizer.desc D.diagram Y g fun p => ?_, fun i => ?_, fun h' hh' => ?_⟩
  · rcases p with ⟨i, j⟩
    exact hg i j
  · exact Multicoequalizer.π_desc D.diagram Y g _ i
  · refine Multicoequalizer.hom_ext D.diagram _ _ fun i => ?_
    change D.ι i ≫ h' = D.ι i ≫ _
    rw [hh' i]
    exact (Multicoequalizer.π_desc D.diagram Y g _ i).symm

end OMA.P_mo_428636

theorem OMA.solution : type_of% @OMA.S_mo_428636.main := OMA.P_mo_428636.solution
