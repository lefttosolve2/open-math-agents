import OMAStatements.S_mo_458265
open OMA.S_mo_458265
open CategoryTheory ProfiniteGrp
namespace OMAAux_S_mo_458265
open CategoryTheory ProfiniteGrp
theorem main_aux :
    ∀ (G : ProfiniteGrp) (q : G ⟶ CompletedCyclic) (g : G), q g = generator →
      ∃ s : CompletedCyclic ⟶ G, s ≫ q = 𝟙 CompletedCyclic ∧ s generator = g  := by
  intro G q g hg
  let f : OMA.S_mo_458265.InfiniteCyclic ⟶ GrpCat.of G := GrpCat.ofHom (zpowersHom G g)
  refine ⟨ProfiniteCompletion.lift f, ?_, ?_⟩
  · apply ProfiniteCompletion.lift_unique
    rw [Functor.map_comp, ← Category.assoc, ProfiniteCompletion.lift_eta]
    refine GrpCat.hom_ext (MonoidHom.ext_mint ?_)
    rw [GrpCat.hom_comp, MonoidHom.comp_apply, GrpCat.hom_comp, MonoidHom.comp_apply]
    have e : f.hom (Multiplicative.ofAdd (1 : ℤ)) = g := by
      change zpowersHom G g (Multiplicative.ofAdd (1 : ℤ)) = g
      rw [zpowersHom_apply]
      exact zpow_one g
    exact (congrArg (fun y : G => q y) e).trans hg
  · have h := ConcreteCategory.congr_hom (ProfiniteCompletion.lift_eta f) (Multiplicative.ofAdd (1 : ℤ))
    refine h.trans ?_
    change zpowersHom G g (Multiplicative.ofAdd (1 : ℤ)) = g
    rw [zpowersHom_apply]
    exact zpow_one g
end OMAAux_S_mo_458265

theorem OMA.solution : type_of% @OMA.S_mo_458265.main := by exact @OMAAux_S_mo_458265.main_aux
