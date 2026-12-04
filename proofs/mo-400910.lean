import OMAStatements.S_mo_400910
import Mathlib
open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.X_mo_400910

abbrev Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

instance : Projective Q := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℤ)

noncomputable abbrev P : SimplicialObject (ModuleCat.{0} ℤ) :=
  (Functor.const SimplexCategoryᵒᵖ).obj Q

noncomputable def t (n : SimplexCategoryᵒᵖ) : op (SimplexCategory.mk 0) ⟶ n :=
  (SimplexCategory.isTerminalZero.from n.unop).op

lemma t_comp {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) : t n ≫ θ = t m := by
  apply Quiver.Hom.unop_inj
  exact SimplexCategory.isTerminalZero.hom_ext _ _

lemma P_proj : Projective P := by
  constructor
  intro E X f e he
  have he0 : Epi (e.app (op (SimplexCategory.mk 0))) := (NatTrans.epi_iff_epi_app e).1 he _
  have hQ : Projective (P.obj (op (SimplexCategory.mk 0))) := (inferInstance : Projective Q)
  obtain ⟨g0, hg0⟩ := Projective.factors (f.app (op (SimplexCategory.mk 0))) (e.app (op (SimplexCategory.mk 0)))
  refine ⟨{ app := fun n => g0 ≫ E.map (t n), naturality := ?_ }, ?_⟩
  · intro n m θ
    simp only [Functor.const_obj_map, Category.assoc, ← E.map_comp, t_comp]
    exact Category.id_comp _
  · ext n : 2
    simp only [NatTrans.comp_app, Category.assoc]
    rw [e.naturality, ← Category.assoc, hg0, ← f.naturality]
    simp

lemma Q_ne : ¬ (𝟙 Q = 0) := by
  intro h
  have := congrArg (fun φ : Q ⟶ Q => φ.hom (1 : ℤ)) h
  simp at this

end OMA.X_mo_400910

open OMA.X_mo_400910 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro h
  obtain ⟨_, hnull⟩ := (h (ModuleCat.{0} ℤ) P).1 P_proj
  have key : ∀ (f g : P ⟶ P), SimplicialObject.Homotopy f g →
      f.app (op (SimplexCategory.mk 0)) = g.app (op (SimplexCategory.mk 0)) := by
    intro f g H
    have h1 := H.h_zero_comp_δ_zero 0
    have h2 := H.h_last_comp_δ_last 0
    simp only [SimplicialObject.δ, Functor.const_obj_map] at h1 h2
    rw [← h1, ← h2]
    rfl
  rcases hnull with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact Q_ne (key _ _ H)
  · exact Q_ne (key _ _ H).symm
