import OMAStatements.S_mo_400910
import Mathlib

namespace OMA.S_mo_400910.Aux

open CategoryTheory CategoryTheory.Limits Simplicial Opposite

abbrev Q : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

abbrev P : SimplicialObject (ModuleCat.{0} ℤ) := (Functor.const SimplexCategoryᵒᵖ).obj Q

lemma projQ : Projective Q := (IsProjective.iff_projective (R := ℤ) ℤ).1 inferInstance

lemma projP : Projective P := by
  refine ⟨fun {E X} f e _ => ?_⟩
  have : Epi (e.app (op ⦋0⦌)) := (NatTrans.epi_iff_epi_app (f := e)).1 inferInstance _
  obtain ⟨l, hl⟩ := projQ.factors (f.app (op ⦋0⦌)) (e.app (op ⦋0⦌))
  refine ⟨{ app := fun Δ => l ≫ E.map (SimplexCategory.isTerminalZero.from Δ.unop).op
            naturality := ?_ }, ?_⟩
  · intro Δ1 Δ2 g
    dsimp
    rw [Category.id_comp, Category.assoc, ← E.map_comp]
    congr 2
  · apply NatTrans.ext
    funext Δ
    dsimp
    rw [Category.assoc, e.naturality, ← Category.assoc, hl]
    have h := f.naturality (SimplexCategory.isTerminalZero.from Δ.unop).op
    dsimp at h
    rw [Category.id_comp] at h
    exact h.symm

lemma id_ne_zero : (𝟙 Q : Q ⟶ Q) ≠ 0 := by
  intro h3
  have h4 := congrArg (fun φ : Q ⟶ Q => φ.hom (1 : ℤ)) h3
  simp at h4

lemma not_null : ¬ IsNullHomotopic P := by
  rintro (H | H)
  · obtain ⟨H⟩ := H
    have h1 := H.h_zero_comp_δ_zero 0
    have h2 := H.h_last_comp_δ_last 0
    have e1 : H.h (0 : Fin 1) = 0 := by simpa [SimplicialObject.δ] using h1
    have e2 : H.h (0 : Fin 1) = 𝟙 Q := by simpa [SimplicialObject.δ] using h2
    exact id_ne_zero (e2.symm.trans e1)
  · obtain ⟨H⟩ := H
    have h1 := H.h_zero_comp_δ_zero 0
    have h2 := H.h_last_comp_δ_last 0
    have e1 : H.h (0 : Fin 1) = 𝟙 Q := by simpa [SimplicialObject.δ] using h1
    have e2 : H.h (0 : Fin 1) = 0 := by simpa [SimplicialObject.δ] using h2
    exact id_ne_zero (e1.symm.trans e2)

end OMA.S_mo_400910.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400910.main) := by
  intro hmain
  exact OMA.S_mo_400910.Aux.not_null
    ((hmain (ModuleCat.{0} ℤ) OMA.S_mo_400910.Aux.P).1 OMA.S_mo_400910.Aux.projP).2
