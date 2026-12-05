import OMAStatements.S_mo_132900
open CategoryTheory
universe v u
open OMA.S_mo_132900
namespace OMAAux_S_mo_132900

theorem main_aux : ∀ {C D : Type u} [Category.{v} C] [Category.{v} D]
    {I J : Type u} (P : I → C) (Q : J → D) (hp : detects P) (hq : detects Q)
    (U : I → Type u) (V : J → Type u) [∀ i, Category.{v} (U i)] [∀ j, Category.{v} (V j)]
    (r : ∀ i, C ⥤ U i) (s : ∀ j, D ⥤ V j)
    (hr : ∀ i (X : C), Function.Bijective (fun g : P i ⟶ X => (r i).map g))
    (hs : ∀ j (Y : D), Function.Bijective (fun g : Q j ⟶ Y => (s j).map g))
    (F : C ⥤ D) (G : D ⥤ C) (a : F ⊣ G)
    (hu : ∀ i X, IsIso ((r i).map (a.unit.app X)))
    (hc : ∀ j Y, IsIso ((s j).map (a.counit.app Y))), F.IsEquivalence  := by
  intro C D _ _ I J P Q hp hq U V _ _ r s hr hs F G a hu hc
  have key : ∀ {E : Type u} [CategoryTheory.Category.{v} E] {K : Type u} (R : K → E) (_ : detects R)
      (W : K → Type u) [∀ k, CategoryTheory.Category.{v} (W k)] (t : ∀ k, E ⥤ W k)
      (_ : ∀ k (X : E), Function.Bijective (fun g : R k ⟶ X => (t k).map g))
      {X Y : E} (f : X ⟶ Y) (_ : ∀ k, CategoryTheory.IsIso ((t k).map f)), CategoryTheory.IsIso f := by
    intro E _ K R hR W _ t ht X Y f hf
    refine hR f fun k => ?_
    haveI := hf k
    constructor
    · intro g g' h
      have h' : g ≫ f = g' ≫ f := h
      apply (ht k X).1
      have := congrArg (fun m => (t k).map m) h'
      simp only [CategoryTheory.Functor.map_comp] at this
      exact (CategoryTheory.cancel_mono ((t k).map f)).mp this
    · intro m
      obtain ⟨g, hg⟩ := (ht k X).2 ((t k).map m ≫ CategoryTheory.inv ((t k).map f))
      refine ⟨g, (ht k Y).1 ?_⟩
      have hg' : (t k).map g = (t k).map m ≫ CategoryTheory.inv ((t k).map f) := hg
      show (t k).map (g ≫ f) = (t k).map m
      rw [CategoryTheory.Functor.map_comp, hg', CategoryTheory.Category.assoc,
        CategoryTheory.IsIso.inv_hom_id, CategoryTheory.Category.comp_id]
  haveI : ∀ X, CategoryTheory.IsIso (a.unit.app X) := fun X =>
    key P hp U r hr (a.unit.app X) (fun i => hu i X)
  haveI : ∀ Y, CategoryTheory.IsIso (a.counit.app Y) := fun Y =>
    key Q hq V s hs (a.counit.app Y) (fun j => hc j Y)
  haveI : CategoryTheory.IsIso a.unit := CategoryTheory.NatIso.isIso_of_isIso_app _
  haveI : CategoryTheory.IsIso a.counit := CategoryTheory.NatIso.isIso_of_isIso_app _
  exact a.toEquivalence.isEquivalence_functor
end OMAAux_S_mo_132900

theorem OMA.solution : type_of% @OMA.S_mo_132900.main := by exact @OMAAux_S_mo_132900.main_aux
