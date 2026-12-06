import OMAStatements.S_mo_95452

-- Reduction mo-95452.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_95452_R1

open OMA.S_mo_95452

def H1 : Prop := ∀ {C : Type u} [Category.{v} C] (localF : C → Prop) (L F : C ⥤ C)
    (i : 𝟭 C ⟶ L) (j : 𝟭 C ⟶ F)
    (hL : ∀ X Z, localF Z → Function.Bijective (fun k : L.obj X ⟶ Z => i.app X ≫ k))
    (lL : ∀ X, localF (L.obj X)) (lF : ∀ X, localF (F.obj X))
    (hF : ∀ X T, Function.Bijective (fun k : F.obj X ⟶ F.obj T => j.app X ≫ k)) , (∃! t : L ⟶ F, ∀ X, i.app X ≫ t.app X = j.app X)

def H2 : Prop := ∀ {C : Type u} [Category.{v} C] (localF : C → Prop) (L F : C ⥤ C)
    (i : 𝟭 C ⟶ L) (j : 𝟭 C ⟶ F)
    (hL : ∀ X Z, localF Z → Function.Bijective (fun k : L.obj X ⟶ Z => i.app X ≫ k))
    (lL : ∀ X, localF (L.obj X)) (lF : ∀ X, localF (F.obj X))
    (hF : ∀ X T, Function.Bijective (fun k : F.obj X ⟶ F.obj T => j.app X ≫ k)) , (∀ X, i.app X ≫ L.map (j.app X) = j.app X ≫ i.app (F.obj X))

def H3 : Prop := ∀ {C : Type u} [Category.{v} C] (localF : C → Prop) (L F : C ⥤ C)
    (i : 𝟭 C ⟶ L) (j : 𝟭 C ⟶ F)
    (hL : ∀ X Z, localF Z → Function.Bijective (fun k : L.obj X ⟶ Z => i.app X ≫ k))
    (lL : ∀ X, localF (L.obj X)) (lF : ∀ X, localF (F.obj X))
    (hF : ∀ X T, Function.Bijective (fun k : F.obj X ⟶ F.obj T => j.app X ≫ k)) , (∀ X, IsIso (i.app (F.obj X)))

def H4 : Prop := ∀ {C : Type u} [Category.{v} C] (localF : C → Prop) (L F : C ⥤ C)
    (i : 𝟭 C ⟶ L) (j : 𝟭 C ⟶ F)
    (hL : ∀ X Z, localF Z → Function.Bijective (fun k : L.obj X ⟶ Z => i.app X ≫ k))
    (lL : ∀ X, localF (L.obj X)) (lF : ∀ X, localF (F.obj X))
    (hF : ∀ X T, Function.Bijective (fun k : F.obj X ⟶ F.obj T => j.app X ≫ k)) , (∀ {X Y} (a : X ⟶ Y), (∀ Z, localF Z → Function.Bijective (fun k : Y ⟶ Z => a ≫ k)) → IsIso (L.map (F.map a)))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_95452.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_95452_R1
