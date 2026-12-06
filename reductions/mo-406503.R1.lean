import OMAStatements.S_mo_406503

-- Reduction mo-406503.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_406503_R1

open OMA.S_mo_406503

def H1 : Prop := (∀ (C : Type u) [Category.{v} C],
      Nonempty (Bicategory.{v,v} (LocallyDiscrete C)) ∧
      ∀ (X Y : LocallyDiscrete C) (f g : X ⟶ Y),
        (Nonempty (f ⟶ g) ↔ f = g) ∧ Subsingleton (f ⟶ g))

def H2 : Prop := (Nonempty (Bicategory.{0,0} (LocallyDiscrete FDHilb)) ∧
      ∀ (X Y : FDHilb) (f g : X.carrier →ₗ[ℂ] Y.carrier),
        Nonempty ((Discrete.mk f : LocallyDiscrete.mk X ⟶ LocallyDiscrete.mk Y) ⟶
          Discrete.mk g) ↔ f = g)

def H3 : Prop := (∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
      (A B D E : C) (f f' : A ⟶ B) (g g' : D ⟶ E),
      Nonempty (Discrete.mk f ⟶ Discrete.mk f') →
      Nonempty (Discrete.mk g ⟶ Discrete.mk g') →
      Nonempty (Discrete.mk (f ⊗ₘ g) ⟶ Discrete.mk (f' ⊗ₘ g')))

def H4 : Prop := (∀ (A B C D : Type u) [Category.{v} A] [Category.{v} B]
      [Category.{v} C] [Category.{v} D],
      (∀ (F G : A ⥤ B) (H I : B ⥤ C),
        (F ⟶ G) → (H ⟶ I) → Nonempty (F ⋙ H ⟶ G ⋙ I)) ∧
      (∀ (F G : A ⥤ B) (H I : C ⥤ D),
        (F ⟶ G) → (H ⟶ I) → Nonempty (F.prod H ⟶ G.prod I))) ∧ (∀ (J C : Type u) [Category.{v} J] [Category.{v} C]
      (j : J) (X Y : C),
      Function.Injective (fun f : X ⟶ Y => (Functor.const J).map f))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_406503.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_406503_R1
