import Mathlib
/-! # 2-fiber products
https://mathoverflow.net/questions/425421 -/
namespace OMA.S_mo_425421
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] {P X Y S : B}
abbrev invertible (Z : B) (f : X ⟶ S) (g : Y ⟶ S) : ObjectProperty (Comma ((postcomposing Z X S).obj f) ((postcomposing Z Y S).obj g)) := fun t => IsIso t.hom
abbrev triples (Z : B) (f : X ⟶ S) (g : Y ⟶ S) := (invertible Z f g).FullSubcategory
def cell (Z : B) (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y) (e : p ≫ f ≅ q ≫ g) := associatorNatIsoLeft Z p f ≪≫ (postcomposing Z P S).mapIso e ≪≫ (associatorNatIsoLeft Z q g).symm

def comparison (Z : B) (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y)
    (e : p ≫ f ≅ q ≫ g) : (Z ⟶ P) ⥤ triples Z f g where
  obj h := ⟨⟨h ≫ p, h ≫ q, ((cell Z f g p q e).app h).hom⟩, ((cell Z f g p q e).app h).isIso_hom⟩
  map a := ObjectProperty.homMk { left := a ▷ p, right := a ▷ q, w := (cell Z f g p q e).hom.naturality a }
  map_id := by intro h; apply ObjectProperty.hom_ext; apply Comma.hom_ext <;> dsimp <;> simp
  map_comp := by intros; apply ObjectProperty.hom_ext; apply Comma.hom_ext <;> dsimp <;> simp

theorem main : ∀ (f : X ⟶ S) (g : Y ⟶ S) (p : P ⟶ X) (q : P ⟶ Y) (e : p ≫ f ≅ q ≫ g),
    (∀ Z, (comparison Z f g p q e).IsEquivalence) ↔
    (∀ Z (a : Z ⟶ X) (b : Z ⟶ Y) (i : a ≫ f ≅ b ≫ g),
      ∃ (h : Z ⟶ P) (l : h ≫ p ≅ a) (r : h ≫ q ≅ b),
        (l.hom ▷ f) ≫ i.hom = ((cell Z f g p q e).app h).hom ≫ (r.hom ▷ g)) ∧
    (∀ Z (h k : Z ⟶ P) (l : h ≫ p ⟶ k ≫ p) (r : h ≫ q ⟶ k ≫ q),
      (l ▷ f) ≫ ((cell Z f g p q e).app k).hom = ((cell Z f g p q e).app h).hom ≫ (r ▷ g) →
      ∃! t : h ⟶ k, t ▷ p = l ∧ t ▷ q = r) := by sorry
end OMA.S_mo_425421
