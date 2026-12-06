import OMAStatements.S_mo_316238

-- Reduction mo-316238.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_316238_R1

open OMA.S_mo_316238

def H1 : Prop := ∀ (U : Z.{u}), UniverseClosed U → ∀ {C D : Type u} [Category.{u} C] [Category.{u} D]
    (c : Labels C) (d : Labels D), ZFSet.range c.obj ∈ U → ZFSet.range c.arr ∈ U →
    (∀ Y, d.obj Y ∈ U) → (∀ Y Y' : D, ZFSet.range (fun f : Y ⟶ Y' => d.arr ⟨Y,Y',f⟩) ∈ U) →
    Function.Injective (objCode c d)

def H2 : Prop := ∀ (U : Z.{u}), (∀ F, objCode c d F ∈ U)

def H3 : Prop := ∀ (U : Z.{u}), ∀ F G : C ⥤ D, Function.Injective (@homCode C D _ _ c d F G)

def H4 : Prop := ∀ (U : Z.{u}), ZFSet.range (@homCode C D _ _ c d F G) ∈ U

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_316238.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_316238_R1
