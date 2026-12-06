import OMAStatements.S_mo_428636

-- Reduction mo-428636.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_428636_R1

open OMA.S_mo_428636

def H1 : Prop := ∀ (D : Scheme.GlueData), (∀ i, IsOpenImmersion (D.ι i))

def H2 : Prop := ∀ (D : Scheme.GlueData), (∀ z : D.glued, ∃ (i : D.J) (x : D.U i), D.ι i x = z)

def H3 : Prop := ∀ (D : Scheme.GlueData), (∀ (i j : D.J) (x : D.U i) (y : D.U j),
        D.ι i x = D.ι j y ↔ ∃ w : D.V (i, j),
          D.f i j w = x ∧ (D.t i j ≫ D.f j i) w = y)

def H4 : Prop := ∀ (D : Scheme.GlueData), (∀ (Y : Scheme) (g : ∀ i, D.U i ⟶ Y),
        (∀ i j, D.f i j ≫ g i = (D.t i j ≫ D.f j i) ≫ g j) →
        ∃! h : D.glued ⟶ Y, ∀ i, D.ι i ≫ h = g i)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_428636.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_428636_R1
