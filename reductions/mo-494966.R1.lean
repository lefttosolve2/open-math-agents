import OMAStatements.S_mo_494966

-- Reduction mo-494966.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_494966_R1

open OMA.S_mo_494966

def H1 : Prop := Function.Injective S

def H2 : Prop := (∀ a b c : R, x^2*a+x*y*b+y^2*c=0 ↔ ∃ u, S u=(a,b,c))

def H3 : Prop := (∀ a b c : R, S (B a b c)=(x*y*a+y^2*b,-x^2*a+y^2*c,-x^2*b-x*y*c))

def H4 : Prop := (∀ a b c : R, B a b c=0 ↔ ∃ t, K t=(a,b,c)) ∧ (∀ u v a b c, D (u+B a b c) v=D u v) ∧ (∀ u v w, D (u+v) w=D u w+D v w) ∧ (∀ (r : R) u v, D (r • u) v=eps r*D u v) ∧ (∀ u v, D u v= -D v u) ∧ (∀ u, D u u=0) ∧ D (1,0) (0,1)=1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_494966.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_494966_R1
