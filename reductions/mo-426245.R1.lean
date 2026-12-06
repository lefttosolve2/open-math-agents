import OMAStatements.S_mo_426245

-- Reduction mo-426245.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_426245_R1

open OMA.S_mo_426245

def H1 : Prop := (∀ x y z : A, o x y z = o x z y)

def H2 : Prop := (∀ x y z : A, o x y z = o y z x)

def H3 : Prop := (∀ x y z : A, o (o x y z) y z = x)

def H4 : Prop := (∀ x y z w : A, o (o x y z) (o x y w) y = o (o x y z) (o x z w) z) ∧ (let d' := o a b d
       let e' := o a b e
       let c' := o e e' c
       let c'' := o d d' c'
       let h := o a c c''
       Distinct3 a b d ∧ Distinct3 a b e ∧ Distinct3 e e' c ∧ Distinct3 d d' c' ∧
         Distinct3 a c c'' ∧ Distinct3 a b h ∧ o a b h ≠ a)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_426245.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_426245_R1
