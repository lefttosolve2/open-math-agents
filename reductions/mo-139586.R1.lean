import OMAStatements.S_mo_139586

-- Reduction mo-139586.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_139586_R1

open OMA.S_mo_139586

def H1 : Prop := (∀ a b c d : ℂ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) →
    (singular a b c d ↔
    ((a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
     (b ≠ 0 ∧ a = 0 ∧ c = 0 ∧ d = 0) ∨
     (c ≠ 0 ∧ a = 0 ∧ b = 0 ∧ d = 0) ∨
     (d ≠ 0 ∧ a = 0 ∧ b = 0 ∧ c = 0))))

def H2 : Prop := (∀ x y z, F 1 x y z = f x y z ∧ F x 1 y z = f x y z ∧
    F x y 1 z = f x y z ∧ F x y z 1 = f x y z)

def H3 : Prop := (∀ x, (3-x ≠ 0 → S (T x) = x) ∧ (3+x ≠ 0 → T (S x) = x))

def H4 : Prop := (∀ x y z, 3-x ≠ 0 → 3-y ≠ 0 → 3-z ≠ 0 →
    f (T x) (T y) (T z) * ((3-x)*(3-y)*(3-z)) = 27*(x*y+x*z+y*z)) ∧ (∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.det ≠ 0 ∧ ∀ u : Fin 3 → ℂ,
    let v := M.mulVec u
    v 0*v 1+v 0*v 2+v 1*v 2 = u 0^2+u 1^2+u 2^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_139586.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_139586_R1
