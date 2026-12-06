import OMAStatements.S_mo_382503

-- Reduction mo-382503.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_382503_R1

open OMA.S_mo_382503

def H1 : Prop := (∀ A : Series ℂ, (∃ G : PowerSeries ℂ, expSlices A = model G) ↔
       expSlices A = model (candidate (expSlices A)))

def H2 : Prop := (∀ (A : Series ℂ) (x y : List (Laurent ℂ)), (∀ e, A 0 e x y=0) →
       realize (expSlices A) x y = (exponentialKernel (K:=ℂ)).subst (realize A x y))

def H3 : Prop := (∀ (g d : ℕ) (q : ℂ),
       (numerator g q).coeff d = if g=0 ∧ d=2 then q^2 else 0)

def H4 : Prop := (∀ (g : ℕ) (q : ℂ), Differentiable ℂ (fun z : ℂ => (numerator g q).eval z)) ∧ (¬ ∃ G : PowerSeries ℂ, expSlices counterInput = model G)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_382503.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_382503_R1
