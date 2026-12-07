import OMAStatements.S_mo_423520

-- Reduction mo-423520.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_423520_R1

open OMA.S_mo_423520

def H1 : Prop := ∀ (x y z w t s a b c : ℂ) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) (h1 : x^2+x*y+y^2=w^2) (h2 : x^2+3*x*z+z^2=t^2) (h3 : y^2+5*y*z+z^2=s^2), (x^2+x*y+y^2=(a*w)^2 ∧ x^2+3*x*z+z^2=(b*t)^2 ∧
      y^2+5*y*z+z^2=(c*s)^2)

def H2 : Prop := ∀ (x y z w t s a b c : ℂ) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) (h1 : x^2+x*y+y^2=w^2) (h2 : x^2+3*x*z+z^2=t^2) (h3 : y^2+5*y*z+z^2=s^2), a*(a*w)=w

def H3 : Prop := ∀ (x y z w t s a b c : ℂ) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) (h1 : x^2+x*y+y^2=w^2) (h2 : x^2+3*x*z+z^2=t^2) (h3 : y^2+5*y*z+z^2=s^2), b*(b*t)=t

def H4 : Prop := ∀ (x y z w t s a b c : ℂ) (ha : a^2=1) (hb : b^2=1) (hc : c^2=1) (h1 : x^2+x*y+y^2=w^2) (h2 : x^2+3*x*z+z^2=t^2) (h3 : y^2+5*y*z+z^2=s^2), c*(c*s)=s ∧ ((1:ℂ)^2+1*0+0^2=1^2 ∧ (1:ℂ)^2+3*1*0+0^2=1^2 ∧
      (0:ℂ)^2+5*0*0+0^2=0^2 ∧ (-1:ℂ) ≠ 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_423520.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_423520_R1
