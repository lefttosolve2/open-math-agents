import Mathlib

/-!
# A singular fixed-curve stratum and a nonreduced Abel fibre
Source: https://mathoverflow.net/questions/507818
Credit: @asternberg

Use the weighted Abel map on ordered, distinct supports. In genus 7
take y³=x⁹+1 and the triples over 0,1,2,3 with weights 1,1,3,3.
The dx/y² rows give four independent equations (Vandermonde).
The remaining velocities on each triple are c+b y. The dx/y rows
give the two equations below. The unique missing row has second
variation proportional to Q on that kernel. Its two distinct factors
give a reduced singular hypersurface. Separately, the hyperelliptic
genus-four example y²=x¹⁰+1 has a nonreduced isolated ordered fibre
of type (11,1), using the displayed unit.
-/
namespace OMA.S_mo_507818
def Q (a b c d : ℂ) := -6*a^2+2*b^2-6*c^2+18*d^2
theorem main :
    (∀ (a b c d : ℂ), a+b+3*c+3*d=0 → b+6*c+9*d=0 →
      a=3*c+6*d ∧ b= -6*c-9*d ∧ Q a b c d = 12*c^2-36*d^2) ∧
    (¬ ∃ u v : ℂ, ∀ x y : ℂ, 12*x^2-36*y^2 = (u*x+v*y)^2) ∧
    (∀ (r s t w : ℂ), r+s+t+w=0 → s+2*t+3*w=0 → s+4*t+9*w=0 →
       s+8*t+27*w=0 → r=0 ∧ s=0 ∧ t=0 ∧ w=0) ∧
    (∀ (x y : ℂ), y^2=x^10+1 → (y-x^5)*(y+x^5)=1) ∧
    ∀ (c b y : ℂ), y ≠ 0 → (c+b*y)^2/y^2 = c^2/y^2+2*c*b/y+b^2 := by
  sorry
end OMA.S_mo_507818
