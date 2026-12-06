import OMAStatements.S_mo_420243

-- Reduction mo-420243.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_420243_R1

open OMA.S_mo_420243

def H1 : Prop := (∀ a b c z w : ℂ, cubic a b c z w → z ≠ a →
    quartic a b c (X a b z w) (Y a b z w) ∧
    Z a (X a b z w) (Y a b z w) = z ∧
    W a b (X a b z w) (Y a b z w) = w)

def H2 : Prop := (∀ a b c x y : ℂ, quartic a b c x y → x^2-y-3*a ≠ 0 →
    cubic a b c (Z a x y) (W a b x y) ∧ Z a x y ≠ a ∧
    X a b (Z a x y) (W a b x y) = x ∧
    Y a b (Z a x y) (W a b x y) = y)

def H3 : Prop := (∀ a b c z w dz dw : ℂ, cubic a b c z w → z ≠ a →
    2*w*dw = (12*z^2-(3*a^2+c))*dz →
    w*((dw*(z-a)-(w-b)*dz)/(2*(z-a)^2)) = -Y a b z w*dz)

def H4 : Prop := (∀ a b c z w : ℂ, cubic a b c z w → z ≠ a → w+b ≠ 0 →
    X a b z w = (4*z^2+4*a*z+a^2-c)/(2*(w+b))) ∧ (∀ a b c x y : ℂ, quartic a b c x y → x ≠ 0 →
    let u := 1/x; let v := y/x^2
    v^2 = 1-6*a*u^2+4*b*u^3+c*u^4 ∧
      ∀ dx : ℂ, dx/y = -((-dx/x^2)/v)) ∧ (∀ a b c : ℂ, H a b c 0 1 0 = 0 ∧
    deriv (fun u => H a b c u 1 0) 0 = 0 ∧
    deriv (fun v => H a b c 0 v 0) 1 = 0 ∧
    deriv (fun t => H a b c 0 1 t) 0 = 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_420243.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_420243_R1
