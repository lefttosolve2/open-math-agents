import OMAStatements.S_mo_239685

namespace OMA.P_mo_239685
open OMA.S_mo_239685

theorem solution : ∀ (R : Type) [Ring R] (h : R) (β : R → R → R),
    (∀ x, h*x = x*h) → (∀ x, h*x = 0 → x = 0) →
    (∀ x y, h*β x y = x*y-y*x) →
    ∀ x y z, β (β x y) z + β (β y z) x + β (β z x) y = 0 := by
  intro R _ h β hcomm hreg hβ x y z
  have hstep : ∀ a b c : R,
      h * (h * β (β a b) c) = (a * b - b * a) * c - c * (a * b - b * a) := by
    intro a b c
    rw [hβ (β a b) c, mul_sub, ← mul_assoc, hβ a b]
    have hc : h * (c * β a b) = c * (h * β a b) := by
      rw [← mul_assoc, hcomm c, mul_assoc]
    rw [hc, hβ a b]
  apply hreg
  apply hreg
  rw [mul_add, mul_add, mul_add, mul_add, hstep x y z, hstep y z x, hstep z x y]
  noncomm_ring

end OMA.P_mo_239685

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := OMA.P_mo_239685.solution
