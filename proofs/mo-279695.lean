import OMAStatements.S_mo_279695
open OMA.S_mo_279695
namespace OMAAux_S_mo_279695

theorem main_aux : ∀ x y P Q : ℝ, x^2+y^2 ≠ 0 → y*P-x*Q ≠ 0 →
  let c := (x^2+y^2)/(y*P-x*Q)
  (x*(c*Q)-y*(c*P))/(x^2+y^2) = -1  := by
  intro x y P Q h1 h2 c
  have e : x * (c * Q) - y * (c * P) = -(c * (y * P - x * Q)) := by ring
  have e2 : c * (y * P - x * Q) = x ^ 2 + y ^ 2 := by
    simp only [c]
    exact div_mul_cancel₀ _ h2
  rw [e, e2, neg_div, div_self h1]
end OMAAux_S_mo_279695

theorem OMA.solution : type_of% @OMA.S_mo_279695.main := by exact @OMAAux_S_mo_279695.main_aux
