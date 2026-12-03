import OMAStatements.S_mo_53739

namespace OMA.P_mo_53739

open OMA.S_mo_53739

theorem solution : ∀ c : ℝ, 0 < c →
    (∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun y : ℝ => (y+c)⁻¹) (-((x+c)^2)⁻¹) x ∧
      HasDerivAt (fun y : ℝ => -((y+c)^2)⁻¹) (2*((x+c)⁻¹)^3) x) ∧
    ((0 : ℝ)+1)⁻¹ = 1 ∧ ((1 : ℝ)+1)⁻¹ = 1/2 ∧
    -(((0 : ℝ)+1)^2)⁻¹ = -1 := by
  intro c hc
  refine ⟨fun x hx => ?_, by norm_num, by norm_num, by norm_num⟩
  have hpos : 0 < x + c := by linarith
  have hne : x + c ≠ 0 := hpos.ne'
  have hlin : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id x).add_const c
  constructor
  · refine (hlin.inv hne).congr_deriv ?_
    ring
  · have hsq : HasDerivAt (fun y : ℝ => (y + c) ^ 2) (2 * (x + c)) x := by
      refine (hlin.pow 2).congr_deriv ?_
      ring
    refine (hsq.inv (pow_ne_zero 2 hne)).neg.congr_deriv ?_
    field_simp [hne]

end OMA.P_mo_53739

theorem OMA.solution : type_of% @OMA.S_mo_53739.main := OMA.P_mo_53739.solution
