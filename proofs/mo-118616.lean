import OMAStatements.S_mo_118616

namespace OMA.P_mo_118616

open OMA.S_mo_118616

theorem solution : ∀ (G : Type*) [CommGroup G] (f : G → ℂ),
    (∀ g, Summable fun x : G => ‖f (x*g)-f x‖^2) →
    ∀ g, Summable fun x : G => ‖f (g⁻¹*x)-f x‖^2 := by
  intro G _ f h g
  simpa [mul_comm] using h g⁻¹

end OMA.P_mo_118616

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := OMA.P_mo_118616.solution
