import OMAStatements.S_mo_382398

namespace OMA.P_mo_382398

theorem solution : type_of% @OMA.S_mo_382398.main := by
  intro K F x x₀ t ht hK hF hvol
  have hint : 0 ≤ ∫ s in (0 : ℝ)..t, K t s * F (x s) :=
    intervalIntegral.integral_nonneg ht fun s hs => mul_nonneg (hK s hs) (hF s hs)
  linarith

end OMA.P_mo_382398

theorem OMA.solution : type_of% @OMA.S_mo_382398.main :=
  OMA.P_mo_382398.solution
