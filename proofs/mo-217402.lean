import OMAStatements.S_mo_217402

namespace OMA.P_mo_217402

theorem solution : type_of% @OMA.S_mo_217402.main := by
  intro R _ q n m f hqf hnf hmul
  have hcop : IsCoprime (q * n) f := hqf.mul_left hnf
  rw [hmul] at hcop
  obtain ⟨a, b, hab⟩ := hcop
  exact isUnit_iff_exists_inv.mpr ⟨a * m + b, by linear_combination hab⟩

end OMA.P_mo_217402

theorem OMA.solution : type_of% @OMA.S_mo_217402.main :=
  OMA.P_mo_217402.solution
