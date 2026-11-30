import OMAStatements.S_oeis_a019459

-- Problem: OEIS A019459, the stated g.f. with the entry's offset 1
-- Upstream: formal-conjectures statements/oeis-a019459.lean (declaration OMA.S_oeis_a019459.main)
-- Disproof: the constant coefficient of the left side is 0, while P(0)/Q(0) = 1/1 = 1.

namespace OMA.P_oeis_a019459

open PowerSeries OMA.S_oeis_a019459

theorem cP : constantCoeff P = 1 := by
  simp [P]

theorem cQ : constantCoeff Q = 1 := by
  simp [Q]

end OMA.P_oeis_a019459

open PowerSeries OMA.P_oeis_a019459 OMA.S_oeis_a019459 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a019459.main) := by
  intro h
  have h0 := congrArg (fun f : PowerSeries ℚ => coeff 0 f) h
  simp only [coeff_mk, if_pos rfl, coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_inv, cP, cQ] at h0
  norm_num at h0
