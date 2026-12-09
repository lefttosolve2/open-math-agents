import OMAStatements.S_oeis_a181123

open OMA.S_oeis_a181123

theorem OMA.solution : type_of% @OMA.S_oeis_a181123.main := by
  constructor
  · refine ⟨28, by norm_num, ?_⟩
    unfold contains
    refine ⟨10, 6, by norm_num, by norm_num, by norm_num⟩
  · intro z hz hzcont
    unfold contains at hzcont
    rcases hzcont with ⟨x, y, hy, hyx, hcube⟩
    have hx : 0 < x := lt_of_lt_of_le hy hyx
    have hy3_le : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hyx 3
    have hx3 : x ^ 3 = y ^ 3 + z ^ 3 := by
      calc
        x ^ 3 = (x ^ 3 - y ^ 3) + y ^ 3 := (Nat.sub_add_cancel hy3_le).symm
        _ = z ^ 3 + y ^ 3 := by rw [hcube]
        _ = y ^ 3 + z ^ 3 := by rw [Nat.add_comm]
    have hEq : y ^ 3 + z ^ 3 = x ^ 3 := hx3.symm
    have hFLT : y ^ 3 + z ^ 3 ≠ x ^ 3 := by
      simpa using (fermatLastTheoremThree (a := y) (b := z) (c := x)
        (by omega) (by omega) (by omega))
    exact hFLT hEq
