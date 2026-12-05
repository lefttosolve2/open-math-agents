import OMAReductions.R_oeis_a346275_R2

-- Step oeis-a346275.R2.H2: hypothesis H2 of reduction oeis-a346275.R2
-- Credit: @ToshikiShimizu

theorem OMA.solution : OMA.R_oeis_a346275_R2.H2 := by
  intro p n hp hord hpn hndvd
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by
    by_contra hle
    have h1 : p - 1 = 1 := by
      have := hp.two_le
      omega
    exact hndvd (by rw [h1]; exact one_dvd n)
  have : NeZero (p - 1) := ⟨by omega⟩
  have htwo_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  set R := (10 ^ n - 1) / 9
  have hR_id : 9 * R + 1 = 10 ^ n := by
    have hdvd : 9 ∣ 10 ^ n - 1 := Nat.sub_one_dvd_pow_sub_one 10 n
    have hmul : 9 * R = 10 ^ n - 1 := Nat.mul_div_cancel' hdvd
    have hpos : 1 ≤ 10 ^ n := Nat.one_le_pow n 10 (by omega)
    omega
  have hR_ne : (R : ZMod p) ≠ 0 := by
    intro hz
    have hcast := congrArg (fun x : ℕ => (x : ZMod p)) hR_id
    push_cast at hcast
    rw [hz, mul_zero, zero_add] at hcast
    exact hndvd (hord ▸ orderOf_dvd_of_pow_eq_one hcast.symm)
  have hprim : IsPrimitiveRoot (10 : ZMod p) (p - 1) := IsPrimitiveRoot.iff_orderOf.mpr hord
  have htarget_ne : -(R : ZMod p) / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hR_ne) htwo_ne
  obtain ⟨i, hi, heq⟩ := hprim.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htarget_ne)
  refine ⟨i, by omega, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  change ((R + 2 * 10 ^ i : ℕ) : ZMod p) = 0
  push_cast
  rw [heq]
  field_simp [htwo_ne]
  ring
