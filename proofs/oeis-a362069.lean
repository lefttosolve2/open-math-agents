import OMAStatements.S_oeis_a362069

open OMA.S_oeis_a362069

abbrev ds (a : ℕ) := (Nat.digits 10 a).sum

theorem SP (m a b : ℕ) (ha : a < 1000) (hb : 0 < b) : ds (a + 10^(m+3)*b) = ds a + ds b := by
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (show (Nat.digits 10 a).length ≤ m+3 by
    have : (Nat.digits 10 a).length ≤ 3 := (Nat.digits_length_le_iff (by decide) a).2 ha; omega)
  rw [hz]
  simpa [ds] using congrArg List.sum (Nat.digits_append_zeroes_append_digits (b := 10) (k := z) (n := a) (by decide) hb).symm

theorem OMA.solution : type_of% @OMA.S_oeis_a362069.main := Set.infinite_of_forall_exists_gt fun m => by
  let T : ℕ := 10^(m+3)
  let k := T^2+16*T+18
  have d : ds (k^2) = 46 ∧ ds ((k+1)^2) = 45 := by
    rw [show k^2 = 324 + T*(576 + T*(292 + T*(32 + T*1))) by ring,
      show (k+1)^2 = 361 + T*(608 + T*(294 + T*(32 + T*1))) by ring]
    constructor <;> simp (disch := first | decide | positivity) only [SP, T] <;> decide
  refine ⟨k, ⟨⟨T+8, ?_⟩, T+8, ?_⟩, ?_⟩
  · change k + ds (k^2) = _
    simp only [d.1, k]
    ring
  · change k+1 + ds ((k+1)^2) = _
    simp only [d.2, k]
    ring
  · have := Nat.lt_pow_self (n := m) (by decide : 1 < 10)
    have := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : m ≤ m+3)
    omega
