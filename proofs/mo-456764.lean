import OMAStatements.S_mo_456764

open OMA.S_mo_456764


namespace OMA.S_mo_456764

lemma twelve_dvd (a : ℤ) : (12 : ℤ) ∣ a ^ 2 * (a ^ 2 - 1) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 * (a ^ 2 - 1)) 12).mp
  push_cast
  generalize hx : (a : ZMod 12) = x
  fin_cases x <;> norm_num <;> exact ZMod.natCast_self 12

lemma hundred_twenty_dvd (a : ℤ) : (120 : ℤ) ∣ a ^ 3 * (a ^ 4 - 1) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 3 * (a ^ 4 - 1)) 120).mp
  push_cast
  generalize hx : (a : ZMod 120) = x
  fin_cases x <;> norm_num <;> exact ZMod.natCast_self 120

end OMA.S_mo_456764

theorem OMA.solution : type_of% @OMA.S_mo_456764.main := by
  intro k hk1 hk2 a
  interval_cases k
  · norm_num [bernoulli]
    use a ^ 2 * (a ^ 2 - 1) / 12
    rw [Int.cast_div (twelve_dvd a) (by norm_num)]
    push_cast
    ring
  · norm_num [bernoulli, bernoulli'_four]
    use - (a ^ 3 * (a ^ 4 - 1) / 120)
    rw [Int.cast_neg, Int.cast_div (hundred_twenty_dvd a) (by norm_num)]
    push_cast
    ring
