import OMAStatements.S_mo_420327

private theorem dvd_pow_sub_one {m a e : ℕ}
    (h : (a : ZMod m) ^ e = 1) : m ∣ a ^ e - 1 := by
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.sub_mod_eq_zero_of_mod_eq
  simpa only [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val h

theorem OMA.solution : type_of% @OMA.S_mo_420327.main := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · apply dvd_pow_sub_one
    change (2 : ZMod 1194649) ^ 1092 = 1
    reduce_mod_char
  · apply dvd_pow_sub_one
    change (2 : ZMod 12327121) ^ 3510 = 1
    reduce_mod_char
  · norm_num [OMA.S_mo_420327.geometricQuotient]
