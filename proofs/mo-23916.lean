import OMAStatements.S_mo_23916

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  let _ : Fact (Nat.Prime 622301) := ⟨by norm_num⟩
  have hbase : (113317 : ZMod 622301) ≠ 0 := by decide
  have hperiod : (113317 : ZMod 622301) ^ 622300 = 1 :=
    ZMod.pow_card_sub_one_eq_one hbase
  have hinner : (202000 : ℕ) ^ 102007 % 622300 = 86500 := by
    apply (ZMod.natCast_eq_natCast_iff' _ 86500 622300).mp
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    reduce_mod_char
  have houter : (113317 : ZMod 622301) ^ 86500 = 151627 := by reduce_mod_char
  have reduced := (pow_eq_pow_mod (202000 ^ 102007) hperiod).trans (hinner ▸ houter)
  change ((113317 : ℕ) : ZMod 622301) ^ (202000 ^ 102007) = ((151627 : ℕ) : ZMod 622301) at reduced
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at reduced
  exact reduced
