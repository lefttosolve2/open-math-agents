import OMAStatements.S_mo_219550

theorem OMA.solution : type_of% @OMA.S_mo_219550.main := by
  refine ⟨?_, by decide, by decide, by decide⟩
  rintro d ⟨k,hk⟩ hp hq
  have hn : ¬ 3 ∣ 5+d := fun h => by have := hp.eq_one_or_self_of_dvd 3 h; omega
  have hm : ¬ 3 ∣ 7+d := fun h => by have := hq.eq_one_or_self_of_dvd 3 h; omega
  have hdecomp := Nat.mod_add_div d 6
  have h6 := Nat.mod_lt d (by decide : 0 < 6)
  interval_cases hh : d % 6
  · exact Nat.dvd_of_mod_eq_zero hh
  · omega
  · exact False.elim (hm ⟨2*(d/6)+3, by omega⟩)
  · omega
  · exact False.elim (hn ⟨2*(d/6)+3, by omega⟩)
  · omega
