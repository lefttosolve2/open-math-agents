import OMAStatements.S_mo_136886

theorem OMA.solution : type_of% @OMA.S_mo_136886.main := fun z a b =>
  ⟨fun h => ⟨fun p hp d => h p hp (d.mul_right b), fun p hp d => h p hp (d.mul_left a)⟩,
   fun ⟨ha, hb⟩ p hp d => (hp.dvd_mul.1 d).elim (ha p hp) (hb p hp)⟩
