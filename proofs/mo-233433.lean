import OMAStatements.S_mo_233433

theorem OMA.solution : type_of% @OMA.S_mo_233433.main := fun u v hu hv =>
  let ⟨i, hi⟩ := hv.2 u hu.1
  let ⟨j, hj⟩ := hu.2 v hv.1
  ⟨⟨i.length, fun p x hp => ⟨i ++ p, by rwa [hi p], by simp [Nat.add_comm]⟩⟩, ⟨j.length, fun p x hp => ⟨j ++ p, by rwa [hj p], by simp [Nat.add_comm]⟩⟩⟩
