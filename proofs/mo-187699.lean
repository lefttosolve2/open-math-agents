import OMAStatements.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => (Nat.dvd_prime hp).mp hd, fun a b => ?_⟩
  have h2 := hp.two_le
  constructor
  · intro h
    rcases b with _ | _ | b
    · left; simpa using h
    · right; simp at h; omega
    · exfalso; nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
