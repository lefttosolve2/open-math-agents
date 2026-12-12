import OMAStatements.S_mo_187699

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => (Nat.dvd_prime hp).mp hd, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · have h2 := hp.two_le
    rcases b with _ | _ | b
    · left; simp at h; exact ⟨h, rfl⟩
    · right; simp at h; exact ⟨h, rfl⟩
    · exfalso; nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
