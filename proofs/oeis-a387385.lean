import OMAStatements.S_oeis_a387385

namespace OMA.X_oeis_a387385

theorem zero_mem (parts : List ℕ) : 0 ∈ OMA.S_oeis_a387385.offsets parts := by
  unfold OMA.S_oeis_a387385.offsets
  rw [List.mem_toFinset]
  cases parts <;> simp [List.scanl]

end OMA.X_oeis_a387385

theorem OMA.solution : type_of% @OMA.S_oeis_a387385.main := by
  intro hc parts _ hadm
  have hinf := hc _ hadm
  have h0 := OMA.X_oeis_a387385.zero_mem parts
  obtain ⟨t, ht⟩ := hinf.nonempty
  have hne : (OMA.S_oeis_a387385.starts parts).Nonempty :=
    ⟨t, by simpa using ht 0 h0, ht⟩
  have hmem := Nat.sInf_mem hne
  exact ⟨⟨hmem, fun x hx => Nat.sInf_le hx⟩, hmem.1⟩
