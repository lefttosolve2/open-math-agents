import OMAStatements.S_oeis_a387385

open OMA.S_oeis_a387385 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387385.main := by
  intro tuples parts _ hadm
  have zeroOffset : 0 ∈ offsets parts := by
    cases parts <;> simp [offsets, List.scanl]
  obtain ⟨p, hp⟩ := (tuples _ hadm).nonempty
  have hits : ∀ h ∈ offsets parts, (p + h).Prime := hp
  have witness : (starts parts).Nonempty :=
    ⟨p, by simpa using hits 0 zeroOffset, hits⟩
  have least := Nat.sInf_mem witness
  exact ⟨⟨least, fun _ => Nat.sInf_le⟩, least.1⟩
