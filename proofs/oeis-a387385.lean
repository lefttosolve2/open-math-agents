import OMAStatements.S_oeis_a387385

open OMA.S_oeis_a387385

theorem OMA.solution : type_of% @OMA.S_oeis_a387385.main := by
  intro h parts _ ha
  have hz : 0 ∈ offsets parts := by cases parts <;> simp [offsets, List.scanl]
  have ht := (h (offsets parts) ha).nonempty
  obtain ⟨p, hp⟩ := ht
  have hp' : p ∈ starts parts := ⟨by simpa using hp 0 hz, hp⟩
  have hs : IsLeast (starts parts) (entry parts) :=
    ⟨Nat.sInf_mem ⟨p, hp'⟩, fun x hx => Nat.sInf_le hx⟩
  exact ⟨hs, hs.1.1⟩
