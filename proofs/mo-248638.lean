import OMAStatements.S_mo_248638

open OMA.S_mo_248638 in
theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · intro a b hab
      apply Subtype.ext
      have he : d a.1 = d b.1 := congrArg Subtype.val hab
      exact (h m (d b.1) (by rw [comm, b.2])).unique ⟨a.2, he⟩ ⟨b.2, rfl⟩
    · intro b
      obtain ⟨a, ⟨ha, hd⟩, _⟩ := h m b.1 b.2
      exact ⟨⟨a, ha⟩, Subtype.ext hd⟩
  · intro h m b hb
    obtain ⟨a, ha⟩ := (h m).surjective ⟨b, hb⟩
    refine ⟨a.1, ⟨a.2, congrArg Subtype.val ha⟩, ?_⟩
    intro a' ha'
    have he : fiberMap f p q d comm m ⟨a', ha'.1⟩ = fiberMap f p q d comm m a :=
      (Subtype.ext ha'.2).trans ha.symm
    exact congrArg Subtype.val ((h m).injective he)
