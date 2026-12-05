import OMAStatements.S_mo_248638
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · rintro ⟨t1, h1⟩ ⟨t2, h2⟩ h12
      have hd : d t1 = d t2 := congrArg Subtype.val h12
      obtain ⟨t, _, huniq⟩ := h m (d t1) (by rw [comm, h1])
      apply Subtype.ext
      show t1 = t2
      rw [huniq t1 ⟨h1, rfl⟩, huniq t2 ⟨h2, hd.symm⟩]
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht1, ht2⟩, _⟩ := h m u hu
      exact ⟨⟨t, ht1⟩, Subtype.ext ht2⟩
  · intro h m u hu
    obtain ⟨⟨t, ht⟩, htu⟩ := (h m).2 ⟨u, hu⟩
    have hdt : d t = u := congrArg Subtype.val htu
    refine ⟨t, ⟨ht, hdt⟩, ?_⟩
    rintro t' ⟨ht', hdt'⟩
    have h1 : OMA.S_mo_248638.fiberMap f p q d comm m ⟨t', ht'⟩
        = OMA.S_mo_248638.fiberMap f p q d comm m ⟨t, ht⟩ := by
      apply Subtype.ext
      show d t' = d t
      rw [hdt', hdt]
    exact congrArg Subtype.val ((h m).1 h1)
