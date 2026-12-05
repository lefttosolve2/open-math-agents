import OMAStatements.S_mo_248638

open OMA.S_mo_248638

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · intro a b hab
      apply Subtype.ext
      have hd : d a.1 = d b.1 := congrArg Subtype.val hab
      obtain ⟨t, ht, htuniq⟩ := h m (d a.1) (by rw [comm, a.2])
      have ha : a.1 = t := htuniq a.1 ⟨a.2, rfl⟩
      have hb : b.1 = t := htuniq b.1 ⟨b.2, hd.symm⟩
      exact ha.trans hb.symm
    · intro u
      obtain ⟨t, ht, _⟩ := h m u.1 u.2
      refine ⟨⟨t, ht.1⟩, ?_⟩
      exact Subtype.ext ht.2
  · intro h m u hu
    obtain ⟨t, ht⟩ := (h m).surjective ⟨u, hu⟩
    refine ⟨t.1, ⟨t.2, congrArg Subtype.val ht⟩, ?_⟩
    intro s hs
    have hs' : fiberMap f p q d comm m ⟨s, hs.1⟩ = fiberMap f p q d comm m t := by
      apply Subtype.ext
      exact hs.2.trans (congrArg Subtype.val ht).symm
    exact congrArg Subtype.val ((h m).injective hs')