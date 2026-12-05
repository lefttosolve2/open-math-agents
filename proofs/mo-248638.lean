import OMAStatements.S_mo_248638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · intro t₁ t₂ hEq
      have hd : d t₁.1 = d t₂.1 := congrArg Subtype.val hEq
      have hq : q (d t₁.1) = f m := by rw [comm, t₁.2]
      exact Subtype.ext ((h m (d t₁.1) hq).unique ⟨t₁.2, rfl⟩ ⟨t₂.2, hd.symm⟩)
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨ht, hd⟩, _⟩ := h m u hu
      exact ⟨⟨t, ht⟩, Subtype.ext hd⟩
  · intro h m u hu
    obtain ⟨⟨t, ht⟩, hmap⟩ := (h m).2 ⟨u, hu⟩
    have hd : d t = u := congrArg Subtype.val hmap
    refine ⟨t, ⟨ht, hd⟩, ?_⟩
    rintro t' ⟨ht', hd'⟩
    have key : (⟨t', ht'⟩ : {t // p t = m}) = ⟨t, ht⟩ := by
      apply (h m).1
      apply Subtype.ext
      show d t' = d t
      rw [hd', hd]
    exact congrArg Subtype.val key
