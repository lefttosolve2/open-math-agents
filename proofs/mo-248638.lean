import OMAStatements.S_mo_248638
import Mathlib

open OMA.S_mo_248638

theorem OMA.solution : type_of% @OMA.S_mo_248638.main := by
  intro M N T U f p q d comm
  constructor
  · intro h m
    constructor
    · rintro ⟨t1, h1⟩ ⟨t2, h2⟩ e
      have e' : d t1 = d t2 := congrArg Subtype.val e
      have hu : q (d t1) = f m := by rw [comm, h1]
      obtain ⟨t, _, ht⟩ := h m (d t1) hu
      have a1 := ht t1 ⟨h1, rfl⟩
      have a2 := ht t2 ⟨h2, e'.symm⟩
      exact Subtype.ext (a1.trans a2.symm)
    · rintro ⟨u, hu⟩
      obtain ⟨t, ⟨htm, htu⟩, _⟩ := h m u hu
      exact ⟨⟨t, htm⟩, Subtype.ext htu⟩
  · intro h m u hu
    obtain ⟨⟨t, htm⟩, ht⟩ := (h m).2 ⟨u, hu⟩
    have htu : d t = u := congrArg Subtype.val ht
    refine ⟨t, ⟨htm, htu⟩, ?_⟩
    rintro t' ⟨h1, h2⟩
    have := (h m).1 (a₁ := ⟨t', h1⟩) (a₂ := ⟨t, htm⟩) (Subtype.ext (h2.trans htu.symm))
    exact congrArg Subtype.val this
