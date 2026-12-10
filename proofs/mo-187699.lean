import OMAStatements.S_mo_187699
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => (Nat.dvd_prime hp).mp hd, ?_⟩
  intro a b
  have := hp.pos
  constructor
  · intro h
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b
      · left; simp at h; exact ⟨h, rfl⟩
      · right; exact ⟨by omega, rfl⟩
    · nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
