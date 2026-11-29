import OMAStatements.S_mo_187699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  have hp0 := hp.pos
  refine ⟨fun d hd => (Nat.dvd_prime hp).mp hd, fun a b => ⟨fun h => ?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos b with hb | hb
    · left
      subst hb
      exact ⟨by simpa using h, rfl⟩
    · right
      have hb1 : b = 1 := by
        by_contra hne
        have h2 : 2 ≤ b := by omega
        have := Nat.mul_le_mul_left p h2
        omega
      subst hb1
      exact ⟨by omega, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
