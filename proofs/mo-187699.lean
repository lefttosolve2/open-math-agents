import OMAStatements.S_mo_187699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun _ hd => (Nat.dvd_prime hp).mp hd, fun a b => ⟨?_, ?_⟩⟩
  · intro h
    have hp0 := hp.pos
    have hb : b ≤ 1 := by
      by_contra! hb
      have hmul : p * 2 ≤ p * b := Nat.mul_le_mul_left p (by omega)
      omega
    interval_cases b <;> simp_all <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
