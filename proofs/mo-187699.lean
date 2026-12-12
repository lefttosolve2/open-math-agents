import OMAStatements.S_mo_187699
import Mathlib

-- Divisors of a prime are 1 and p. For a + p b = p: b = 0 gives a = p, b = 1 gives a = 0, and
-- b >= 2 is impossible since p b >= 2 p > p.

theorem OMA.solution : type_of% @OMA.S_mo_187699.main := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ?_⟩
  have hp2 := hp.two_le
  constructor
  · intro h
    rcases Nat.lt_or_ge b 2 with hb | hb
    · interval_cases b
      · left; constructor <;> omega
      · right; constructor <;> omega
    · exfalso
      have : p * 2 ≤ p * b := Nat.mul_le_mul_left p hb
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring
