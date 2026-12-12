import OMAStatements.S_mse_286507
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_286507.main := by
  intro G _ _ h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show Nat.card G ≠ 1 by omega)
  haveI := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hpd
  exact ⟨g, hg ▸ hp⟩
