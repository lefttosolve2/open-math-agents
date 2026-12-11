import OMAStatements.S_mse_664349
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_664349.main := by
  intro G _ _ h
  by_cases h1 : Nat.card G = 1
  · exact Or.inl h1
  right
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  haveI := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hpd
  have hx1 : x ≠ 1 := by
    intro e
    rw [e, orderOf_one] at hx
    exact hp.one_lt.ne hx
  rw [← Subgroup.card_top (G := G), ← h x hx1, Nat.card_zpowers, hx]
  exact hp
