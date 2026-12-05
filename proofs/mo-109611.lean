import OMAStatements.S_mo_109611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109611.main := by
  intro G _ _ _
  obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  refine ⟨p, hp, ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  show ∃ P : Sylow p G, IsCyclic P
  obtain ⟨P⟩ : Nonempty (Sylow p G) := Sylow.nonempty
  refine ⟨P, ?_⟩
  have hP : IsPGroup p (P : Subgroup G) := P.isPGroup'
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hdvd : Nat.card (P : Subgroup G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
  have hcard : Nat.card (P : Subgroup G) = 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · rw [hk, h0, pow_zero]
    · exfalso
      have h1 : p ∣ Nat.card (P : Subgroup G) := by
        rw [hk]
        exact dvd_pow_self p hpos.ne'
      have h2 : p ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos (dvd_trans h1 hdvd)
      omega
  haveI : Subsingleton (P : Subgroup G) := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact isCyclic_of_subsingleton
