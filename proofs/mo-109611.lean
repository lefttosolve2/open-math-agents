import OMAStatements.S_mo_109611
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_109611.main := by
  intro G _ _ _
  obtain ⟨p, hpgt, hp⟩ := Nat.exists_infinite_primes (Nat.card G + 1)
  refine ⟨p, hp, ?_⟩
  unfold OMA.S_mo_109611.HasCyclicSylow
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p G) := Sylow.nonempty
  refine ⟨P, ?_⟩
  have hcard : Nat.card P = p ^ (Nat.card G).factorization p := Sylow.card_eq_multiplicity P
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hnd : ¬ p ∣ Nat.card G := fun h => by
    have := Nat.le_of_dvd hpos h
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero] at hcard
  haveI : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact isCyclic_of_subsingleton
