import OMAStatements.S_mse_643153
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_643153.main := by
  intro G _ _ p hp hp2 hG H hN hH
  obtain ⟨y, hy1, hyu⟩ := (Nat.card_eq_two_iff' (1 : H)).mp hH
  have hy1G : (y : G) ≠ 1 := fun e => hy1 (Subtype.ext e)
  have honlyy : ∀ z ∈ H, z = 1 ∨ z = (y : G) := by
    intro z hz
    by_cases hz1 : (⟨z, hz⟩ : H) = 1
    · left
      exact congrArg Subtype.val hz1
    · right
      exact congrArg Subtype.val (hyu ⟨z, hz⟩ hz1)
  obtain ⟨h, hh1, hhH, honly⟩ : ∃ h : G, h ≠ 1 ∧ h ∈ H ∧ ∀ z ∈ H, z = 1 ∨ z = h := ⟨y, hy1G, y.2, honlyy⟩
  have hcomm : ∀ g : G, Commute h g := by
    intro g
    have hc : g * h * g⁻¹ ∈ H := hN.conj_mem h hhH g
    rcases honly _ hc with e | e
    · exfalso
      apply hh1
      have : h = g⁻¹ * (g * h * g⁻¹) * g := by group
      rw [this, e]
      group
    · show h * g = g * h
      calc h * g = g * h * g⁻¹ * g := by rw [e]
        _ = g * h := by group
  have hoh : orderOf h = 2 := by
    have hd : orderOf h ∣ 2 := by
      rw [← hH]
      exact Subgroup.orderOf_dvd_natCard H hhH
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with e | e
    · exact absurd (orderOf_eq_one_iff.mp e) hh1
    · exact e
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (by rw [hG]; exact dvd_mul_left p 2)
  have hcop : Nat.Coprime (orderOf h) (orderOf g) := by
    rw [hoh, hg]
    exact (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hord : orderOf (h * g) = Nat.card G := by
    rw [(hcomm g).orderOf_mul_eq_mul_orderOf_of_coprime hcop, hoh, hg, hG]
  exact isCyclic_of_orderOf_eq_card (h * g) hord
