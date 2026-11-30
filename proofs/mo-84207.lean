import OMAStatements.S_mo_84207
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hc
  have hpos : ∀ a ∈ S, 1 ≤ a ∧ a ≤ n := fun a ha => Finset.mem_Icc.1 (hS ha)
  have hodd : ∀ a ∈ S, Odd (a / 2 ^ a.factorization 2) := by
    intro a ha
    have ha0 : a ≠ 0 := by have := (hpos a ha).1; omega
    exact Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two ha0)
  have hdec : ∀ a : ℕ, 2 ^ a.factorization 2 * (a / 2 ^ a.factorization 2) = a :=
    fun a => Nat.ordProj_mul_ordCompl_eq_self a 2
  have hmaps : ∀ a ∈ S, (a / 2 ^ a.factorization 2) / 2 ∈ Finset.range ((n + 1) / 2) := by
    intro a ha
    rw [Finset.mem_range]
    obtain ⟨t, ht⟩ := hodd a ha
    have hle : a / 2 ^ a.factorization 2 ≤ a := Nat.div_le_self _ _
    have := (hpos a ha).2
    omega
  have hcard : (Finset.range ((n + 1) / 2)).card < S.card := by simpa using hc
  obtain ⟨a, ha, b, hb, hab, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hoe : a / 2 ^ a.factorization 2 = b / 2 ^ b.factorization 2 := by
    obtain ⟨s, hs⟩ := hodd a ha
    obtain ⟨t, ht⟩ := hodd b hb
    omega
  rcases le_total (a.factorization 2) (b.factorization 2) with h | h
  · refine ⟨a, ha, b, hb, hab, ?_⟩
    rw [← hdec a, ← hdec b, hoe]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) _
  · refine ⟨b, hb, a, ha, fun e => hab e.symm, ?_⟩
    rw [← hdec a, ← hdec b, hoe]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 h) _
