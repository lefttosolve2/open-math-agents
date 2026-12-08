import OMAStatements.S_mo_81729
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81729.main := by
  intro n hn
  have hpow : 2^n = 4 * 2^(n-2) := by
    conv_lhs => rw [show n = 2 + (n-2) by omega, pow_add]
    rfl
  have hp0 : 0 < 2^(n-2) := by positivity
  generalize hm : 2^n - 1 = m
  have hm2 : 2 ≤ m := by omega
  have hmod : m % 4 = 3 := by omega
  constructor
  · intro hc
    by_contra hp
    obtain ⟨a, ⟨b, hab⟩, ha, ham⟩ := Nat.exists_dvd_of_not_prime2 hm2 hp
    have hb : 2 ≤ b := by
      by_contra! h
      interval_cases b <;> simp_all
    have hne : a ≠ b := by
      rintro rfl
      have hl : a % 4 < 4 := Nat.mod_lt _ (by decide)
      rw [hab, Nat.mul_mod] at hmod
      interval_cases a % 4 <;> simp_all
    have hbm : b < m := by nlinarith
    have := Finset.card_le_card (show ({1, a, b, m} : Finset ℕ) ⊆ m.divisors by
      simp [Finset.insert_subset_iff]
      exact ⟨by omega, ⟨⟨b, hab⟩, by omega⟩, ⟨a, by rw [hab, mul_comm]⟩, by omega⟩)
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp [hne]; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton] at this
    omega
  · intro hp
    rw [hp.divisors, Finset.card_pair (by omega)]; norm_num
