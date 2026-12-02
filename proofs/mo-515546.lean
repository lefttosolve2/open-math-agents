import OMAStatements.S_mo_515546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  obtain ⟨h2, hkn⟩ := hk
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
  have hqn : q ≤ n := le_trans (Nat.le_of_dvd (by omega) hqk) hkn
  have hq2 := hq.two_le
  constructor
  · intro hp
    have hd : q ∣ Nat.factorial n + k :=
      dvd_add (dvd_trans (Nat.dvd_factorial hq.pos hqn) (dvd_refl _)) hqk
    rcases hp.eq_one_or_self_of_dvd q hd with h | h
    · omega
    · have := Nat.factorial_pos n
      have : k ≥ q := Nat.le_of_dvd (by omega) hqk
      omega
  · intro hp
    have hpr : q ∣ primorial n := by
      unfold primorial
      apply Finset.dvd_prod_of_mem
      simp [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hq⟩
    have hd : q ∣ primorial n + k := dvd_add hpr hqk
    rcases hp.eq_one_or_self_of_dvd q hd with h | h
    · omega
    · have := primorial_pos n
      have : k ≥ q := Nat.le_of_dvd (by omega) hqk
      omega
