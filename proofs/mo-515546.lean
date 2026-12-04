import OMAStatements.S_mo_515546
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_515546.main := by
  intro n k hk
  rw [Finset.mem_Icc] at hk
  constructor
  · intro hp
    have hd : k ∣ Nat.factorial n + k :=
      Nat.dvd_add (Nat.dvd_factorial (by omega) hk.2) dvd_rfl
    rcases hp.eq_one_or_self_of_dvd k hd with h | h
    · omega
    · have := Nat.factorial_pos n
      omega
  · intro hp
    set p := k.minFac with hpdef
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have hpk : p ∣ k := Nat.minFac_dvd k
    have hple : p ≤ n := le_trans (Nat.minFac_le (by omega)) hk.2
    have hpr : p ∣ primorial n := by
      apply Finset.dvd_prod_of_mem
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hpp⟩
    have hd : p ∣ primorial n + k := Nat.dvd_add hpr hpk
    rcases hp.eq_one_or_self_of_dvd p hd with h | h
    · exact hpp.one_lt.ne' h
    · have := primorial_pos n
      have := Nat.minFac_le (show 0 < k by omega)
      omega
