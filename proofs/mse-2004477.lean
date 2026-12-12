import OMAStatements.S_mse_2004477
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2004477.main := by
  intro n hn
  have hrefl : ∑ j ∈ Finset.Ico 1 n, (n - j) ^ n = ∑ j ∈ Finset.Ico 1 n, j ^ n := by
    have := Finset.sum_Ico_reflect (fun j => j ^ n) 1 (show n ≤ n + 1 by omega)
    simpa using this
  have h2 : n ∣ ∑ j ∈ Finset.Ico 1 n, (j ^ n + (n - j) ^ n) := by
    apply Finset.dvd_sum
    intro j hj
    rw [Finset.mem_Ico] at hj
    have := hn.nat_add_dvd_pow_add_pow j (n - j)
    rwa [show j + (n - j) = n by omega] at this
  rw [Finset.sum_add_distrib, hrefl, ← two_mul] at h2
  have hc : Nat.Coprime n 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have := Nat.odd_iff.mp hn
    omega
  exact (Nat.Coprime.dvd_mul_left hc).mp h2
