import OMAStatements.S_mse_2691390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2691390.main := by
  rintro n hn ⟨h0, h1, h2, h3⟩
  have aux : ∀ r : ℕ, r.Prime → 3 ∣ r → r = 3 := fun r hr hd =>
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd).symm
  have hc : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hc with h | h | h
  · have e := aux n h0 (by omega)
    subst e
    norm_num at h3
  · have e := aux (n + 20) h2 (by omega)
    omega
  · have e := aux (n + 10) h1 (by omega)
    omega
