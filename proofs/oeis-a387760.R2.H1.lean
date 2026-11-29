import OMAReductions.R_oeis_a387760_R2
import Mathlib

/-!
For `k = 4 j` we have `3 ^ k = 81 ^ j ≡ 1 (mod 5)`, so `64 * 3 ^ k + 1 ≡ 65 ≡ 0 (mod 5)`.
This number exceeds `5`, hence it is not prime.
-/

theorem OMA.solution : OMA.R_oeis_a387760_R2.H1 := by
  intro k _ hk
  obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j := ⟨k / 4, by omega⟩
  rintro ⟨_, hp⟩
  have hmod : (64 * 3 ^ (4 * j) + 1) % 5 = 0 := by
    rw [pow_mul]
    norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  have hd : 5 ∣ 64 * 3 ^ (4 * j) + 1 := Nat.dvd_of_mod_eq_zero hmod
  have heq := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hd
  have hone : 1 ≤ 3 ^ (4 * j) := Nat.one_le_pow _ _ (by norm_num)
  omega
