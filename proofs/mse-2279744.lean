import OMAStatements.S_mse_2279744
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2279744.main := by
  ext ⟨p, q⟩
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hq, h⟩
    have h' : p ^ 2 = 2 * q ^ 2 + 1 := by omega
    have h2 : 2 ∣ q ^ 2 := by
      rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
      · exfalso
        have e : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
        omega
      · obtain ⟨j, hj⟩ := Nat.even_mul_succ_self k
        have e : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        exact ⟨2 * j, by omega⟩
    have hq2 : q = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp (Nat.prime_two.dvd_of_dvd_pow h2)).symm
    subst hq2
    have h9 : p ^ 2 = 3 ^ 2 := by
      norm_num at h'
      norm_num
      exact h'
    exact ⟨Nat.pow_left_injective (by norm_num) h9, rfl⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
