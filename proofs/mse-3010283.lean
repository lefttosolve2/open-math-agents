import OMAStatements.S_mse_3010283
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3010283.main := by
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hq⟩
    by_contra hne
    have h2 := hp.two_le
    rcases (by omega : p = 2 ∨ 3 < p) with rfl | hgt
    · norm_num at hq
    · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      have h3 : p % 3 ≠ 0 := fun h0 => by
        have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
        omega
      have hsq : p ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod]
        rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h <;> rw [h]
      obtain ⟨k, hk⟩ : ∃ k, p = 2 * k + 1 := ⟨p / 2, by omega⟩
      have e : 2 ^ p = 4 ^ k * 2 := by
        rw [hk, pow_succ, pow_mul]
        norm_num
      have h4 : 4 ^ k % 3 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      have hd : 3 ∣ 2 ^ p + p ^ 2 := by omega
      have h16 : 16 ≤ p ^ 2 := by nlinarith
      have := hq.eq_one_or_self_of_dvd 3 hd
      omega
  · rintro rfl
    norm_num
