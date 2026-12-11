import OMAStatements.S_mse_1697145
import Mathlib

namespace OMA1697145

theorem cover : ∀ r < 36, ∃ p ∈ ({3, 5, 7, 13, 19, 37, 73} : Finset ℕ),
    (78557 * 2 ^ r + 1) % p = 0 := by
  decide +kernel

theorem gen (p j n : ℕ) (hp1 : p ∣ 140100870) (hp2 : 2 ^ 36 % p = 1 % p)
    (hp3 : (78557 * 2 ^ (n % 36) + 1) % p = 0) :
    p ∣ (78557 + 140100870 * j) * 2 ^ n + 1 := by
  have e1 : 78557 + 140100870 * j ≡ 78557 [MOD p] := by
    obtain ⟨c, hc⟩ := hp1
    rw [hc]
    calc 78557 + p * c * j = 78557 + p * (c * j) := by ring
      _ ≡ 78557 [MOD p] := by simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  have e2 : 2 ^ n ≡ 2 ^ (n % 36) [MOD p] := by
    have h36 : 2 ^ 36 ≡ 1 [MOD p] := hp2
    calc 2 ^ n = (2 ^ 36) ^ (n / 36) * 2 ^ (n % 36) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      _ ≡ 1 ^ (n / 36) * 2 ^ (n % 36) [MOD p] := (h36.pow _).mul_right _
      _ = 2 ^ (n % 36) := by rw [one_pow, one_mul]
  have e3 : (78557 + 140100870 * j) * 2 ^ n + 1 ≡ 78557 * 2 ^ (n % 36) + 1 [MOD p] :=
    ((e1.mul e2).add_right 1)
  exact (Nat.modEq_zero_iff_dvd.mp (e3.trans hp3))

end OMA1697145

open OMA.S_mse_1697145 in
theorem OMA.solution : type_of% @OMA.S_mse_1697145.main := by
  intro j
  refine ⟨⟨70050435 * j + 39278, by unfold coefficient; ring⟩, fun n hprime => ?_⟩
  obtain ⟨p, hpS, hp⟩ := OMA1697145.cover (n % 36) (Nat.mod_lt _ (by norm_num))
  have hdvd : p ∣ coefficient j * 2 ^ n + 1 := by
    unfold coefficient
    apply OMA1697145.gen p j n _ _ hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hp2 : 2 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hp73 : p ≤ 73 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpS
    rcases hpS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hbig : 78557 ≤ coefficient j * 2 ^ n := by
    unfold coefficient
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    nlinarith
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
  · omega
  · omega
