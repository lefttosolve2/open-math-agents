import OMAReductions.R_oeis_a276495_R1
-- Step oeis-a276495.R1.H1: hypothesis H1 of reduction oeis-a276495.R1
-- Credit: @ehsanmok

/-!
Covering set {3, 5, 7, 13, 19, 37, 109} with period 36 (the order of 2 modulo each prime divides 36):
for every k, one of these primes divides 30666137 + 2^k. The de Polignac part is a finite check of
30666137 - 2^m for m ≤ 24.
-/

namespace OMA.A276495H1

theorem pow_mod_M (k : ℕ) : 2 ^ k % 104595855 = 2 ^ (k % 36) % 104595855 := by
  conv_lhs => rw [← Nat.div_add_mod k 36, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem table : ∀ r < 36,
    (30666137 + 2 ^ r) % 104595855 % 3 = 0 ∨ (30666137 + 2 ^ r) % 104595855 % 5 = 0 ∨
    (30666137 + 2 ^ r) % 104595855 % 7 = 0 ∨ (30666137 + 2 ^ r) % 104595855 % 13 = 0 ∨
    (30666137 + 2 ^ r) % 104595855 % 19 = 0 ∨ (30666137 + 2 ^ r) % 104595855 % 37 = 0 ∨
    (30666137 + 2 ^ r) % 104595855 % 109 = 0 := by
  decide +kernel

theorem reduce_mod (k : ℕ) :
    (30666137 + 2 ^ k) % 104595855 = (30666137 + 2 ^ (k % 36)) % 104595855 := by
  rw [Nat.add_mod, pow_mod_M, ← Nat.add_mod]

theorem not_prime_of_small (d x : ℕ) (hd1 : 1 < d) (hdx : d < x) (hx : x % d = 0) : ¬ x.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hx) with h | h <;> omega

theorem composite (k : ℕ) : ¬ (30666137 + 2 ^ k).Prime := by
  have ht := table (k % 36) (Nat.mod_lt _ (by norm_num))
  rw [← reduce_mod] at ht
  rcases ht with h | h | h | h | h | h | h
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 104595855)] at h
    exact not_prime_of_small 3 (30666137 + 2 ^ k) (by norm_num)
      (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 30666137 (2 ^ k))) h
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 104595855)] at h
    exact not_prime_of_small 5 (30666137 + 2 ^ k) (by norm_num)
      (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 30666137 (2 ^ k))) h
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 7 ∣ 104595855)] at h
    exact not_prime_of_small 7 (30666137 + 2 ^ k) (by norm_num)
      (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 30666137 (2 ^ k))) h
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 13 ∣ 104595855)] at h
    exact not_prime_of_small 13 (30666137 + 2 ^ k) (by norm_num)
      (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 30666137 (2 ^ k))) h
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 19 ∣ 104595855)] at h
    exact not_prime_of_small 19 (30666137 + 2 ^ k) (by norm_num)
      (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 30666137 (2 ^ k))) h
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 37 ∣ 104595855)] at h
    exact not_prime_of_small 37 (30666137 + 2 ^ k) (by norm_num)
      (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 30666137 (2 ^ k))) h
  · rw [Nat.mod_mod_of_dvd _ (by norm_num : 109 ∣ 104595855)] at h
    exact not_prime_of_small 109 (30666137 + 2 ^ k) (by norm_num)
      (Nat.lt_of_lt_of_le (by norm_num) (Nat.le_add_right 30666137 (2 ^ k))) h

theorem polignac : OMA.S_oeis_a276495.IsDePolignac 30666137 := by
  refine ⟨⟨15333068, by norm_num⟩, ?_⟩
  intro p m hp h
  by_cases hm : 25 ≤ m
  · have h25 : 2 ^ 25 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    norm_num at h25
    omega
  · have hm' : m < 25 := Nat.lt_of_not_le hm
    have hp' : (30666137 - 2 ^ m).Prime := by
      rwa [show p = 30666137 - 2 ^ m by omega] at hp
    interval_cases m <;> norm_num at hp'

end OMA.A276495H1

theorem OMA.solution : OMA.R_oeis_a276495_R1.H1 :=
  ⟨OMA.A276495H1.polignac, fun k _ => OMA.A276495H1.composite k⟩
