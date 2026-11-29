import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1
import Mathlib

namespace E396Cert45237

abbrev N0 : ℕ := 20021368432952099

lemma padicValNat_le_of_not_dvd {p m e : ℕ} (h : m % p ^ (e + 1) ≠ 0) :
    padicValNat p m ≤ e := by
  by_contra hlt
  have hdvd : p ^ (e + 1) ∣ m :=
    (Nat.pow_dvd_pow p (by omega : e + 1 ≤ padicValNat p m)).trans pow_padicValNat_dvd
  exact h (Nat.mod_eq_zero_of_dvd hdvd)

lemma prime_eq_or_dvd {p q a rest : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ q ^ a * rest) : p = q ∨ p ∣ rest := by
  rcases hp.dvd_mul.mp hd with h1 | h2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1))
  · exact Or.inr h2

lemma mem_carries {p j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 * N0 + 1)
    (hc : p ^ j ≤ 2 * (N0 % p ^ j)) :
    j ∈ (Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j)) :=
  Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hc⟩

lemma one_le_carries {p j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 * N0 + 1)
    (hc : p ^ j ≤ 2 * (N0 % p ^ j)) :
    1 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card :=
  Finset.card_pos.mpr ⟨j, mem_carries hj1 hj2 hc⟩

lemma carries_lb_2 :
    16 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 2 ^ j ≤ 2 * (N0 % 2 ^ j))).card := by
  have hcard : ({1, 2, 6, 9, 10, 17, 19, 20, 21, 23, 25, 28, 29, 35, 37, 39} : Finset ℕ).card = 16 := by norm_num
  rw [← hcard]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_carries (by norm_num) (by norm_num) (by norm_num)

lemma small_prime_2 :
    ∑ i ∈ Finset.range 17, padicValNat 2 (N0 - i) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 2 ^ j ≤ 2 * (N0 % 2 ^ j))).card := by
  have hv0 : padicValNat 2 (N0 - 0) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv1 : padicValNat 2 (N0 - 1) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv2 : padicValNat 2 (N0 - 2) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv3 : padicValNat 2 (N0 - 3) ≤ 5 := padicValNat_le_of_not_dvd (by norm_num)
  have hv4 : padicValNat 2 (N0 - 4) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv5 : padicValNat 2 (N0 - 5) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv6 : padicValNat 2 (N0 - 6) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv7 : padicValNat 2 (N0 - 7) ≤ 2 := padicValNat_le_of_not_dvd (by norm_num)
  have hv8 : padicValNat 2 (N0 - 8) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv9 : padicValNat 2 (N0 - 9) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv10 : padicValNat 2 (N0 - 10) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv11 : padicValNat 2 (N0 - 11) ≤ 3 := padicValNat_le_of_not_dvd (by norm_num)
  have hv12 : padicValNat 2 (N0 - 12) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv13 : padicValNat 2 (N0 - 13) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv14 : padicValNat 2 (N0 - 14) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv15 : padicValNat 2 (N0 - 15) ≤ 2 := padicValNat_le_of_not_dvd (by norm_num)
  have hv16 : padicValNat 2 (N0 - 16) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hlb := carries_lb_2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

lemma carries_lb_3 :
    9 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 3 ^ j ≤ 2 * (N0 % 3 ^ j))).card := by
  have hcard : ({1, 5, 8, 9, 10, 11, 12, 24, 25} : Finset ℕ).card = 9 := by norm_num
  rw [← hcard]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_carries (by norm_num) (by norm_num) (by norm_num)

lemma small_prime_3 :
    ∑ i ∈ Finset.range 17, padicValNat 3 (N0 - i) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 3 ^ j ≤ 2 * (N0 % 3 ^ j))).card := by
  have hv0 : padicValNat 3 (N0 - 0) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv1 : padicValNat 3 (N0 - 1) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv2 : padicValNat 3 (N0 - 2) ≤ 4 := padicValNat_le_of_not_dvd (by norm_num)
  have hv3 : padicValNat 3 (N0 - 3) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv4 : padicValNat 3 (N0 - 4) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv5 : padicValNat 3 (N0 - 5) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv6 : padicValNat 3 (N0 - 6) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv7 : padicValNat 3 (N0 - 7) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv8 : padicValNat 3 (N0 - 8) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv9 : padicValNat 3 (N0 - 9) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv10 : padicValNat 3 (N0 - 10) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv11 : padicValNat 3 (N0 - 11) ≤ 2 := padicValNat_le_of_not_dvd (by norm_num)
  have hv12 : padicValNat 3 (N0 - 12) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv13 : padicValNat 3 (N0 - 13) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv14 : padicValNat 3 (N0 - 14) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv15 : padicValNat 3 (N0 - 15) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv16 : padicValNat 3 (N0 - 16) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hlb := carries_lb_3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

lemma carries_lb_5 :
    3 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 5 ^ j ≤ 2 * (N0 % 5 ^ j))).card := by
  have hcard : ({1, 2, 3} : Finset ℕ).card = 3 := by norm_num
  rw [← hcard]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl <;> exact mem_carries (by norm_num) (by norm_num) (by norm_num)

lemma small_prime_5 :
    ∑ i ∈ Finset.range 17, padicValNat 5 (N0 - i) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 5 ^ j ≤ 2 * (N0 % 5 ^ j))).card := by
  have hv0 : padicValNat 5 (N0 - 0) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv1 : padicValNat 5 (N0 - 1) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv2 : padicValNat 5 (N0 - 2) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv3 : padicValNat 5 (N0 - 3) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv4 : padicValNat 5 (N0 - 4) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv5 : padicValNat 5 (N0 - 5) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv6 : padicValNat 5 (N0 - 6) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv7 : padicValNat 5 (N0 - 7) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv8 : padicValNat 5 (N0 - 8) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv9 : padicValNat 5 (N0 - 9) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv10 : padicValNat 5 (N0 - 10) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv11 : padicValNat 5 (N0 - 11) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv12 : padicValNat 5 (N0 - 12) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv13 : padicValNat 5 (N0 - 13) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv14 : padicValNat 5 (N0 - 14) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv15 : padicValNat 5 (N0 - 15) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv16 : padicValNat 5 (N0 - 16) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hlb := carries_lb_5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

lemma carries_lb_7 :
    2 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 7 ^ j ≤ 2 * (N0 % 7 ^ j))).card := by
  have hcard : ({2, 3} : Finset ℕ).card = 2 := by norm_num
  rw [← hcard]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> exact mem_carries (by norm_num) (by norm_num) (by norm_num)

lemma small_prime_7 :
    ∑ i ∈ Finset.range 17, padicValNat 7 (N0 - i) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 7 ^ j ≤ 2 * (N0 % 7 ^ j))).card := by
  have hv0 : padicValNat 7 (N0 - 0) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv1 : padicValNat 7 (N0 - 1) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv2 : padicValNat 7 (N0 - 2) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv3 : padicValNat 7 (N0 - 3) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv4 : padicValNat 7 (N0 - 4) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv5 : padicValNat 7 (N0 - 5) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv6 : padicValNat 7 (N0 - 6) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv7 : padicValNat 7 (N0 - 7) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv8 : padicValNat 7 (N0 - 8) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv9 : padicValNat 7 (N0 - 9) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv10 : padicValNat 7 (N0 - 10) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv11 : padicValNat 7 (N0 - 11) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv12 : padicValNat 7 (N0 - 12) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv13 : padicValNat 7 (N0 - 13) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv14 : padicValNat 7 (N0 - 14) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv15 : padicValNat 7 (N0 - 15) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv16 : padicValNat 7 (N0 - 16) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hlb := carries_lb_7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

lemma carries_lb_11 :
    2 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 11 ^ j ≤ 2 * (N0 % 11 ^ j))).card := by
  have hcard : ({2, 3} : Finset ℕ).card = 2 := by norm_num
  rw [← hcard]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> exact mem_carries (by norm_num) (by norm_num) (by norm_num)

lemma small_prime_11 :
    ∑ i ∈ Finset.range 17, padicValNat 11 (N0 - i) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 11 ^ j ≤ 2 * (N0 % 11 ^ j))).card := by
  have hv0 : padicValNat 11 (N0 - 0) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv1 : padicValNat 11 (N0 - 1) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv2 : padicValNat 11 (N0 - 2) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv3 : padicValNat 11 (N0 - 3) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv4 : padicValNat 11 (N0 - 4) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv5 : padicValNat 11 (N0 - 5) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv6 : padicValNat 11 (N0 - 6) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv7 : padicValNat 11 (N0 - 7) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv8 : padicValNat 11 (N0 - 8) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv9 : padicValNat 11 (N0 - 9) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv10 : padicValNat 11 (N0 - 10) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv11 : padicValNat 11 (N0 - 11) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv12 : padicValNat 11 (N0 - 12) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv13 : padicValNat 11 (N0 - 13) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv14 : padicValNat 11 (N0 - 14) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv15 : padicValNat 11 (N0 - 15) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv16 : padicValNat 11 (N0 - 16) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hlb := carries_lb_11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

lemma carries_lb_13 :
    1 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 13 ^ j ≤ 2 * (N0 % 13 ^ j))).card :=
  one_le_carries (j := 3) (by norm_num) (by norm_num) (by norm_num)

lemma small_prime_13 :
    ∑ i ∈ Finset.range 17, padicValNat 13 (N0 - i) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 13 ^ j ≤ 2 * (N0 % 13 ^ j))).card := by
  have hv0 : padicValNat 13 (N0 - 0) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv1 : padicValNat 13 (N0 - 1) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv2 : padicValNat 13 (N0 - 2) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv3 : padicValNat 13 (N0 - 3) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv4 : padicValNat 13 (N0 - 4) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv5 : padicValNat 13 (N0 - 5) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
  have hv6 : padicValNat 13 (N0 - 6) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv7 : padicValNat 13 (N0 - 7) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv8 : padicValNat 13 (N0 - 8) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv9 : padicValNat 13 (N0 - 9) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv10 : padicValNat 13 (N0 - 10) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv11 : padicValNat 13 (N0 - 11) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv12 : padicValNat 13 (N0 - 12) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv13 : padicValNat 13 (N0 - 13) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv14 : padicValNat 13 (N0 - 14) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv15 : padicValNat 13 (N0 - 15) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hv16 : padicValNat 13 (N0 - 16) ≤ 0 := padicValNat_le_of_not_dvd (by norm_num)
  have hlb := carries_lb_13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

lemma small_prime_all {p : ℕ} (hp : p.Prime) (hp16 : p ≤ 16) :
    ∑ i ∈ Finset.range 17, padicValNat p (N0 - i) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have h2 := hp.two_le
  interval_cases p
  · exact small_prime_2
  · exact small_prime_3
  · exfalso; exact (by norm_num : ¬ Nat.Prime 4) hp
  · exact small_prime_5
  · exfalso; exact (by norm_num : ¬ Nat.Prime 6) hp
  · exact small_prime_7
  · exfalso; exact (by norm_num : ¬ Nat.Prime 8) hp
  · exfalso; exact (by norm_num : ¬ Nat.Prime 9) hp
  · exfalso; exact (by norm_num : ¬ Nat.Prime 10) hp
  · exact small_prime_11
  · exfalso; exact (by norm_num : ¬ Nat.Prime 12) hp
  · exact small_prime_13
  · exfalso; exact (by norm_num : ¬ Nat.Prime 14) hp
  · exfalso; exact (by norm_num : ¬ Nat.Prime 15) hp
  · exfalso; exact (by norm_num : ¬ Nat.Prime 16) hp

lemma big_prime_i0 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 0) :
    padicValNat p (N0 - 0) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 0 = 61 ^ 1 * (2531 ^ 1 * (23669 ^ 1 * (5478881 ^ 1 * (1)))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 61 (N0 - 0) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 61) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 2531 (N0 - 0) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 2531) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 23669 (N0 - 0) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 23669) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 5478881 (N0 - 0) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 5478881) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i1 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 1) :
    padicValNat p (N0 - 1) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 1 = 2 ^ 1 * (31 ^ 1 * (53 ^ 1 * (449 ^ 1 * (51241 ^ 1 * (264827 ^ 1 * (1)))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 31 (N0 - 1) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 31) (j := 4) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 53 (N0 - 1) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 53) (j := 5) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 449 (N0 - 1) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 449) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 51241 (N0 - 1) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 51241) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 264827 (N0 - 1) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 264827) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i2 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 2) :
    padicValNat p (N0 - 2) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 2 = 3 ^ 4 * (43 ^ 1 * (1117 ^ 1 * (17959 ^ 1 * (286553 ^ 1 * (1))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 43 (N0 - 2) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 43) (j := 4) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 1117 (N0 - 2) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 1117) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 17959 (N0 - 2) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 17959) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 286553 (N0 - 2) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 286553) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i3 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 3) :
    padicValNat p (N0 - 3) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 3 = 2 ^ 5 * (7 ^ 1 * (107 ^ 1 * (137 ^ 1 * (367 ^ 1 * (16614043 ^ 1 * (1)))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 107 (N0 - 3) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 107) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 137 (N0 - 3) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 137) (j := 5) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 367 (N0 - 3) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 367) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 16614043 (N0 - 3) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 16614043) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i4 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 4) :
    padicValNat p (N0 - 4) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 4 = 5 ^ 1 * (11 ^ 1 * (17 ^ 1 * (41 ^ 1 * (149 ^ 1 * (34421 ^ 1 * (101833 ^ 1 * (1))))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 17 (N0 - 4) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 17) (j := 7) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 41 (N0 - 4) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 41) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 149 (N0 - 4) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 149) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 34421 (N0 - 4) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 34421) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 101833 (N0 - 4) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 101833) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i5 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 5) :
    padicValNat p (N0 - 5) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 5 = 2 ^ 1 * (3 ^ 1 * (13 ^ 1 * (37 ^ 1 * (1693 ^ 1 * (35099 ^ 1 * (116747 ^ 1 * (1))))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 37 (N0 - 5) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 37) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 1693 (N0 - 5) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 1693) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 35099 (N0 - 5) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 35099) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 116747 (N0 - 5) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 116747) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i6 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 6) :
    padicValNat p (N0 - 6) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 6 = 9199 ^ 1 * (19433 ^ 1 * (111998779 ^ 1 * (1))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 9199 (N0 - 6) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 9199) (j := 4) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 19433 (N0 - 6) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 19433) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 111998779 (N0 - 6) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 111998779) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i7 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 7) :
    padicValNat p (N0 - 7) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 7 = 2 ^ 2 * (19 ^ 1 * (47 ^ 1 * (276343 ^ 1 * (20283077 ^ 1 * (1))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 19 (N0 - 7) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 19) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 47 (N0 - 7) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 47) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 276343 (N0 - 7) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 276343) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 20283077 (N0 - 7) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 20283077) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i8 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 8) :
    padicValNat p (N0 - 8) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 8 = 3 ^ 1 * (67 ^ 1 * (389 ^ 1 * (439 ^ 1 * (3203 ^ 1 * (182107 ^ 1 * (1)))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 67 (N0 - 8) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 67) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 389 (N0 - 8) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 389) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 439 (N0 - 8) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 439) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 3203 (N0 - 8) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 3203) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 182107 (N0 - 8) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 182107) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i9 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 9) :
    padicValNat p (N0 - 9) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 9 = 2 ^ 1 * (5 ^ 1 * (467 ^ 1 * (233837 ^ 1 * (18334271 ^ 1 * (1))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 467 (N0 - 9) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 467) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 233837 (N0 - 9) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 233837) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 18334271 (N0 - 9) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 18334271) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i10 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 10) :
    padicValNat p (N0 - 10) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 10 = 7 ^ 1 * (5081 ^ 1 * (288199 ^ 1 * (1953233 ^ 1 * (1)))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 5081 (N0 - 10) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 5081) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 288199 (N0 - 10) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 288199) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 1953233 (N0 - 10) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 1953233) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i11 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 11) :
    padicValNat p (N0 - 11) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 11 = 2 ^ 3 * (3 ^ 2 * (101 ^ 1 * (8209 ^ 1 * (8297 ^ 1 * (40423 ^ 1 * (1)))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 101 (N0 - 11) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 101) (j := 5) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 8209 (N0 - 11) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 8209) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 8297 (N0 - 11) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 8297) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 40423 (N0 - 11) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 40423) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i12 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 12) :
    padicValNat p (N0 - 12) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 12 = 23 ^ 1 * (1873 ^ 1 * (2707 ^ 1 * (171687979 ^ 1 * (1)))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 23 (N0 - 12) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 23) (j := 1) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 1873 (N0 - 12) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 1873) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 2707 (N0 - 12) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 2707) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 171687979 (N0 - 12) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 171687979) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i13 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 13) :
    padicValNat p (N0 - 13) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 13 = 2 ^ 1 * (59 ^ 1 * (71 ^ 1 * (83921 ^ 1 * (28476247 ^ 1 * (1))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 59 (N0 - 13) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 59) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 71 (N0 - 13) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 71) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 83921 (N0 - 13) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 83921) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 28476247 (N0 - 13) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 28476247) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i14 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 14) :
    padicValNat p (N0 - 14) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 14 = 3 ^ 1 * (5 ^ 1 * (113 ^ 1 * (151 ^ 1 * (1741 ^ 1 * (5273 ^ 1 * (8521 ^ 1 * (1))))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 113 (N0 - 14) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 113) (j := 5) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 151 (N0 - 14) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 151) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 1741 (N0 - 14) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 1741) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 5273 (N0 - 14) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 5273) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 8521 (N0 - 14) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 8521) (j := 4) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i15 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 15) :
    padicValNat p (N0 - 15) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 15 = 2 ^ 2 * (11 ^ 1 * (167 ^ 2 * (379 ^ 1 * (43049581 ^ 1 * (1))))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 167 (N0 - 15) ≤ 2 := padicValNat_le_of_not_dvd (by norm_num)
    have hc : 2 ≤ ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => 167 ^ j ≤ 2 * (N0 % 167 ^ j))).card := by
      have hcard : ({3, 4} : Finset ℕ).card = 2 := by norm_num
      rw [← hcard]; apply Finset.card_le_card; intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact mem_carries (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 379 (N0 - 15) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 379) (j := 6) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 43049581 (N0 - 15) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 43049581) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

lemma big_prime_i16 {p : ℕ} (hp : p.Prime) (hp16 : 16 < p) (hd : p ∣ N0 - 16) :
    padicValNat p (N0 - 16) ≤
      ((Finset.Ico 1 (2 * N0 + 1)).filter (fun j => p ^ j ≤ 2 * (N0 % p ^ j))).card := by
  have hfac : N0 - 16 = 311 ^ 1 * (4973 ^ 1 * (10663 ^ 1 * (1214047 ^ 1 * (1)))) := by norm_num
  rw [hfac] at hd
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 311 (N0 - 16) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 311) (j := 5) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 4973 (N0 - 16) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 4973) (j := 3) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 10663 (N0 - 16) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 10663) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  rcases prime_eq_or_dvd hp (by norm_num) hd with rfl | hd
  · have hv : padicValNat 1214047 (N0 - 16) ≤ 1 := padicValNat_le_of_not_dvd (by norm_num)
    have hc := one_le_carries (p := 1214047) (j := 2) (by norm_num) (by norm_num) (by norm_num)
    omega
  · exact False.elim (hp.not_dvd_one hd)

end E396Cert45237

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1.H1 := by
  intro k hk5 hk16
  refine ⟨E396Cert45237.N0, by unfold E396Cert45237.N0; omega, ?_, ?_⟩
  · intro p hp hpk
    have hsub : Finset.range (k + 1) ⊆ Finset.range 17 := Finset.range_mono (by omega)
    exact (Finset.sum_le_sum_of_subset hsub).trans (E396Cert45237.small_prime_all hp (by omega))
  · intro p hp hkp i hik hdvd
    rcases le_or_gt p 16 with hp16 | hp16
    · have hi17 : i ∈ Finset.range 17 := Finset.mem_range.mpr (by omega)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi17).trans
        (E396Cert45237.small_prime_all hp hp16)
    · have hi16 : i ≤ 16 := le_trans hik hk16
      interval_cases i
      · exact E396Cert45237.big_prime_i0 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i1 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i2 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i3 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i4 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i5 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i6 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i7 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i8 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i9 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i10 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i11 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i12 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i13 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i14 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i15 hp hp16 hdvd
      · exact E396Cert45237.big_prime_i16 hp hp16 hdvd
