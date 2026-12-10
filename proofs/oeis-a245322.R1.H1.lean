-- oeis-a245322.R1.H1: mod 2 every term with m >= 2 vanishes (m! even) and the m = 0 term is 0, so
-- a(n) = +-partOdd(n, 1) (mod 2), and partOdd(n, 1) = 1 iff n is odd.
import OMAReductions.R_oeis_a245322_R1
import Mathlib

open OMA.S_oeis_a245322

namespace OMA.P_a245322

theorem p0 (x : ℕ) : partOdd x 0 = if x = 0 then 1 else 0 := by
  cases x with
  | zero => simp [partOdd]
  | succ x => simp [partOdd]

theorem p1 (k : ℕ) : partOdd (k + 1) 1 = if k % 2 = 0 then 1 else 0 := by
  rw [partOdd]
  simp only [p0]
  rw [Finset.sum_eq_single (k / 2)]
  · by_cases hk : k % 2 = 0
    · rw [if_pos (by omega), if_pos hk, show 2 * (k / 2) = k by omega, Nat.choose_self]
    · rw [if_neg (by omega), if_neg hk, mul_zero]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem key (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℤ) ∣ a n - (-1 : ℤ) ^ ((n - 1) / 2) * (partOdd n 1 : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold a
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : (2 : ℤ) ∣ ∑ i ∈ Finset.range k, (-1 : ℤ) ^ ((k + 1 - (i + 1 + 1)) / 2) *
      (((i + 1 + 1) ^ (k + 1) * (i + 1 + 1).factorial * partOdd (k + 1) (i + 1 + 1) : ℕ) : ℤ) := by
    apply Finset.dvd_sum
    intro i _
    apply Dvd.dvd.mul_left
    have h2 : 2 ∣ (i + 1 + 1).factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have h' : 2 ∣ (i + 1 + 1) ^ (k + 1) * (i + 1 + 1).factorial * partOdd (k + 1) (i + 1 + 1) :=
      (h2.mul_left _).mul_right _
    exact_mod_cast h'
  have h0 : (-1 : ℤ) ^ ((k + 1 - 0) / 2) * (((0 : ℕ) ^ (k + 1) * (0 : ℕ).factorial * partOdd (k + 1) 0 : ℕ) : ℤ) = 0 := by
    simp
  simp only [zero_add] at hrest h0 ⊢
  rw [h0]
  simp only [one_pow, Nat.factorial_one, one_mul, add_zero, Nat.add_sub_cancel]
  convert hrest using 1
  ring

end OMA.P_a245322

open OMA.P_a245322 in
theorem OMA.solution : OMA.R_oeis_a245322_R1.H1 := by
  intro n hn
  constructor
  · have h := key (2 * n) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, 2 * n = k + 1 := ⟨2 * n - 1, by omega⟩
    rw [hk, p1, if_neg (by omega)] at h
    simp only [Nat.cast_zero, mul_zero, sub_zero] at h
    rw [hk]
    exact even_iff_two_dvd.mpr h
  · have h := key (2 * n - 1) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, 2 * n - 1 = k + 1 ∨ (2 * n - 1 = 1 ∧ k = 0) := ⟨2 * n - 2, by omega⟩
    have hp : partOdd (2 * n - 1) 1 = 1 := by
      rcases (show n = 1 ∨ 2 ≤ n by omega) with h1 | h1
      · subst h1; simp [partOdd]
      · rw [show 2 * n - 1 = (2 * n - 2) + 1 by omega, p1, if_pos (by omega)]
    rw [hp] at h
    obtain ⟨c, hc⟩ := h
    have hodd : Odd ((-1 : ℤ) ^ ((2 * n - 1 - 1) / 2)) := Odd.pow (by decide)
    have : a (2 * n - 1) = 2 * c + (-1 : ℤ) ^ ((2 * n - 1 - 1) / 2) := by push_cast at hc; linarith
    rw [this]
    exact Even.add_odd (even_two_mul c) hodd
