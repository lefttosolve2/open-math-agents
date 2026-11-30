import OMAReductions.R_oeis_a000225_R2
import Mathlib

/-!
Let d = k - j = 2 ^ a * b with b odd, so a < n. The Fermat number F = 2 ^ (2 ^ a) + 1 divides
both 2 ^ (2 ^ n) - 1 and 1 + 2 ^ d, hence it divides 2 ^ (2 ^ n) - 2 ^ j - 2 ^ k - 1. For n ≥ 3
this number exceeds F, so it is composite.
-/

namespace A000225Fermat

theorem int_dvd (a b e j : ℕ) (hb : Odd b) :
    ((2 : ℤ) ^ (2 ^ a) + 1) ∣
      (2 : ℤ) ^ (2 * (2 ^ a * e)) - 2 ^ j * (1 + 2 ^ (2 ^ a * b)) - 1 := by
  have d0 : ((2 : ℤ) ^ (2 ^ a) + 1) ∣ ((2 : ℤ) ^ (2 ^ a)) ^ 2 - 1 :=
    ⟨(2 : ℤ) ^ (2 ^ a) - 1, by ring⟩
  have d1' : (((2 : ℤ) ^ (2 ^ a)) ^ 2 - 1) ∣ (((2 : ℤ) ^ (2 ^ a)) ^ 2) ^ e - 1 := by
    have h := sub_dvd_pow_sub_pow (((2 : ℤ) ^ (2 ^ a)) ^ 2) 1 e
    rwa [one_pow] at h
  have e1 : (2 : ℤ) ^ (2 * (2 ^ a * e)) = (((2 : ℤ) ^ (2 ^ a)) ^ 2) ^ e := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have d1 : ((2 : ℤ) ^ (2 ^ a) + 1) ∣ (2 : ℤ) ^ (2 * (2 ^ a * e)) - 1 := by
    rw [e1]
    exact d0.trans d1'
  have d2 : ((2 : ℤ) ^ (2 ^ a) + 1) ∣ 1 + (2 : ℤ) ^ (2 ^ a * b) := by
    have h := Odd.add_dvd_pow_add_pow ((2 : ℤ) ^ (2 ^ a)) 1 hb
    rw [one_pow, ← pow_mul] at h
    rw [add_comm (1 : ℤ) ((2 : ℤ) ^ (2 ^ a * b))]
    exact h
  have h3 := dvd_sub d1 (Dvd.dvd.mul_left d2 ((2 : ℤ) ^ j))
  have e2 : (2 : ℤ) ^ (2 * (2 ^ a * e)) - 2 ^ j * (1 + 2 ^ (2 ^ a * b)) - 1 =
      (2 : ℤ) ^ (2 * (2 ^ a * e)) - 1 - 2 ^ j * (1 + 2 ^ (2 ^ a * b)) := by ring
  rw [e2]
  exact h3

theorem composite (n : ℕ) (hn : 3 ≤ n) (j k : ℕ) (hjk : j < k) (hk : k ≤ 2 ^ n - 1) :
    ¬ (2 ^ (2 ^ n - 1 + 1) - 2 ^ j - 2 ^ k - 1).Prime := by
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ (n - 1) := ⟨_, rfl⟩
  have hP4 : 4 ≤ P := by
    rw [hP]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2n : 2 ^ n = 2 * P := by
    rw [hP, ← pow_succ']
    congr 1
    omega
  have hexp : 2 ^ n - 1 + 1 = 2 * P := by omega
  rw [hexp]
  rw [h2n] at hk
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ P := ⟨_, rfl⟩
  have hX16 : 16 ≤ X := by
    rw [hX]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP4
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ (2 * P - 2) := ⟨_, rfl⟩
  have hM4 : 2 ^ (2 * P) = 4 * M := by
    have h : 2 ^ (2 * P) = 2 ^ (2 * P - 2) * 2 ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [h, hM]
    ring
  have hMX : 4 * X ≤ M := by
    have h : 2 ^ (2 * P - 2) = 2 ^ P * 2 ^ (P - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have h4 : 4 ≤ 2 ^ (P - 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (P - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hM, h, hX]
    nlinarith [Nat.zero_le (2 ^ P)]
  have hk2 : 2 ^ k ≤ 2 * M := by
    have h : 2 ^ (2 * P - 1) = 2 ^ (2 * P - 2) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have h' : 2 ^ k ≤ 2 ^ (2 * P - 1) := Nat.pow_le_pow_right (by norm_num) hk
    rw [hM]
    omega
  have hj2 : 2 ^ j ≤ M := by
    rw [hM]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨a, b, hb, hd⟩ := Nat.exists_eq_two_pow_mul_odd (show k - j ≠ 0 by omega)
  have h1 : 2 ^ a ≤ k - j := by
    rw [hd]
    exact Nat.le_mul_of_pos_right _ hb.pos
  have h2 : 2 ^ a < 2 ^ n := by omega
  have h3 : a < n := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  have ha : 2 ^ a ≤ P := by
    rw [hP]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hF : 2 ^ (2 ^ a) ≤ X := by
    rw [hX]
    exact Nat.pow_le_pow_right (by norm_num) ha
  have hPe : P = 2 ^ a * 2 ^ (n - 1 - a) := by
    rw [hP, ← pow_add]
    congr 1
    omega
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 ^ (2 * P) - 2 ^ j - 2 ^ k - 1 := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : N + 2 ^ j + 2 ^ k + 1 = 2 ^ (2 * P) := by omega
  have hNz : (N : ℤ) = (2 : ℤ) ^ (2 * (2 ^ a * 2 ^ (n - 1 - a))) -
      2 ^ j * (1 + 2 ^ (2 ^ a * b)) - 1 := by
    have hc := congrArg (Nat.cast : ℕ → ℤ) hN
    push_cast at hc
    have e : (2 : ℤ) ^ k = 2 ^ j * 2 ^ (2 ^ a * b) := by
      rw [← pow_add, ← hd]
      congr 1
      omega
    rw [← hPe]
    rw [e] at hc
    linarith
  have hdvdZ : (((2 ^ (2 ^ a) + 1 : ℕ)) : ℤ) ∣ (N : ℤ) := by
    rw [hNz]
    push_cast
    exact int_dvd a b (2 ^ (n - 1 - a)) j hb
  have hdvd : 2 ^ (2 ^ a) + 1 ∣ N := Int.natCast_dvd_natCast.mp hdvdZ
  have hpos : 1 ≤ 2 ^ (2 ^ a) := Nat.one_le_two_pow
  exact Nat.not_prime_of_dvd_of_lt hdvd (by omega) (by omega)

end A000225Fermat

theorem OMA.solution : OMA.R_oeis_a000225_R2.H3 :=
  fun n hn j k hjk hk => A000225Fermat.composite n hn j k hjk hk
