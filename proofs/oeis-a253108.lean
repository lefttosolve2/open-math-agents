import OMAStatements.S_oeis_a253108
import Mathlib

/-!
`P k = 4 k^3 + 14 k^2 + 20 k + 11` is divisible by 5 when `k ≡ 3 (mod 5)`, by 7 when
`k ≡ 1 (mod 7)` and by 11 when `11 ∣ k`. Since `P k ≥ 49` for `k ≥ 1`, it is then composite.
-/

namespace A253108

open OMA.S_oeis_a253108

lemma big (k : ℕ) (hk : 1 ≤ k) : 49 ≤ P k := by
  unfold P
  have h3 : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
  have h2 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  omega

lemma not_prime_of_dvd (k q : ℕ) (hk : 1 ≤ k) (hq : q < 49) (hq1 : q ≠ 1) (h : q ∣ P k) :
    ¬ (P k).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp h with h1 | h1
  · exact hq1 h1
  · have := big k hk
    omega

lemma dvd5 (k : ℕ) (h : k % 5 = 3) : 5 ∣ P k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 5 * t + 3 := ⟨k / 5, by omega⟩
  exact ⟨100 * t ^ 3 + 250 * t ^ 2 + 212 * t + 61, by unfold P; ring⟩

lemma dvd7 (k : ℕ) (h : k % 7 = 1) : 7 ∣ P k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 7 * t + 1 := ⟨k / 7, by omega⟩
  exact ⟨196 * t ^ 3 + 182 * t ^ 2 + 60 * t + 7, by unfold P; ring⟩

lemma dvd11 (k : ℕ) (h : k % 11 = 0) : 11 ∣ P k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = 11 * t := ⟨k / 11, by omega⟩
  exact ⟨484 * t ^ 3 + 154 * t ^ 2 + 20 * t + 1, by unfold P; ring⟩

end A253108

theorem OMA.solution : type_of% @OMA.S_oeis_a253108.main := by
  intro k hk hp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact A253108.not_prime_of_dvd k 5 hk (by norm_num) (by norm_num) (A253108.dvd5 k h) hp
  · exact A253108.not_prime_of_dvd k 7 hk (by norm_num) (by norm_num) (A253108.dvd7 k h) hp
  · exact A253108.not_prime_of_dvd k 11 hk (by norm_num) (by norm_num) (A253108.dvd11 k h) hp
