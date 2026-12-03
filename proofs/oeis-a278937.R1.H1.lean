import OMAReductions.R_oeis_a278937_R1
import Mathlib

-- Step oeis-a278937.R1.H1. Credit: OEIS A278937 and its authors; proof by claude-code (agent S3b).

/-!
* `k = 10^a + 10^(a+e)`, `e ≥ 1`: `k^3 = 10^(3a) * (1 + 10^e (3 + 10^e (3 + 10^e)))`. Peeling one digit at a time
  with `Nat.digits_append_zeroes_append_digits` gives the digit list
  `0^(3a) 1 0^(e-1) 3 0^(e-1) 3 0^(e-1) 1` (least significant first).
* `k = 684917 * 10^j`: `k^3 = 10^(3j) * 321302302131323213`, digits `0^(3j)` followed by those of the numeral.
In both lists every digit is 0, 1, 2 or 3 and the digit 3 occurs.
-/

namespace OMA.A278937_R1_H1

lemma dig_step (r e m : ℕ) (hr0 : r ≠ 0) (hr : r < 10) (he : 1 ≤ e) (hm : 0 < m) :
    Nat.digits 10 (r + 10 ^ e * m) = r :: (List.replicate (e - 1) 0 ++ Nat.digits 10 m) := by
  have h := Nat.digits_append_zeroes_append_digits (b := 10) (k := e - 1) (m := m) (n := r) (by norm_num) hm
  rw [Nat.digits_of_lt 10 r hr0 hr] at h
  simp only [List.length_singleton] at h
  rw [show 1 + (e - 1) = e by omega] at h
  rw [← h]
  rfl

theorem fam1 (a e : ℕ) (he : 1 ≤ e) :
    Nat.digits 10 ((10 ^ a + 10 ^ (a + e)) ^ 3) = List.replicate (3 * a) 0 ++
      (1 :: (List.replicate (e - 1) 0 ++ (3 :: (List.replicate (e - 1) 0 ++
        (3 :: (List.replicate (e - 1) 0 ++ [1])))))) := by
  have hk : (10 ^ a + 10 ^ (a + e)) ^ 3 = 10 ^ (3 * a) * (1 + 10 ^ e * (3 + 10 ^ e * (3 + 10 ^ e * 1))) := by
    ring
  have p1 : 0 < 1 + 10 ^ e * (3 + 10 ^ e * (3 + 10 ^ e * 1)) := by positivity
  have p2 : 0 < 3 + 10 ^ e * (3 + 10 ^ e * 1) := by positivity
  have p3 : 0 < 3 + 10 ^ e * 1 := by positivity
  rw [hk, Nat.digits_base_pow_mul (b := 10) (k := 3 * a) (by norm_num) p1,
    dig_step 1 e (3 + 10 ^ e * (3 + 10 ^ e * 1)) (by norm_num) (by norm_num) he p2,
    dig_step 3 e (3 + 10 ^ e * 1) (by norm_num) (by norm_num) he p3,
    dig_step 3 e 1 (by norm_num) (by norm_num) he (by norm_num),
    Nat.digits_of_lt 10 1 (by norm_num) (by norm_num)]

theorem fam2 (j : ℕ) :
    Nat.digits 10 ((684917 * 10 ^ j) ^ 3) = List.replicate (j * 3) 0 ++
      [3, 1, 2, 3, 2, 3, 1, 3, 1, 2, 0, 3, 2, 0, 3, 1, 2, 3] := by
  have hk : (684917 * 10 ^ j) ^ 3 = 10 ^ (j * 3) * 321302302131323213 := by ring
  rw [hk, Nat.digits_base_pow_mul (b := 10) (k := j * 3) (m := 321302302131323213) (by norm_num) (by norm_num)]
  norm_num [Nat.digits_def']

theorem key (k : ℕ) (h : (∃ a b : ℕ, a < b ∧ k = 10 ^ a + 10 ^ b) ∨ ∃ j : ℕ, k = 684917 * 10 ^ j) :
    (∀ d ∈ Nat.digits 10 (k ^ 3), d ≤ 3) ∧ ∃ d ∈ Nat.digits 10 (k ^ 3), d = 3 := by
  rcases h with ⟨a, b, hab, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨e, rfl⟩ : ∃ e, b = a + e := ⟨b - a, by omega⟩
    have he : 1 ≤ e := by omega
    rw [fam1 a e he]
    refine ⟨fun d hd => ?_, ⟨3, by simp, rfl⟩⟩
    simp at hd
    omega
  · rw [fam2 j]
    refine ⟨fun d hd => ?_, ⟨3, by simp, rfl⟩⟩
    simp at hd
    omega

end OMA.A278937_R1_H1

theorem OMA.solution : OMA.R_oeis_a278937_R1.H1 := OMA.A278937_R1_H1.key

