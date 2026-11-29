import OMAStatements.S_oeis_a299289
import Mathlib

/-!
OEIS A299289 (Barker's conjectures). The model of the tsi net is the one of the merged statement
statements/oeis-a299290.lean (partial sums), and the lemmas below are adapted from the merged proof
proofs/oeis-a299290.lean. The inner sum is `interiorLayers r m = 4 r m - m (m + 1)`, so
`shell (2 t + 1) = 26 t ^ 2 + 26 t + 8` and `shell (2 t + 2) = 26 (t + 1) ^ 2 + 2`, which are the
two closed forms. The order-4 recurrence for `n > 4` follows from them by parity (all indices are
positive), and the generating function by comparing coefficients.
-/

namespace OMA.A299289

open OMA.S_oeis_a299289 PowerSeries

lemma interiorLayers_eq (r m : ℕ) :
    interiorLayers r m = 4 * (r : ℚ) * m - (m : ℚ) * ((m : ℚ) + 1) := by
  unfold interiorLayers
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma shell_odd (t : ℕ) : shell (2 * t + 1) = 26 * (t : ℚ) ^ 2 + 26 * t + 8 := by
  have e1 : (2 * t + 1) / 2 = t := by omega
  have e2 : (2 * t + 2) / 2 = t + 1 := by omega
  rw [shell, interiorLayers_eq, e1, e2]
  push_cast
  ring

lemma shell_even (t : ℕ) : shell (2 * t + 1 + 1) = 26 * ((t : ℚ) + 1) ^ 2 + 2 := by
  have e1 : (2 * t + 1 + 1) / 2 = t + 1 := by omega
  have e2 : (2 * t + 1 + 2) / 2 = t + 1 := by omega
  rw [shell, interiorLayers_eq, e1, e2]
  push_cast
  ring

lemma hE (n : ℕ) (hn : 0 < n) (h : Even n) : shell n = (13 * (n : ℚ) ^ 2 + 4) / 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨s, rfl⟩ : ∃ s, n = 2 * s + 1 + 1 := ⟨t - 1, by omega⟩
  rw [shell_even]
  push_cast
  ring

lemma hO (n : ℕ) (h : Odd n) : shell n = (13 * (n : ℚ) ^ 2 + 3) / 2 := by
  obtain ⟨t, rfl⟩ := h
  rw [shell_odd]
  push_cast
  ring

lemma rec4 (m : ℕ) :
    shell (m + 5) = 2 * shell (m + 4) - 2 * shell (m + 2) + shell (m + 1) := by
  rcases Nat.even_or_odd m with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · rw [hO (s + s + 5) ⟨s + 2, by ring⟩, hE (s + s + 4) (by omega) ⟨s + 2, by ring⟩,
      hE (s + s + 2) (by omega) ⟨s + 1, by ring⟩, hO (s + s + 1) ⟨s, by ring⟩]
    push_cast
    ring
  · rw [hE (2 * s + 1 + 5) (by omega) ⟨s + 3, by ring⟩, hO (2 * s + 1 + 4) ⟨s + 2, by ring⟩,
      hO (2 * s + 1 + 2) ⟨s + 1, by ring⟩, hE (2 * s + 1 + 1) (by omega) ⟨s + 1, by ring⟩]
    push_cast
    ring

lemma s0 : shell 0 = 1 := rfl
lemma s1 : shell 1 = 8 := by rw [hO 1 ⟨0, rfl⟩]; norm_num
lemma s2 : shell 2 = 28 := by rw [hE 2 (by norm_num) ⟨1, rfl⟩]; norm_num
lemma s3 : shell 3 = 60 := by rw [hO 3 ⟨1, rfl⟩]; norm_num
lemma s4 : shell 4 = 106 := by rw [hE 4 (by norm_num) ⟨2, rfl⟩]; norm_num

lemma coeff_mk_mul_C_mul_X_pow (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

lemma coeff_C_mul_X_pow' (c : ℚ) (k n : ℕ) :
    coeff n (C c * X ^ k : PowerSeries ℚ) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

end OMA.A299289

open OMA.S_oeis_a299289 OMA.A299289 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a299289.main := by
  refine ⟨?_, fun n hn he => hE n hn he, fun n hn => hO n hn, ?_⟩
  · show PowerSeries.mk shell * ((1 - (X : PowerSeries ℚ)) ^ 3 * (1 + X)) =
      1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4
    have hP : ((1 - X) ^ 3 * (1 + X) : PowerSeries ℚ) =
        C 1 * X ^ 0 + C (-2) * X ^ 1 + C 2 * X ^ 3 + C (-1) * X ^ 4 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    have hQ : (1 + 6 * X + 12 * X ^ 2 + 6 * X ^ 3 + X ^ 4 : PowerSeries ℚ) =
        C 1 * X ^ 0 + C 6 * X ^ 1 + C 12 * X ^ 2 + C 6 * X ^ 3 + C 1 * X ^ 4 := by
      simp only [map_ofNat, map_one]
      ring
    rw [hP, hQ]
    ext n
    simp only [mul_add, map_add, coeff_mk_mul_C_mul_X_pow, coeff_C_mul_X_pow']
    rcases Nat.lt_or_ge n 5 with h | h
    · interval_cases n <;> simp [s0, s1, s2, s3, s4] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h0 : 0 ≤ m + 5 := by omega
      have h1 : 1 ≤ m + 5 := by omega
      have h3 : 3 ≤ m + 5 := by omega
      have h4 : 4 ≤ m + 5 := by omega
      have n0 : ¬ m + 5 = 0 := by omega
      have n1 : ¬ m + 5 = 1 := by omega
      have n2 : ¬ m + 5 = 2 := by omega
      have n3 : ¬ m + 5 = 3 := by omega
      have n4 : ¬ m + 5 = 4 := by omega
      have e0 : m + 5 - 0 = m + 5 := by omega
      have e1 : m + 5 - 1 = m + 4 := by omega
      have e3 : m + 5 - 3 = m + 2 := by omega
      have e4 : m + 5 - 4 = m + 1 := by omega
      rw [if_pos h0, if_pos h1, if_pos h3, if_pos h4, if_neg n0, if_neg n1,
        if_neg n2, if_neg n3, if_neg n4, e0, e1, e3, e4, rec4 m]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have e1 : m + 5 - 1 = m + 4 := by omega
    have e3 : m + 5 - 3 = m + 2 := by omega
    have e4 : m + 5 - 4 = m + 1 := by omega
    rw [e1, e3, e4]
    exact rec4 m
