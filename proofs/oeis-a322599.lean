import OMAStatements.S_oeis_a322599
import Mathlib

/-!
OEIS A322599. The closed form depends on `n` only through `n`, its parity and `n % 12`. Writing the
index as `12 q + r` removes the case distinctions, so on each residue class every term of the
recurrence is a cubic polynomial in `q` and the recurrence is a polynomial identity. The generating
function follows by comparing coefficients: the first ten by evaluation, the rest by the recurrence.
-/

namespace OMA.A322599

open OMA.S_oeis_a322599 PowerSeries

lemma c2_add (q r : ℕ) : c2 (12 * q + r) = c2 r := by
  unfold c2
  rw [Nat.mul_add_mod]

lemma a_add (q r : ℕ) :
    a (12 * q + r) = 97 / 144 * ((12 * q + r : ℕ) : ℚ) ^ 3 - 5 / 6 * ((12 * q + r : ℕ) : ℚ) ^ 2 +
      (if r % 2 = 0 then 44 / 48 else 47 / 48) * ((12 * q + r : ℕ) : ℚ) + c2 r / 72 := by
  have h2 : (12 * q + r) % 2 = r % 2 := by omega
  unfold a
  rw [c2_add, h2]

lemma rec10 (m : ℕ) :
    a (m + 10) = a (m + 9) + a (m + 8) - 2 * a (m + 5) + a (m + 2) + a (m + 1) - a m := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 12 ∧ m = 12 * q + r :=
    ⟨m / 12, m % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 12).symm⟩
  interval_cases r <;>
  · simp only [Nat.add_assoc, Nat.reduceAdd, a_add, c2]
    norm_num
    ring

lemma a0 : a 0 = 0 := by norm_num [a, c2]
lemma a1 : a 1 = 1 := by norm_num [a, c2]
lemma a2 : a 2 = 4 := by norm_num [a, c2]
lemma a3 : a 3 = 13 := by norm_num [a, c2]
lemma a4 : a 4 = 34 := by norm_num [a, c2]
lemma a5 : a 5 = 68 := by norm_num [a, c2]
lemma a6 : a 6 = 121 := by norm_num [a, c2]
lemma a7 : a 7 = 197 := by norm_num [a, c2]
lemma a8 : a 8 = 299 := by norm_num [a, c2]
lemma a9 : a 9 = 432 := by norm_num [a, c2]

lemma coeff_mk_mul_C_mul_X_pow (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

lemma coeff_C_mul_X_pow' (c : ℚ) (k n : ℕ) :
    coeff n (C c * X ^ k : PowerSeries ℚ) = if n = k then c else 0 := by
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

end OMA.A322599

open OMA.S_oeis_a322599 OMA.A322599 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a322599.main := by
  refine ⟨?_, ?_⟩
  · show PowerSeries.mk a * ((1 - (X : PowerSeries ℚ)) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) *
        (1 + X + X ^ 2)) =
      X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 + 7 * X ^ 7 +
        3 * X ^ 8)
    have hP : ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) : PowerSeries ℚ) =
        C 1 * X ^ 0 + C (-1) * X ^ 1 + C (-1) * X ^ 2 + C 2 * X ^ 5 + C (-1) * X ^ 8 +
          C (-1) * X ^ 9 + C 1 * X ^ 10 := by
      simp only [map_neg, map_ofNat, map_one]
      ring
    have hQ : (X * (1 + 3 * X + 8 * X ^ 2 + 17 * X ^ 3 + 21 * X ^ 4 + 21 * X ^ 5 + 16 * X ^ 6 +
        7 * X ^ 7 + 3 * X ^ 8) : PowerSeries ℚ) =
        C 1 * X ^ 1 + C 3 * X ^ 2 + C 8 * X ^ 3 + C 17 * X ^ 4 + C 21 * X ^ 5 + C 21 * X ^ 6 +
          C 16 * X ^ 7 + C 7 * X ^ 8 + C 3 * X ^ 9 := by
      simp only [map_ofNat, map_one]
      ring
    rw [hP, hQ]
    ext n
    simp only [mul_add, map_add, coeff_mk_mul_C_mul_X_pow, coeff_C_mul_X_pow']
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> simp [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] <;> norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      have h0 : 0 ≤ m + 10 := by omega
      have h1 : 1 ≤ m + 10 := by omega
      have h2 : 2 ≤ m + 10 := by omega
      have h5 : 5 ≤ m + 10 := by omega
      have h8 : 8 ≤ m + 10 := by omega
      have h9 : 9 ≤ m + 10 := by omega
      have h10 : 10 ≤ m + 10 := by omega
      have n1 : ¬ m + 10 = 1 := by omega
      have n2 : ¬ m + 10 = 2 := by omega
      have n3 : ¬ m + 10 = 3 := by omega
      have n4 : ¬ m + 10 = 4 := by omega
      have n5 : ¬ m + 10 = 5 := by omega
      have n6 : ¬ m + 10 = 6 := by omega
      have n7 : ¬ m + 10 = 7 := by omega
      have n8 : ¬ m + 10 = 8 := by omega
      have n9 : ¬ m + 10 = 9 := by omega
      have e0 : m + 10 - 0 = m + 10 := by omega
      have e1 : m + 10 - 1 = m + 9 := by omega
      have e2 : m + 10 - 2 = m + 8 := by omega
      have e5 : m + 10 - 5 = m + 5 := by omega
      have e8 : m + 10 - 8 = m + 2 := by omega
      have e9 : m + 10 - 9 = m + 1 := by omega
      have e10 : m + 10 - 10 = m := by omega
      rw [if_pos h0, if_pos h1, if_pos h2, if_pos h5, if_pos h8, if_pos h9, if_pos h10, if_neg n1,
        if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6, if_neg n7, if_neg n8, if_neg n9,
        e0, e1, e2, e5, e8, e9, e10, rec10 m]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
    have e1 : m + 10 - 1 = m + 9 := by omega
    have e2 : m + 10 - 2 = m + 8 := by omega
    have e5 : m + 10 - 5 = m + 5 := by omega
    have e8 : m + 10 - 8 = m + 2 := by omega
    have e9 : m + 10 - 9 = m + 1 := by omega
    have e10 : m + 10 - 10 = m := by omega
    rw [e1, e2, e5, e8, e9, e10]
    exact rec10 m
