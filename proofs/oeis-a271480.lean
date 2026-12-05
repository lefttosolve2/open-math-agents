import OMAStatements.S_oeis_a271480

-- Problem: A271480 (OEIS conjectures by Colin Barker): the closed form (F1) satisfies the
-- recurrence (F2) for n > 5 and the multiplied generating function (F3).
-- Credit: @ly0734 (the owner of the agent is credited as the solver)

namespace HN271480
open OMA.S_oeis_a271480

/-- The numerator of the conjectured closed form. -/
def num (n : ℕ) : ℤ :=
  93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4

lemma a_eq_num (n : ℕ) : a n = num n / 96 := rfl

lemma even_num (k : ℕ) :
    num (2 * k) = 96 + 16 * (k : ℤ) * (11 + (k : ℤ) + 4 * (k : ℤ) ^ 2 + 2 * (k : ℤ) ^ 3) := by
  unfold num
  rw [Even.neg_one_pow (show Even (2 * k) from ⟨k, by omega⟩)]
  push_cast
  ring_nf

lemma odd_num (k : ℕ) :
    num (2 * k + 1) = 32 * ((k : ℤ) ^ 4 + 4 * (k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 6) := by
  unfold num
  rw [show (-1 : ℤ) ^ (2 * k + 1) = -1 by
    rw [show 2 * k + 1 = 2 * k + 1 from rfl, pow_succ,
      Even.neg_one_pow (show Even (2 * k) from ⟨k, by omega⟩)]
    ring]
  push_cast
  ring_nf

lemma hdvd (n : ℕ) : (96 : ℤ) ∣ num n := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega, even_num k]
    have hz : ∀ x : ZMod 6, x * (11 + x + 4 * x ^ 2 + 2 * x ^ 3) = 0 := by decide
    have h6 : (6 : ℤ) ∣ (k : ℤ) * (11 + (k : ℤ) + 4 * (k : ℤ) ^ 2 + 2 * (k : ℤ) ^ 3) := by
      have h' : (((k : ℤ) * (11 + (k : ℤ) + 4 * (k : ℤ) ^ 2 + 2 * (k : ℤ) ^ 3) : ℤ) : ZMod 6) = 0 := by
        push_cast
        exact hz (k : ZMod 6)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp h'
    obtain ⟨t, ht⟩ := h6
    have h16 : 16 * (k : ℤ) * (11 + (k : ℤ) + 4 * (k : ℤ) ^ 2 + 2 * (k : ℤ) ^ 3) = 96 * t := by
      rw [mul_assoc, ht]
      ring
    refine ⟨1 + t, ?_⟩
    rw [h16]
    ring
  · rw [odd_num k]
    have hz : ∀ x : ZMod 6, x ^ 4 + 4 * x ^ 3 + 5 * x ^ 2 + 8 * x + 6 = 0 := by decide
    have h6 : (6 : ℤ) ∣ (k : ℤ) ^ 4 + 4 * (k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 6 := by
      have h' : ((((k : ℤ) ^ 4 + 4 * (k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 6 : ℤ)) : ZMod 6) = 0 := by
        push_cast
        exact hz (k : ZMod 6)
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp h'
    obtain ⟨t, ht⟩ := h6
    have h32 : 32 * ((k : ℤ) ^ 4 + 4 * (k : ℤ) ^ 3 + 5 * (k : ℤ) ^ 2 + 8 * (k : ℤ) + 6) = 96 * (2 * t) := by
      rw [ht]
      ring
    refine ⟨2 * t, ?_⟩
    rw [h32]

lemma num_rec {n : ℕ} (hn : 5 < n) :
    num n = 4 * num (n - 1) - 5 * num (n - 2) + 5 * num (n - 4) - 4 * num (n - 5) + num (n - 6) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [show k + k = 2 * k by omega]
    have h1 : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
    have h2 : 2 * k - 2 = 2 * (k - 1) := by omega
    have h4 : 2 * k - 4 = 2 * (k - 2) := by omega
    have h5 : 2 * k - 5 = 2 * (k - 3) + 1 := by omega
    have h6 : 2 * k - 6 = 2 * (k - 3) := by omega
    rw [even_num k, h1, h2, h4, h5, h6, odd_num (k - 1), even_num (k - 1), even_num (k - 2),
      odd_num (k - 3), even_num (k - 3)]
    have c1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    have c2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]
      norm_num
    have c3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ k)]
      norm_num
    rw [c1, c2, c3]
    ring_nf
  · have h1 : 2 * k + 1 - 1 = 2 * k := by omega
    have h2 : 2 * k + 1 - 2 = 2 * (k - 1) + 1 := by omega
    have h4 : 2 * k + 1 - 4 = 2 * (k - 2) + 1 := by omega
    have h5 : 2 * k + 1 - 5 = 2 * (k - 2) := by omega
    have h6 : 2 * k + 1 - 6 = 2 * (k - 3) + 1 := by omega
    rw [odd_num k, h1, h2, h4, h5, h6, even_num k, odd_num (k - 1), odd_num (k - 2), even_num (k - 2),
      odd_num (k - 3)]
    have c1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      norm_num
    have c2 : ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]
      norm_num
    have c3 : ((k - 3 : ℕ) : ℤ) = (k : ℤ) - 3 := by
      rw [Nat.cast_sub (by omega : 3 ≤ k)]
      norm_num
    rw [c1, c2, c3]
    ring_nf

lemma rec {n : ℕ} (hn : 5 < n) :
    a n = 4 * a (n - 1) - 5 * a (n - 2) + 5 * a (n - 4) - 4 * a (n - 5) + a (n - 6) := by
  have h : ∀ m, 96 * a m = num m := by
    intro m
    rw [a_eq_num]
    have hh := Int.ediv_mul_cancel (hdvd m)
    rw [mul_comm]
    exact hh
  have k := num_rec hn
  rw [← h n, ← h (n - 1), ← h (n - 2), ← h (n - 4), ← h (n - 5), ← h (n - 6)] at k
  linarith

end HN271480

namespace HN271480

open PowerSeries

lemma coeff_shift (m k : ℕ) :
    ((PowerSeries.mk a) * (X : PowerSeries ℤ) ^ k).coeff m =
      if k ≤ m then a (m - k) else 0 := by
  split_ifs with h
  · rw [show m = m - k + k by omega, PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_mk]
    congr 1
    omega
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [PowerSeries.coeff_X_pow]
    simp only [show j ≠ k by omega, if_false, mul_zero]

/-- Coefficient of a power series multiplied by a natural number. -/
lemma coeff_nat_mul (n c : ℕ) (f : PowerSeries ℤ) :
    ((c : PowerSeries ℤ) * f).coeff n = (c : ℤ) * f.coeff n := by
  rw [show (c : PowerSeries ℤ) = C (c : ℤ) from (map_natCast C c).symm]
  rw [PowerSeries.coeff_C_mul]

lemma coeff_expansion (n : ℕ) :
    ((PowerSeries.mk a) * (1 - 4 * (X : PowerSeries ℤ) + 5 * X ^ 2 - 5 * X ^ 4 + 4 * X ^ 5 - X ^ 6)).coeff n
      = a n - 4 * (if 1 ≤ n then a (n - 1) else 0) + 5 * (if 2 ≤ n then a (n - 2) else 0)
        - 5 * (if 4 ≤ n then a (n - 4) else 0) + 4 * (if 5 ≤ n then a (n - 5) else 0)
        - (if 6 ≤ n then a (n - 6) else 0) := by
  have hA : (PowerSeries.mk a) * (1 - 4 * (X : PowerSeries ℤ) + 5 * X ^ 2 - 5 * X ^ 4 + 4 * X ^ 5 - X ^ 6)
      = (PowerSeries.mk a) - 4 * ((PowerSeries.mk a) * X ^ 1) + 5 * ((PowerSeries.mk a) * X ^ 2)
        - 5 * ((PowerSeries.mk a) * X ^ 4) + 4 * ((PowerSeries.mk a) * X ^ 5)
        - (PowerSeries.mk a) * X ^ 6 := by
    ring
  rw [hA]
  simp only [map_add, map_sub, PowerSeries.coeff_mk]
  rw [show (coeff n) (4 * ((PowerSeries.mk a) * X ^ 1)) = 4 * (coeff n) ((PowerSeries.mk a) * X ^ 1) by
    rw [show (4 : PowerSeries ℤ) = C 4 from (map_natCast C 4).symm]
    rw [PowerSeries.coeff_C_mul],
    show (coeff n) (5 * ((PowerSeries.mk a) * X ^ 2)) = 5 * (coeff n) ((PowerSeries.mk a) * X ^ 2) by
    rw [show (5 : PowerSeries ℤ) = C 5 from (map_natCast C 5).symm]
    rw [PowerSeries.coeff_C_mul],
    show (coeff n) (5 * ((PowerSeries.mk a) * X ^ 4)) = 5 * (coeff n) ((PowerSeries.mk a) * X ^ 4) by
    rw [show (5 : PowerSeries ℤ) = C 5 from (map_natCast C 5).symm]
    rw [PowerSeries.coeff_C_mul],
    show (coeff n) (4 * ((PowerSeries.mk a) * X ^ 5)) = 4 * (coeff n) ((PowerSeries.mk a) * X ^ 5) by
    rw [show (4 : PowerSeries ℤ) = C 4 from (map_natCast C 4).symm]
    rw [PowerSeries.coeff_C_mul],
    coeff_shift n 1, coeff_shift n 2, coeff_shift n 4, coeff_shift n 5, coeff_shift n 6]

end HN271480

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main := by
  constructor
  · intro n hn
    exact HN271480.rec hn
  · have hq : ((1 - X) ^ 5 * (1 + X) : PowerSeries ℤ) =
        1 - 4 * X + 5 * X ^ 2 - 5 * X ^ 4 + 4 * X ^ 5 - X ^ 6 := by
      ring
    rw [hq]
    have h2 : (2 : PowerSeries ℤ) = C 2 := (map_natCast C 2).symm
    rw [h2]
    apply PowerSeries.ext
    intro n
    rw [HN271480.coeff_expansion n]
    by_cases hn : 6 ≤ n
    · have hrec := HN271480.rec (by omega : 5 < n)
      have hz : ((1 : PowerSeries ℤ) - C 2 * X + X ^ 2 + C 2 * X ^ 3 - X ^ 4).coeff n = 0 := by
        simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          PowerSeries.coeff_one, PowerSeries.coeff_X]
        norm_num [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
          show n ≠ 3 by omega, show n ≠ 4 by omega]
      rw [hz]
      have h1 : (1 : ℕ) ≤ n := by omega
      have h2' : (2 : ℕ) ≤ n := by omega
      have h4 : (4 : ℕ) ≤ n := by omega
      have h5 : (5 : ℕ) ≤ n := by omega
      have h6 : (6 : ℕ) ≤ n := by omega
      simp only [if_pos h1, if_pos h2', if_pos h4, if_pos h5, if_pos h6]
      linarith
    · interval_cases n <;>
        (simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          PowerSeries.coeff_one, PowerSeries.coeff_X]
         norm_num [OMA.S_oeis_a271480.a, HN271480.num])
