import OMAStatements.S_oeis_a277411
import Mathlib

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: base m is 0 at m = 0 and 1 afterwards, so the inner sum for r = m + 2 is the sum of C(r, i) over
-- 2 <= i <= r - 1, which equals 2^r - 2 - r (Nat.sum_range_choose). Summing gives 2 a(n) + n (n + 7) + 8 = 8 * 2^n
-- by induction. The closed form gives the recurrence and the coefficients of gf * (1 - X)^3 (1 - 2X).

namespace OMA.P277411
open OMA.S_oeis_a277411

lemma base_succ : ∀ m, base (m + 1) = 1
  | 0 => by simp [base]
  | m + 1 => by rw [base, base_succ m]; simp

lemma inner (m : ℕ) :
    (∑ i ∈ Finset.range (m + 3), productTerm (m + 2) i) + 2 + (m + 2) = 2 ^ (m + 2) := by
  have hc := Nat.sum_range_choose (m + 2)
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ'] at hc ⊢
  have hterm : ∀ i ∈ Finset.range m, productTerm (m + 2) (i + 1 + 1) = (m + 2).choose (i + 1 + 1) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold productTerm
    obtain ⟨k, hk⟩ : ∃ k, m + 2 - (i + 1 + 1) = k + 1 := ⟨m - i - 1, by omega⟩
    rw [hk, base_succ, base_succ]
    simp
  rw [Finset.sum_congr rfl hterm]
  have h0 : base 0 = 0 := rfl
  simp [productTerm, base_succ, h0] at hc ⊢
  omega

lemma closed (n : ℕ) : 2 * a n + n * (n + 7) + 8 = 8 * 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h1 : a (n + 1) = a n + ∑ i ∈ Finset.range (n + 3), productTerm (n + 2) i := by
      simp only [a]
      rw [linear]
    have h2 := inner n
    rw [h1]
    zify at ih h2 ⊢
    rw [pow_succ]
    rw [pow_succ, pow_succ] at h2
    linear_combination ih + 2 * h2

lemma qform (n : ℕ) : (a n : ℚ) = 4 * 2 ^ n - 4 - n * (n + 7) / 2 := by
  have h : ((2 * a n + n * (n + 7) + 8 : ℕ) : ℚ) = ((8 * 2 ^ n : ℕ) : ℚ) := by rw [closed n]
  push_cast at h
  linear_combination h / 2

theorem sol : (gf * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) =
      PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X)) ∧
    (∀ n : ℕ, 4 < n → (a n : ℚ) =
      5 * a (n - 1) - 9 * a (n - 2) + 7 * a (n - 3) - 2 * a (n - 4)) ∧
    (∀ n : ℕ, 1 ≤ n → (a n : ℚ) =
      (8 * ((2 : ℚ) ^ n - 1) - n * ((n : ℚ) + 7)) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (gf * ((1 - PowerSeries.X) ^ 3 * (1 - 2 * PowerSeries.X)) : PowerSeries ℚ) =
        gf - PowerSeries.C (5 : ℚ) * (gf * PowerSeries.X ^ 1) + PowerSeries.C (9 : ℚ) * (gf * PowerSeries.X ^ 2)
          - PowerSeries.C (7 : ℚ) * (gf * PowerSeries.X ^ 3) + PowerSeries.C (2 : ℚ) * (gf * PowerSeries.X ^ 4) := by
      simp only [map_ofNat]; ring
    have e2 : (PowerSeries.X ^ 2 * (3 - 2 * PowerSeries.X) : PowerSeries ℚ) =
        PowerSeries.C (3 : ℚ) * PowerSeries.X ^ 2 - PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 3 := by
      simp only [map_ofNat]; ring
    rw [e1, e2]
    ext n
    simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', gf, PowerSeries.coeff_mk]
    rcases n with _ | _ | _ | _ | m
    · simp [qform]
    · simp [qform]; norm_num
    · simp [qform]; norm_num
    · simp [qform]; norm_num
    · simp [qform]
      ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    rw [qform, qform, qform, qform, qform]
    push_cast
    ring
  · intro n _
    rw [qform]
    ring

end OMA.P277411

theorem OMA.solution : type_of% @OMA.S_oeis_a277411.main := OMA.P277411.sol
