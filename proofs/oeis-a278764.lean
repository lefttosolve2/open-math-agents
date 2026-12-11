import OMAStatements.S_oeis_a278764
import Mathlib.Data.Matrix.Reflection
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.P_oeis_a278764

open OMA.S_oeis_a278764 PowerSeries

private def b : ℕ → ℤ
  | 0 => 5 | 1 => 13 | 2 => 33 | 3 => 83 | 4 => 208 | 5 => 521
  | n + 6 => 3 * b (n + 5) - 2 * b (n + 4) + 3 * b (n + 3) - 3 * b (n + 2) + b (n + 1) - b n

private def u (n : ℕ) : ℤ := 5 * b n + 1

private theorem u_step (n : ℕ) : u (n + 5) = 2 * u (n + 4) + 3 * u (n + 2) + u n := by
  have hb : ∀ k, b (k + 5) = 2 * b (k + 4) + 3 * b (k + 2) + b k + 1 := fun k => by
    induction k with
    | zero => decide
    | succ k ih =>
      have : b (k + 6) = 3 * b (k + 5) - 2 * b (k + 4) + 3 * b (k + 3) - 3 * b (k + 2) + b (k + 1) - b k := rfl
      simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega
  unfold u; have := hb n; omega

private theorem u_ratios (n : ℕ) : 5 * u n ≤ 2 * u (n + 1) ∧ 20 * u (n + 1) ≤ 51 * u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 5
    · interval_cases n <;> norm_num [u, b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    obtain ⟨_, _⟩ := ih k (by omega); obtain ⟨_, _⟩ := ih (k + 2) (by omega); obtain ⟨_, _⟩ := ih (k + 4) (by omega)
    have := u_step k; have := u_step (k + 1)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *; omega

private theorem u_min (n : ℕ) : 26 ≤ u n := by
  induction n with | zero => decide | succ n ih => have := (u_ratios n).1; omega

private def err (n : ℕ) : ℤ := u (n + 1) ^ 2 - u n * u (n + 2)

private inductive V | mk (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℤ)

private def minors (n : ℕ) : V :=
  ⟨err n, u (n + 1) * u (n + 2) - u n * u (n + 3), u (n + 1) * u (n + 3) - u n * u (n + 4),
    u (n + 1) * u (n + 4) - u n * u (n + 5), u (n + 2) ^ 2 - u (n + 1) * u (n + 3),
    u (n + 2) * u (n + 3) - u (n + 1) * u (n + 4), u (n + 2) * u (n + 4) - u (n + 1) * u (n + 5),
    u (n + 3) ^ 2 - u (n + 2) * u (n + 4), u (n + 3) * u (n + 4) - u (n + 2) * u (n + 5),
    u (n + 4) ^ 2 - u (n + 3) * u (n + 5)⟩

private def step : V → V
  | ⟨a, b, c, d, e, f, g, h, i, j⟩ =>
    ⟨-d, -g, -i, -j, a + 3 * d, b, c + 2 * d, e - 3 * i, f + 2 * g - 3 * j, h + 2 * i⟩

private def row : ℕ → V
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | k + 1 => step (row k)

private def dot : V → V → ℤ
  | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ =>
    a0*b0 + a1*b1 + a2*b2 + a3*b3 + a4*b4 + a5*b5 + a6*b6 + a7*b7 + a8*b8 + a9*b9

private def c : ℕ → ℤ
  | 0 => 1526 | 1 => -4075 | 2 => -4983 | 3 => 18603 | 4 => 753
  | 5 => -28737 | 6 => 11732 | 7 => 1552 | 8 => -25 | 9 => 5336 | _ => 0

private def comb : ℕ → V
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | k + 1 =>
    match comb k, row k with
    | ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ =>
      let s := c k
      ⟨a0+s*b0, a1+s*b1, a2+s*b2, a3+s*b3, a4+s*b4, a5+s*b5, a6+s*b6, a7+s*b7, a8+s*b8, a9+s*b9⟩

private theorem err_stride (n : ℕ) : err (n + 19) = ∑ i ∈ Finset.range 10, c i * err (n + i) := by
  have hstep (v : V) (m : ℕ) : dot v (minors (m + 1)) = dot (step v) (minors m) := by
    rcases v with ⟨a, b, c, d, e, f, g, h, i, j⟩
    have h5 := u_step m; have h6 := u_step (m + 1)
    simp only [dot, step, minors, err, Nat.add_assoc]; rw [h6, h5]; ring
  have hrow : ∀ k m, err (m + k) = dot (row k) (minors m) := fun k => by
    induction k with
    | zero => intro m; simp [row, minors, dot]
    | succ k ih => intro m; rw [show m + (k + 1) = (m + 1) + k by omega, ih, hstep, row]
  have hcomb : ∀ k v, dot (comb k) v = ∑ i ∈ Finset.range k, c i * dot (row i) v := fun k v => by
    induction k with
    | zero => rcases v with ⟨⟩; simp [comb, dot]
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih]; simp only [comb]
      rcases comb k with ⟨⟩; rcases row k with ⟨⟩; rcases v with ⟨⟩; simp only [dot]; ring
  have hcert : row 19 = comb 10 := rfl
  rw [hrow, hcert, hcomb]
  exact Finset.sum_congr rfl fun i _ => by rw [← hrow]

private theorem err_bound (n : ℕ) : 4 * |err n| ≤ 9 * u n := by
  have hit : ∀ m k : ℕ, (5 : ℤ) ^ k * u m ≤ 2 ^ k * u (m + k) := fun m k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left (u_ratios (m + k)).1 (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k)
      have := mul_le_mul_of_nonneg_left ih (by decide : (0 : ℤ) ≤ 5)
      rw [Nat.add_assoc] at h; rw [pow_succ, pow_succ]; linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 19
    · interval_cases n <;> norm_num [err, u, b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 19 := ⟨n - 19, by omega⟩
    have h1 : 4 * |err (k + 19)| ≤ ∑ i ∈ Finset.range 10, |c i| * (9 * u (k + i)) := by
      rw [err_stride, ← abs_of_nonneg (by decide : (0 : ℤ) ≤ 4), ← abs_mul, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have := Finset.mem_range.mp hi
      rw [mul_left_comm, abs_mul, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (abs_nonneg _)
    have h2 : (5 : ℤ) ^ 19 * ∑ i ∈ Finset.range 10, |c i| * u (k + i) ≤ (5 : ℤ) ^ 19 * u (k + 19) := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ Finset.range 10, (5 : ℤ) ^ 19 * (|c i| * u (k + i))
        _ ≤ ∑ i ∈ Finset.range 10, |c i| * 5 ^ i * 2 ^ (19 - i) * u (k + 19) :=
            Finset.sum_le_sum fun i hi => by
              have := Finset.mem_range.mp hi
              have hi' := hit (k + i) (19 - i)
              rw [show k + i + (19 - i) = k + 19 by omega] at hi'
              have hp : (5 : ℤ) ^ 19 = 5 ^ i * 5 ^ (19 - i) := by rw [← pow_add]; congr 1; omega
              rw [hp]
              have := mul_le_mul_of_nonneg_left hi' (mul_nonneg (abs_nonneg (c i)) (pow_nonneg (by decide : (0 : ℤ) ≤ 5) i))
              linarith
        _ = (∑ i ∈ Finset.range 10, |c i| * 5 ^ i * 2 ^ (19 - i)) * u (k + 19) := by rw [Finset.sum_mul]
        _ ≤ (5 : ℤ) ^ 19 * u (k + 19) :=
            mul_le_mul_of_nonneg_right (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, c]; norm_num)
              (by have := u_min (k + 19); omega)
    have h3 : ∑ i ∈ Finset.range 10, |c i| * (9 * u (k + i)) = 9 * ∑ i ∈ Finset.range 10, |c i| * u (k + i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith [pow_pos (by decide : (0 : ℤ) < 5) 19]

private theorem a_eq_b (n : ℕ) : (a n : ℤ) = b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 2
    · interval_cases n <;> rfl
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    change (↑(a (k + 1) ^ 2 / a k) : ℤ) = b (k + 2)
    rw [Int.natCast_ediv, Int.natCast_pow, ih (k + 1) (by omega), ih k (by omega)]
    have hrel : 25 * (b (k + 1) ^ 2 - b k * b (k + 2)) = err k + u k + u (k + 2) - 2 * u (k + 1) := by unfold err u; ring
    have := abs_le.mp (show |4 * err k| ≤ 9 * u k by rw [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 4)]; exact err_bound k)
    have := u_ratios k; have := u_ratios (k + 1); have := u_min k
    have : u k = 5 * b k + 1 := rfl
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    rw [Int.ediv_eq_iff_of_pos (by omega), mul_comm (b (k + 2))]; exact ⟨by omega, by omega⟩

theorem main_proof : type_of% @OMA.S_oeis_a278764.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    simp only [a_eq_b]; rfl
  · simp only [a_eq_b]
    rw [show ((1 - X) * (1 - 2 * X - 3 * X ^ 3 - X ^ 5) : ℤ⟦X⟧) =
        1 - C 3 * X ^ 1 + C 2 * X ^ 2 - C 3 * X ^ 3 + C 3 * X ^ 4 - X ^ 5 + X ^ 6 by simp; ring,
      show (5 - 2 * X + 4 * X ^ 2 - 5 * X ^ 3 + X ^ 4 - 2 * X ^ 5 : ℤ⟦X⟧) =
        C 5 - C 2 * X ^ 1 + C 4 * X ^ 2 - C 5 * X ^ 3 + X ^ 4 - C 2 * X ^ 5 by simp]
    ext n
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_C, coeff_X_pow]
    by_cases h : n < 6
    · interval_cases n <;> norm_num [b]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
    have h1 : ∀ j ≤ 6, j ≤ k + 6 := by omega
    have h2 : ∀ j < 6, k + 6 ≠ j := by omega
    simp only [h1, h2, if_true, if_false, Nat.reduceLeDiff, Nat.reduceLT]
    change b (k + 6) - 3 * b (k + 5) + 2 * b (k + 4) - 3 * b (k + 3) + 3 * b (k + 2) - b (k + 1) + b k = _
    have : b (k + 6) = 3 * b (k + 5) - 2 * b (k + 4) + 3 * b (k + 3) - 3 * b (k + 2) + b (k + 1) - b k := rfl
    omega

end OMA.P_oeis_a278764

theorem OMA.solution : type_of% @OMA.S_oeis_a278764.main := OMA.P_oeis_a278764.main_proof
