import OMAReductions.R_CramerConjecture_cramer_conjecture_R1_H1_R1
import Mathlib

/-!
Discrete second-difference identity: for F n = ∑ k < n, f k * (n - k) one has
F (x + 2h) - 2 F (x + h) + F x = ∑ j < h, f (x + j) * j + ∑ j < h, f (x + h + j) * (h - j).
The natural witnesses C, m, X then give the real constants C and 1 / (m + 1).
-/

namespace CramerSecondDiff

open Finset

theorem second_diff (f : ℕ → ℝ) (x h : ℕ) :
    (∑ k ∈ range (x + 2 * h), f k * (((x + 2 * h : ℕ) : ℝ) - k)) -
        2 * (∑ k ∈ range (x + h), f k * (((x + h : ℕ) : ℝ) - k)) +
        ∑ k ∈ range x, f k * ((x : ℝ) - k) =
      ∑ j ∈ range h, f (x + j) * (j : ℝ) +
        ∑ j ∈ range h, f (x + h + j) * ((h - j : ℕ) : ℝ) := by
  have e0 : x + 2 * h = x + h + h := by ring
  have s1 : (∑ k ∈ range (x + 2 * h), f k * (((x + 2 * h : ℕ) : ℝ) - k)) =
      ∑ k ∈ range x, f k * ((x : ℝ) + 2 * h - k) +
        ∑ j ∈ range h, f (x + j) * (2 * (h : ℝ) - j) +
        ∑ j ∈ range h, f (x + h + j) * ((h : ℝ) - j) := by
    rw [e0, sum_range_add, sum_range_add]
    congr 1
    · congr 1
      · exact sum_congr rfl fun k _ => by push_cast; ring
      · exact sum_congr rfl fun k _ => by push_cast; ring
    · exact sum_congr rfl fun k _ => by push_cast; ring
  have s2 : (∑ k ∈ range (x + h), f k * (((x + h : ℕ) : ℝ) - k)) =
      ∑ k ∈ range x, f k * ((x : ℝ) + h - k) +
        ∑ j ∈ range h, f (x + j) * ((h : ℝ) - j) := by
    rw [sum_range_add]
    congr 1
    · exact sum_congr rfl fun k _ => by push_cast; ring
    · exact sum_congr rfl fun k _ => by push_cast; ring
  have s3 : ∑ j ∈ range h, f (x + h + j) * ((h - j : ℕ) : ℝ) =
      ∑ j ∈ range h, f (x + h + j) * ((h : ℝ) - j) :=
    sum_congr rfl fun j hj => by
      rw [Nat.cast_sub (mem_range.mp hj).le]
  have e1 : ∑ k ∈ range x, f k * ((x : ℝ) + 2 * h - k) -
      2 * (∑ k ∈ range x, f k * ((x : ℝ) + h - k)) +
      ∑ k ∈ range x, f k * ((x : ℝ) - k) = 0 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_eq_zero fun k _ => by ring
  have e2 : ∑ j ∈ range h, f (x + j) * (2 * (h : ℝ) - j) -
      2 * (∑ j ∈ range h, f (x + j) * ((h : ℝ) - j)) =
      ∑ j ∈ range h, f (x + j) * (j : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [s1, s2, s3]
  linarith

end CramerSecondDiff

open Filter Real Asymptotics ArithmeticFunction Finset in
theorem OMA.solution : OMA.R_CramerConjecture_cramer_conjecture_R1_H1_R1.H1 := by
  rintro ⟨C, m, X, hC, h⟩
  intro F
  have hC0 : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  refine ⟨(C : ℝ), 1 / ((m : ℝ) + 1), hC0, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop X] with x hx
  intro h'
  have key := h x hx
  simp only at key
  have hid := CramerSecondDiff.second_diff (fun k => (Λ k : ℝ)) x h'
  show 1 / ((m : ℝ) + 1) * (h' : ℝ) ^ 2 ≤ F (x + 2 * h') - 2 * F (x + h') + F x
  have hF : F (x + 2 * h') - 2 * F (x + h') + F x =
      ∑ j ∈ range h', (Λ (x + j) : ℝ) * (j : ℝ) +
        ∑ j ∈ range h', (Λ (x + h' + j) : ℝ) * ((h' - j : ℕ) : ℝ) := hid
  rw [hF, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith [key]
