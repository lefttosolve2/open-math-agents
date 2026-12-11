import OMAStatements.S_oeis_a398920
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

namespace OMA.S_oeis_a398920

open Finset Filter Asymptotics

private lemma triangle_est (N i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    0 ≤ (N:ℝ)^2 / (2*i*j) - triangle N i j ∧
    (N:ℝ)^2 / (2*i*j) - triangle N i j ≤ (N:ℝ)/i + (N:ℝ)/j := by
  set q := N / i; set r := N % i
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hr : (r:ℝ) ≤ i := by exact_mod_cast (Nat.mod_lt N hi).le
  have he : (r:ℝ) + i * q = N := by exact_mod_cast Nat.mod_add_div N i
  have hS : ∑ u ∈ range q, ((N:ℝ) - i * ((u:ℝ) + 1)) = q * N - i * ((q:ℝ) * (q + 1) / 2) := by
    have hs : ∀ m : ℕ, ∑ u ∈ range m, ((u:ℝ) + 1) = (m:ℝ) * (m + 1) / 2 := fun m => by
      induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
    rw [sum_sub_distrib, ← mul_sum, hs]; simp
  have hpt (u : ℕ) (hu : u ∈ range q) :
      (((N - i * (u + 1)) / j : ℕ) : ℝ) * j ≤ (N:ℝ) - i * ((u:ℝ) + 1) ∧
      (N:ℝ) - i * ((u:ℝ) + 1) ≤ ((((N - i * (u + 1)) / j : ℕ) : ℝ) + 1) * j := by
    have hle : i * (u + 1) ≤ N := by simpa [mul_comm] using (Nat.le_div_iff_mul_le hi).mp (mem_range.mp hu)
    have h1 : (((N - i * (u + 1)) / j : ℕ) : ℝ) * j ≤ ((N - i * (u + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (N - i * (u + 1)) j
    have h2 : ((N - i * (u + 1) : ℕ) : ℝ) ≤ ((((N - i * (u + 1)) / j : ℕ) : ℝ) + 1) * j := by
      exact_mod_cast (show N - i * (u + 1) ≤ ((N - i * (u + 1)) / j + 1) * j by
        simpa [mul_comm] using (Nat.lt_mul_div_succ (N - i * (u + 1)) hj).le)
    rw [Nat.cast_sub hle] at h1 h2; push_cast at h1 h2; exact ⟨h1, h2⟩
  have h1 : (triangle N i j : ℝ) * j ≤ q * N - i * ((q:ℝ) * (q + 1) / 2) := by
    simpa [triangle, q, ← sum_mul, hS] using sum_le_sum fun u hu => (hpt u hu).1
  have h2 : q * N - i * ((q:ℝ) * (q + 1) / 2) ≤ ((triangle N i j : ℝ) + q) * j := by
    simpa [triangle, q, ← sum_mul, sum_add_distrib, hS] using sum_le_sum fun u hu => (hpt u hu).2
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hq0 : (0:ℝ) ≤ q := by positivity
  have harea : (N:ℝ)^2 - 2*i*((q:ℝ)*N - i*(q*(q+1)/2)) = r^2 + i*(i*q) := by rw [← he]; ring
  constructor
  · rw [sub_nonneg, le_div_iff₀ (by positivity)]
    have : (0:ℝ) ≤ r^2 + i*(i*q) := by positivity
    linarith [harea, mul_le_mul_of_nonneg_left h1 hi'.le]
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity),
      show ((N:ℝ)/i + (N:ℝ)/j + triangle N i j) * (2*i*j) = 2*N*j + 2*N*i + 2*i*((triangle N i j:ℝ)*j) by field_simp]
    have ha2 : (r:ℝ)^2 + i*(i*q) ≤ i*N := by rw [← he]; nlinarith [mul_nonneg hr0 (sub_nonneg.mpr hr)]
    linarith [harea, ha2, mul_le_mul_of_nonneg_left h2 hi'.le,
      mul_le_mul_of_nonneg_right (show (i:ℝ)*q ≤ N by linarith) hj'.le,
      mul_nonneg (by positivity : (0:ℝ) ≤ N) hi'.le]

theorem solution :
    (fun N : ℕ => (count N : ℝ) - (N:ℝ)^2 * (Real.log N)^2 / 4)
      =O[atTop] (fun N : ℕ => (N:ℝ)^2 * Real.log N) := by
  apply Asymptotics.IsBigO.of_bound 6
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 1] with N hL hN
  change 1 ≤ Real.log N at hL
  let w : ℕ → ℝ := fun i => ((i:ℝ) + 1)⁻¹
  let H : ℝ := ∑ i ∈ range N, w i
  let P : ℝ := ∑ j ∈ range N, ∑ i ∈ range j, w i * w j
  have hw (i : ℕ) : 0 ≤ w i ∧ w i ≤ 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])⟩
  have hH : Real.log N ≤ H ∧ H ≤ 1 + Real.log N := by
    have : H = (harmonic N : ℝ) := by simp [H, w, harmonic]
    rw [this]; exact ⟨by simpa using log_le_harmonic_floor (N:ℝ) (by positivity), harmonic_le_one_add_log N⟩
  have hSq : ∀ m, 2 * (∑ j ∈ range m, ∑ i ∈ range j, w i * w j) + ∑ i ∈ range m, (w i)^2 =
      (∑ i ∈ range m, w i)^2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ (f := fun i => (w i)^2), sum_range_succ (f := w), ← sum_mul]
      nlinarith
  have hS : 0 ≤ H^2 - 2 * P ∧ H^2 - 2 * P ≤ H := by
    rw [show H^2 - 2 * P = ∑ i ∈ range N, (w i)^2 by linarith [hSq N]]
    exact ⟨sum_nonneg fun _ _ => sq_nonneg _,
      sum_le_sum fun i _ => by nlinarith [hw i]⟩
  have hp (i j : ℕ) :
      0 ≤ (N:ℝ)^2 / 2 * (w i * w j) - triangle N (i + 1) (j + 1) ∧
      (N:ℝ)^2 / 2 * (w i * w j) - triangle N (i + 1) (j + 1) ≤ (N:ℝ) * (w i + w j) := by
    have hh := triangle_est N (i + 1) (j + 1) (by omega) (by omega)
    simp only [Nat.cast_add_one] at hh
    simpa only [w, div_eq_mul_inv, mul_inv_rev, mul_add, mul_assoc, mul_left_comm, mul_comm] using hh
  have hA1 : 0 ≤ (N:ℝ)^2 / 2 * P - count N := by
    have : (N:ℝ)^2 / 2 * P - count N =
        ∑ j ∈ range N, ∑ i ∈ range j, ((N:ℝ)^2 / 2 * (w i * w j) - triangle N (i + 1) (j + 1)) := by
      simp [P, count, mul_sum, sum_sub_distrib]
    rw [this]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => (hp _ _).1
  have hA2 : (N:ℝ)^2 / 2 * P - count N ≤ 2 * (N:ℝ)^2 * H := by
    have hsw : ∑ j ∈ range N, ∑ i ∈ range j, (w i + w j) ≤ 2 * N * H := by
      calc _ ≤ ∑ j ∈ range N, ∑ i ∈ range N, (w i + w j) :=
            sum_le_sum fun j hj => sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le)
              fun i _ _ => add_nonneg (hw i).1 (hw j).1
        _ = _ := by simp [sum_add_distrib, H, ← mul_sum]; ring
    have hsub : (N:ℝ)^2 / 2 * P - count N ≤ (N:ℝ) * ∑ j ∈ range N, ∑ i ∈ range j, (w i + w j) := by
      have : (N:ℝ)^2 / 2 * P - count N =
          ∑ j ∈ range N, ∑ i ∈ range j, ((N:ℝ)^2 / 2 * (w i * w j) - triangle N (i + 1) (j + 1)) := by
        simp [P, count, mul_sum, sum_sub_distrib]
      rw [this, mul_sum]; refine sum_le_sum fun j _ => ?_
      rw [mul_sum]; exact sum_le_sum fun i _ => (hp i j).2
    nlinarith [mul_le_mul_of_nonneg_left hsw (by positivity : (0:ℝ) ≤ N)]
  change ‖(count N : ℝ) - (N:ℝ)^2 * (Real.log N)^2 / 4‖ ≤ 6 * ‖(N:ℝ)^2 * Real.log N‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg (N:ℝ)) (show 0 ≤ Real.log N by linarith)), abs_le]
  have hn2 : (0:ℝ) ≤ (N:ℝ)^2 := sq_nonneg _
  have hdiff : 0 ≤ H^2 - (Real.log N)^2 ∧ H^2 - (Real.log N)^2 ≤ 2 * H := by
    constructor <;> nlinarith [hH.1, hH.2, hL]
  have U := mul_le_mul_of_nonneg_left hS.2 hn2
  have V := mul_nonneg hn2 hS.1
  have W := mul_le_mul_of_nonneg_left hdiff.2 hn2
  have Z := mul_nonneg hn2 hdiff.1
  have T := mul_le_mul_of_nonneg_left (by linarith : H ≤ 2 * Real.log N) hn2
  constructor <;> linarith only [U, V, W, Z, T, hA1, hA2]

end OMA.S_oeis_a398920

theorem OMA.solution : type_of% @OMA.S_oeis_a398920.main :=
  OMA.S_oeis_a398920.solution
