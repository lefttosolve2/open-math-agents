import OMAStatements.S_oeis_a054149
import Mathlib

namespace LTS_A054149

open Finset PowerSeries OMA.S_oeis_a054149

noncomputable def S (m k : ℕ) : ℚ := T (m+k) k

theorem sum_first (lo hi : ℕ) (h : lo ≤ hi) (f : ℕ → ℚ) :
    (∑ r ∈ Icc lo hi, f r) = f lo + ∑ r ∈ Icc (lo+1) hi, f r := by
  have hs : Icc lo hi = insert lo (Icc (lo+1) hi) := by
    ext r
    simp only [mem_Icc, mem_insert]
    omega
  rw [hs, sum_insert]
  simp

theorem unroll (m k : ℕ) (hk : 0 < k) :
    S m k = ∑ j ∈ range k, ∑ r ∈ Icc m (m+k-j), S r j := by
  cases k with
  | zero => omega
  | succ k =>
      change T (m+(k+1)) (k+1) = _
      rw [T, if_pos (by omega : k+1 ≤ m+(k+1)), Nat.add_sub_cancel]
      rw [← Finset.sum_range (n := k+1) (fun j : ℕ => ∑ i ∈ Icc (m+j) (m+(k+1)), T i j)]
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      refine sum_bij (fun i _ => i-j) ?_ ?_ ?_ ?_
      · intro i hi
        have hh := mem_Icc.mp hi
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i hi l hl h
        have hi' := (mem_Icc.mp hi).1
        have hl' := (mem_Icc.mp hl).1
        omega
      · intro r hr
        have hr' := mem_Icc.mp hr
        exact ⟨r+j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have hi' := (mem_Icc.mp hi).1
        simp [S, show i-j+j = i by omega]

theorem row_zero (m : ℕ) : S m 0 = m := by simp [S, T]

theorem row_one (m : ℕ) : S m 1 = 2*(m:ℚ)+1 := by
  rw [unroll m 1 (by omega), sum_range_one, Nat.sub_zero, sum_first m (m+1) (by omega)]
  simp [row_zero, Nat.cast_add]
  ring

theorem first_difference (m k : ℕ) (hk : 0 < k) :
    S m (k+1) = 2*S (m+1) k + ∑ j ∈ range (k+1), S m j := by
  have hsum :
      (∑ j ∈ range k, ∑ r ∈ Icc m (m+(k+1)-j), S r j) =
      (∑ j ∈ range k, S m j) + S (m+1) k := by
    rw [unroll (m+1) k hk, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [sum_first m (m+(k+1)-j) (by omega),
      show m+(k+1)-j = (m+1)+k-j by omega]
  rw [unroll m (k+1) (by omega), sum_range_succ, hsum,
    show m+(k+1)-k = m+1 by omega, sum_first m (m+1) (by omega),
    sum_range_succ (S m) k]
  simp
  ring

theorem column_step (m k : ℕ) :
    S m (k+3) = 2*S m (k+2) + 2*S (m+1) (k+2) - 2*S (m+1) (k+1) := by
  have h0 := first_difference m (k+1) (by omega)
  have h1 := first_difference m (k+2) (by omega)
  rw [sum_range_succ] at h1
  linarith

theorem row_two (m : ℕ) : S m 2 = 7*(m:ℚ)+7 := by
  rw [first_difference m 1 (by omega), sum_range_succ, sum_range_one]
  simp [row_zero, row_one, Nat.cast_add]
  ring

noncomputable def slope (k : ℕ) : ℚ := S 1 k - S 0 k
noncomputable def intercept (k : ℕ) : ℚ := S 0 k

theorem affine (m k : ℕ) : S m k = (m:ℚ)*slope k + intercept k := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
      rcases k with _ | _ | _ | k
      · norm_num [slope, intercept, row_zero]
      · norm_num [slope, intercept, row_one]
        ring
      · norm_num [slope, intercept, row_two]
        ring
      · have h1 := ih (k+1) (by omega)
        have h2 := ih (k+2) (by omega)
        unfold slope intercept
        rw [column_step m k, column_step 1 k, column_step 0 k]
        simp only [h1, h2, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
        ring

theorem slope_step (k : ℕ) : slope (k+3) = 4*slope (k+2) - 2*slope (k+1) := by
  unfold slope
  rw [column_step 1 k, column_step 0 k]
  simp only [affine (k := k+1), affine (k := k+2)]
  norm_num
  ring

theorem intercept_step (k : ℕ) :
    intercept (k+3) = 4*intercept (k+2) - 2*intercept (k+1) +
        2*slope (k+2) - 2*slope (k+1) := by
  conv_lhs => rw [intercept, column_step 0 k]
  simp only [affine (k := k+1), affine (k := k+2)]
  norm_num
  ring

theorem diagonal (n : ℕ) : a (n+1) = (n:ℚ)*slope (n+1) + intercept (n+1) := by
  unfold a
  rw [show 2*(n+1)-1 = n+(n+1) by omega]
  exact affine n (n+1)

theorem shifted_step (n : ℕ) :
    a (n+5) = 8*a (n+4) - 20*a (n+3) + 16*a (n+2) - 4*a (n+1) := by
  simp only [diagonal (n+4), diagonal (n+3), diagonal (n+2), diagonal (n+1), diagonal n,
    slope_step (n+2), slope_step (n+1), slope_step n,
    intercept_step (n+2), intercept_step (n+1), intercept_step n, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem recurrence (n : ℕ) (h : 5 ≤ n) :
    a n = 8*a (n-1)-20*a (n-2)+16*a (n-3)-4*a (n-4) := by
  have h' := shifted_step (n-5)
  rw [show n-5+5=n by omega, show n-5+4=n-1 by omega,
    show n-5+3=n-2 by omega, show n-5+2=n-3 by omega, show n-5+1=n-4 by omega] at h'
  exact h'

theorem initial :
    a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 14 ∧ a 3 = 84 ∧ a 4 = 410 := by
  have sa1 : slope 1 = 2 := by norm_num [slope, row_one]
  have sb1 : intercept 1 = 1 := by norm_num [intercept, row_one]
  have sa2 : slope 2 = 7 := by norm_num [slope, row_two]
  have sb2 : intercept 2 = 7 := by norm_num [intercept, row_two]
  have sa3 : slope 3 = 24 := by norm_num [show slope 3 = _ from slope_step 0, sa1, sa2]
  have sb3 : intercept 3 = 36 := by norm_num [show intercept 3 = _ from intercept_step 0, sa1, sa2, sb1, sb2]
  have sa4 : slope 4 = 82 := by norm_num [show slope 4 = _ from slope_step 1, sa2, sa3]
  have sb4 : intercept 4 = 164 := by
    norm_num [show intercept 4 = _ from intercept_step 1, sa2, sa3, sb2, sb3]
  refine ⟨by norm_num [a,T], ?_, ?_, ?_, ?_⟩
  · norm_num [diagonal 0, sa1, sb1]
  · norm_num [diagonal 1, sa2, sb2]
  · norm_num [diagonal 2, sa3, sb3]
  · norm_num [diagonal 3, sa4, sb4]

theorem constant_nat (n : ℕ) : PowerSeries.C (n:ℚ) = (n:PowerSeries ℚ) :=
  map_natCast (PowerSeries.C (R := ℚ)) n

theorem scaled_coeff (s : PowerSeries ℚ) (c : ℚ) (n i : ℕ) :
    coeff n ((PowerSeries.C c * X^i)*s) =
      if i ≤ n then c * coeff (n-i) s else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

theorem generating :
    (2*X^2-4*X+1)^2 * PowerSeries.mk a = (X*(2*X^3-8*X^2+6*X+1) : PowerSeries ℚ) := by
  have hp : ((2*X^2-4*X+1)^2 : PowerSeries ℚ) =
      1-PowerSeries.C 8*X^1+PowerSeries.C 20*X^2-PowerSeries.C 16*X^3+PowerSeries.C 4*X^4 := by
    rw [show PowerSeries.C (8:ℚ) = (8:PowerSeries ℚ) from constant_nat 8,
      show PowerSeries.C (20:ℚ) = (20:PowerSeries ℚ) from constant_nat 20,
      show PowerSeries.C (16:ℚ) = (16:PowerSeries ℚ) from constant_nat 16,
      show PowerSeries.C (4:ℚ) = (4:PowerSeries ℚ) from constant_nat 4, pow_one]
    ring
  have hq : (X*(2*X^3-8*X^2+6*X+1) : PowerSeries ℚ) =
      X+PowerSeries.C 6*X^2-PowerSeries.C 8*X^3+PowerSeries.C 2*X^4 := by
    rw [show PowerSeries.C (6:ℚ) = (6:PowerSeries ℚ) from constant_nat 6,
      show PowerSeries.C (8:ℚ) = (8:PowerSeries ℚ) from constant_nat 8,
      show PowerSeries.C (2:ℚ) = (2:PowerSeries ℚ) from constant_nat 2]
    ring
  rw [hp, hq]
  apply PowerSeries.ext
  intro n
  simp only [add_mul, sub_mul, one_mul, map_add, map_sub, scaled_coeff, coeff_mk, coeff_X, coeff_C_mul, coeff_X_pow]
  obtain ⟨h0, h1, h2, h3, h4⟩ := initial
  rcases n with _ | _ | _ | _ | _ | n
  · norm_num [h0]
  · norm_num [h0,h1]
  · norm_num [h0,h1,h2]
  · norm_num [h0,h1,h2,h3]
  · norm_num [h0,h1,h2,h3,h4]
  · have h := shifted_step n
    simp
    linarith

end LTS_A054149

open OMA.S_oeis_a054149 in
theorem OMA.solution : type_of% @OMA.S_oeis_a054149.main := by
  exact ⟨LTS_A054149.generating, LTS_A054149.recurrence⟩
