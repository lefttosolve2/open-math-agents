import OMAStatements.S_oeis_a007392
import Mathlib.Tactic

open PowerSeries
open OMA.S_oeis_a007392

namespace OMA.A007392Proof

lemma e_rec (n : ℕ) (hn : 9 ≤ n) : e n = e (n - 2) + e (n - 5) := by
  conv_lhs => rw [show n = (n - 9) + 9 by omega]
  rw [e]
  have h1 : (n - 9) + 7 = n - 2 := by omega
  have h2 : (n - 9) + 4 = n - 5 := by omega
  rw [h1, h2]

lemma b_rec (n : ℕ) (hn : 13 ≤ n) :
    b n = 3 * b (n - 2) - 3 * b (n - 4) + b (n - 5) + b (n - 6) -
      2 * b (n - 7) + b (n - 9) := by
  have hpar := Nat.mod_two_eq_zero_or_one n
  rcases hpar with hpar | hpar
  all_goals
    have h2 : (n - 2) % 2 = n % 2 := by omega
    have h4 : (n - 4) % 2 = n % 2 := by omega
    have h5 : (n - 5) % 2 = 1 - n % 2 := by omega
    have h6 : (n - 6) % 2 = n % 2 := by omega
    have h7 : (n - 7) % 2 = 1 - n % 2 := by omega
    have h9 : (n - 9) % 2 = 1 - n % 2 := by omega
    simp [b, hpar, h2, h4, h5, h6, h7, h9]
    omega

lemma rec (n : ℕ) (hn : 13 ≤ n) :
    a n = 3 * a (n - 2) - 3 * a (n - 4) + a (n - 5) + a (n - 6) -
      2 * a (n - 7) + a (n - 9) := by
  have he := e_rec n (by omega)
  have he2 := e_rec (n - 2) (by omega)
  have he4 := e_rec (n - 4) (by omega)
  have hb := b_rec n hn
  have h22 : n - 2 - 2 = n - 4 := by omega
  have h25 : n - 2 - 5 = n - 7 := by omega
  have h42 : n - 4 - 2 = n - 6 := by omega
  have h45 : n - 4 - 5 = n - 9 := by omega
  unfold a
  rw [he, he2, he4, hb]
  simp only [h22, h25, h42, h45]
  rw [he4]
  simp only [h42, h45]
  ring

@[simp] lemma coeff_X2_three (p : ℤ⟦X⟧) (n : ℕ) :
    coeff n (p * X ^ 2 * 3) =
      (if 2 ≤ n then coeff (n - 2) p * 3 else 0) := by
  have h3 : (3 : ℤ⟦X⟧) = C (3 : ℤ) := by
    simpa [PowerSeries.algebraMap_eq] using
      (PowerSeries.C_eq_algebraMap (R := ℤ) (r := (3 : ℤ))).symm
  rw [h3, coeff_mul_C, coeff_mul_X_pow']
  split_ifs <;> ring

@[simp] lemma coeff_X4_three (p : ℤ⟦X⟧) (n : ℕ) :
    coeff n (p * X ^ 4 * 3) =
      (if 4 ≤ n then coeff (n - 4) p * 3 else 0) := by
  have h3 : (3 : ℤ⟦X⟧) = C (3 : ℤ) := by
    simpa [PowerSeries.algebraMap_eq] using
      (PowerSeries.C_eq_algebraMap (R := ℤ) (r := (3 : ℤ))).symm
  rw [h3, coeff_mul_C, coeff_mul_X_pow']
  split_ifs <;> ring

@[simp] lemma coeff_X7_two (p : ℤ⟦X⟧) (n : ℕ) :
    coeff n (p * X ^ 7 * 2) =
      (if 7 ≤ n then coeff (n - 7) p * 2 else 0) := by
  have h2 : (2 : ℤ⟦X⟧) = C (2 : ℤ) := by
    simpa [PowerSeries.algebraMap_eq] using
      (PowerSeries.C_eq_algebraMap (R := ℤ) (r := (2 : ℤ))).symm
  rw [h2, coeff_mul_C, coeff_mul_X_pow']
  split_ifs <;> ring

@[simp] lemma coeff_X10_five (n : ℕ) :
    coeff n (X ^ 10 * 5 : ℤ⟦X⟧) = if n = 10 then 5 else 0 := by
  have h5 : (5 : ℤ⟦X⟧) = C (5 : ℤ) := by
    simpa [PowerSeries.algebraMap_eq] using
      (PowerSeries.C_eq_algebraMap (R := ℤ) (r := (5 : ℤ))).symm
  rw [h5, coeff_mul_C, coeff_X_pow]
  split_ifs <;> norm_num

@[simp] lemma coeff_X12_three (n : ℕ) :
    coeff n (X ^ 12 * 3 : ℤ⟦X⟧) = if n = 12 then 3 else 0 := by
  have h3 : (3 : ℤ⟦X⟧) = C (3 : ℤ) := by
    simpa [PowerSeries.algebraMap_eq] using
      (PowerSeries.C_eq_algebraMap (R := ℤ) (r := (3 : ℤ))).symm
  rw [h3, coeff_mul_C, coeff_X_pow]
  split_ifs <;> norm_num

lemma coeff_D (n : ℕ) (hn : 13 ≤ n) :
    coeff n (PowerSeries.mk (fun n => (a n : ℤ)) *
      ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2)) =
    -a n + 3 * a (n - 2) - 3 * a (n - 4) + a (n - 5) + a (n - 6) -
      2 * a (n - 7) + a (n - 9) := by
  rw [show ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2 :
      ℤ⟦X⟧) = X ^ 9 - 2 * X ^ 7 + X ^ 6 + X ^ 5 - 3 * X ^ 4 +
        3 * X ^ 2 - 1 by ring]
  ring_nf
  simp only [map_add, map_sub, map_neg, coeff_X2_three, coeff_X4_three,
    coeff_X7_two, coeff_mul_X_pow', coeff_mk]
  have h2 : 2 ≤ n := by omega
  have h4 : 4 ≤ n := by omega
  have h5 : 5 ≤ n := by omega
  have h6 : 6 ≤ n := by omega
  have h7 : 7 ≤ n := by omega
  have h9 : 9 ≤ n := by omega
  simp only [if_pos h2, if_pos h4, if_pos h5, if_pos h6, if_pos h7, if_pos h9]

lemma gfun_small (n : ℕ) (hn : n < 13) :
    coeff n (PowerSeries.mk (fun n => (a n : ℤ)) *
      ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2)) =
    coeff n ((X ^ 10 * (-5 + 3 * X ^ 2) : ℤ⟦X⟧)) := by
  interval_cases n <;> rw [show
    ((X ^ 5 + X ^ 2 - 1) * (X - 1) ^ 2 * (1 + X) ^ 2 : ℤ⟦X⟧) =
      X ^ 9 - 2 * X ^ 7 + X ^ 6 + X ^ 5 - 3 * X ^ 4 + 3 * X ^ 2 - 1 by ring] <;>
    ring_nf <;>
    norm_num [map_add, map_sub, coeff_X2_three, coeff_X4_three,
      coeff_X7_two, coeff_mul_X_pow', coeff_C_mul_X_pow, coeff_X_pow,
      a, e, b, PowerSeries.C_eq_algebraMap]

lemma rhs_zero (n : ℕ) (hn : 13 ≤ n) :
    coeff n ((X ^ 10 * (-5 + 3 * X ^ 2) : ℤ⟦X⟧)) = 0 := by
  rw [show (X ^ 10 * (-5 + 3 * X ^ 2) : ℤ⟦X⟧) =
    -(X ^ 10 * 5) + X ^ 12 * 3 by ring]
  simp
  omega

end OMA.A007392Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a007392.main := by
  constructor
  · intro n hn
    exact OMA.A007392Proof.rec n hn
  · ext n
    by_cases hn : 13 ≤ n
    · rw [OMA.A007392Proof.coeff_D n hn]
      rw [OMA.A007392Proof.rec n hn]
      rw [OMA.A007392Proof.rhs_zero n hn]
      ring
    · exact OMA.A007392Proof.gfun_small n (by omega)
