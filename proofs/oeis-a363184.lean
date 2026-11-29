import OMAStatements.S_oeis_a363184
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-!
Proof of OEIS A363184 congruence modulo 4.

We reduce the defining formal power series identity modulo 16 using
PowerSeries.map (Int.castRingHom (ZMod 16)). Since 4^2 = 0 in ZMod 16,
both (X^(2n-1) + 4*A)^(n+1) and (1 + 4*X^(2n+3)*A)^(-n) truncate at the
linear term in 4*A, and the 0-th order terms cancel pairwise. Dividing
the resulting congruence modulo 16 by 4 yields a telescoping identity in
(ZMod 4)[[X]] saying (1 + 2*S) * A = 1, where S is the indicator series of
{2*k^2 : k > 0}. Since (1 + 2*S)^2 = 1 in (ZMod 4)[[X]], we obtain
A = 1 + 2*S in (ZMod 4)[[X]], which directly gives the desired mod 4
values of the coefficients of A.
-/

namespace OMA.P_oeis_a363184

open PowerSeries

private lemma zmod16_four_mul_four : (4 : PowerSeries (ZMod 16)) * 4 = 0 := by
  rw [← map_ofNat PowerSeries.C 4, ← map_mul, show (4 : ZMod 16) * 4 = 0 by decide, map_zero]

private lemma zmod4_two_mul_two : (2 : PowerSeries (ZMod 4)) * 2 = 0 := by
  rw [← map_ofNat PowerSeries.C 2, ← map_mul, show (2 : ZMod 4) * 2 = 0 by decide, map_zero]

private lemma add_four_mul_pow (Q P : PowerSeries (ZMod 16)) :
    ∀ m : ℕ, (Q + 4 * P) ^ (m + 1) = Q ^ (m + 1) + 4 * ((m + 1 : ℕ) : PowerSeries (ZMod 16)) * Q ^ m * P
  | 0 => by simp [mul_comm]
  | m + 1 => by
    rw [pow_succ, add_four_mul_pow Q P m]
    have h16 : (4 : PowerSeries (ZMod 16)) * 4 = 0 := zmod16_four_mul_four
    push_cast
    linear_combination (((m : PowerSeries (ZMod 16)) + 1) * Q ^ m * P ^ 2) * h16

private lemma one_sub_four_mul_pow (Z : PowerSeries (ZMod 16)) :
    ∀ n : ℕ, (1 - 4 * Z) ^ n = 1 - 4 * (n : PowerSeries (ZMod 16)) * Z
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, one_sub_four_mul_pow Z n]
    have h16 : (4 : PowerSeries (ZMod 16)) * 4 = 0 := zmod16_four_mul_four
    push_cast
    linear_combination ((n : PowerSeries (ZMod 16)) * Z ^ 2) * h16

private lemma map16_term (A : PowerSeries ℤ) (n : ℕ) (hn : 1 ≤ n) :
    let F16 := PowerSeries.map (Int.castRingHom (ZMod 16))
    F16 ((-X) ^ n * (4 * A + X ^ (2 * n - 1)) ^ (n + 1) +
         (-1 : PowerSeries ℤ) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) *
           (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A)) ^ n) =
    F16 (4 * ((-1 : PowerSeries ℤ) ^ n * ((n + 1 : ℕ) : PowerSeries ℤ) * X ^ (2 * n ^ 2) * A +
              (-1 : PowerSeries ℤ) ^ n * (n : PowerSeries ℤ) * X ^ (2 * (n + 1) ^ 2) * A)) := by
  intro F16
  set A16 : PowerSeries (ZMod 16) := F16 A
  have hF16X : F16 X = X := PowerSeries.map_X _
  have hU_unit : IsUnit (1 + 4 * X ^ (2 * n + 3) * A) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [PowerSeries.constantCoeff_X]
  have hU_inv : (1 + 4 * X ^ (2 * n + 3) * A) * Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A) = 1 :=
    Ring.mul_inverse_cancel _ hU_unit
  have hF16_inv :
      F16 (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A)) = 1 - 4 * X ^ (2 * n + 3) * A16 := by
    have h1 := congrArg F16 hU_inv
    simp only [map_mul, map_add, map_one, map_ofNat, map_pow, hF16X] at h1
    have h2 : (1 - 4 * X ^ (2 * n + 3) * A16) * (1 + 4 * X ^ (2 * n + 3) * A16) = 1 := by
      have h16 := zmod16_four_mul_four
      linear_combination -((X ^ (2 * n + 3) * A16) ^ 2) * h16
    calc
      F16 (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A))
          = 1 * F16 (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A)) := (one_mul _).symm
      _ = ((1 - 4 * X ^ (2 * n + 3) * A16) * (1 + 4 * X ^ (2 * n + 3) * A16)) *
            F16 (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A)) := by rw [h2]
      _ = (1 - 4 * X ^ (2 * n + 3) * A16) *
            ((1 + 4 * X ^ (2 * n + 3) * A16) * F16 (Ring.inverse (1 + 4 * X ^ (2 * n + 3) * A))) := by
            rw [mul_assoc]
      _ = 1 - 4 * X ^ (2 * n + 3) * A16 := by rw [h1, mul_one]
  have hexp1 : n + (2 * n - 1) * (n + 1) = 2 * n ^ 2 + 2 * n - 1 := by
    have h1 : 1 ≤ 2 * n := by omega
    have h2 : 1 ≤ 2 * n ^ 2 + 2 * n := by nlinarith
    zify [h1, h2]
    ring
  have hexp2 : n + (2 * n - 1) * n = 2 * n ^ 2 := by
    have h1 : 1 ≤ 2 * n := by omega
    zify [h1]
    ring
  have hexp3 : 2 * n ^ 2 + 2 * n - 1 + (2 * n + 3) = 2 * (n + 1) ^ 2 := by
    have h2 : 1 ≤ 2 * n ^ 2 + 2 * n := by nlinarith
    zify [h2]
    ring
  simp only [map_add, map_mul, map_pow, map_neg, map_one, map_ofNat, map_natCast, hF16X]
  rw [hF16_inv]
  have hpart1 :
      (-X : PowerSeries (ZMod 16)) ^ n * (4 * A16 + X ^ (2 * n - 1)) ^ (n + 1) =
      (-1 : PowerSeries (ZMod 16)) ^ n * X ^ (2 * n ^ 2 + 2 * n - 1) +
      4 * ((-1 : PowerSeries (ZMod 16)) ^ n * ((n + 1 : ℕ) : PowerSeries (ZMod 16)) *
        X ^ (2 * n ^ 2) * A16) := by
    rw [add_comm (4 * A16) (X ^ (2 * n - 1)), add_four_mul_pow (X ^ (2 * n - 1)) A16 n]
    rw [neg_eq_neg_one_mul, mul_pow]
    simp only [← pow_mul]
    rw [mul_add]
    have hx1 : (X : PowerSeries (ZMod 16)) ^ n * X ^ ((2 * n - 1) * (n + 1)) =
        X ^ (2 * n ^ 2 + 2 * n - 1) := by rw [← pow_add, hexp1]
    have hx2 : (X : PowerSeries (ZMod 16)) ^ n * X ^ ((2 * n - 1) * n) =
        X ^ (2 * n ^ 2) := by rw [← pow_add, hexp2]
    calc
      (-1 : PowerSeries (ZMod 16)) ^ n * X ^ n * X ^ ((2 * n - 1) * (n + 1)) +
        (-1 : PowerSeries (ZMod 16)) ^ n * X ^ n *
          (4 * ((n + 1 : ℕ) : PowerSeries (ZMod 16)) * X ^ ((2 * n - 1) * n) * A16)
          = (-1 : PowerSeries (ZMod 16)) ^ n * (X ^ n * X ^ ((2 * n - 1) * (n + 1))) +
            4 * ((-1 : PowerSeries (ZMod 16)) ^ n * ((n + 1 : ℕ) : PowerSeries (ZMod 16)) *
              (X ^ n * X ^ ((2 * n - 1) * n)) * A16) := by ring
      _ = (-1 : PowerSeries (ZMod 16)) ^ n * X ^ (2 * n ^ 2 + 2 * n - 1) +
          4 * ((-1 : PowerSeries (ZMod 16)) ^ n * ((n + 1 : ℕ) : PowerSeries (ZMod 16)) *
            X ^ (2 * n ^ 2) * A16) := by rw [hx1, hx2]
  have hpart2 :
      (-1 : PowerSeries (ZMod 16)) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) *
        (1 - 4 * X ^ (2 * n + 3) * A16) ^ n =
      (-1 : PowerSeries (ZMod 16)) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) +
      4 * ((-1 : PowerSeries (ZMod 16)) ^ n * (n : PowerSeries (ZMod 16)) *
        X ^ (2 * (n + 1) ^ 2) * A16) := by
    have hpow : (1 - 4 * X ^ (2 * n + 3) * A16) ^ n =
        1 - 4 * (n : PowerSeries (ZMod 16)) * (X ^ (2 * n + 3) * A16) := by
      rw [show (1 - 4 * X ^ (2 * n + 3) * A16 : PowerSeries (ZMod 16)) =
          1 - 4 * (X ^ (2 * n + 3) * A16) by ring]
      exact one_sub_four_mul_pow _ n
    rw [hpow]
    have hx3 : (X : PowerSeries (ZMod 16)) ^ (2 * n ^ 2 + 2 * n - 1) * X ^ (2 * n + 3) =
        X ^ (2 * (n + 1) ^ 2) := by rw [← pow_add, hexp3]
    calc
      (-1 : PowerSeries (ZMod 16)) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) *
        (1 - 4 * (n : PowerSeries (ZMod 16)) * (X ^ (2 * n + 3) * A16))
          = (-1 : PowerSeries (ZMod 16)) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) +
            4 * ((-1 : PowerSeries (ZMod 16)) ^ n * (n : PowerSeries (ZMod 16)) *
              (X ^ (2 * n ^ 2 + 2 * n - 1) * X ^ (2 * n + 3)) * A16) := by
            rw [pow_succ]
            ring
      _ = (-1 : PowerSeries (ZMod 16)) ^ (n + 1) * X ^ (2 * n ^ 2 + 2 * n - 1) +
          4 * ((-1 : PowerSeries (ZMod 16)) ^ n * (n : PowerSeries (ZMod 16)) *
            X ^ (2 * (n + 1) ^ 2) * A16) := by rw [hx3]
  rw [hpart1, hpart2]
  rw [pow_succ (-1 : PowerSeries (ZMod 16)) n]
  ring

private lemma zmod4_neg_one_pow_mul_two : ∀ k : ℕ, (-1 : ZMod 4) ^ k * 2 = 2
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, mul_assoc, show (-1 : ZMod 4) * 2 = 2 by decide]
    exact zmod4_neg_one_pow_mul_two k

private lemma zmod4_coeff_combine (m : ℕ) (hm : 1 ≤ m) :
    (-1 : ZMod 4) ^ m * ((m + 1 : ℕ) : ZMod 4) +
    (-1 : ZMod 4) ^ (m - 1) * ((m - 1 : ℕ) : ZMod 4) = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simp only [Nat.succ_sub_one, Nat.cast_succ]
  rw [pow_succ]
  have h : (-1 : ZMod 4) ^ k * (-1) * ((k : ZMod 4) + 1 + 1) + (-1) ^ k * (k : ZMod 4) =
      (-1 : ZMod 4) ^ k * (-2) := by ring
  rw [h, show (-2 : ZMod 4) = 2 by decide]
  exact zmod4_neg_one_pow_mul_two k

private noncomputable def S4 : PowerSeries (ZMod 4) := by
  classical
  exact PowerSeries.mk fun i => if ∃ k : ℕ, 0 < k ∧ 2 * k ^ 2 = i then 1 else 0

private lemma coeff_S_mul (A4 : PowerSeries (ZMod 4)) (r : ℕ) (hr : 0 < r) :
    PowerSeries.coeff r (S4 * A4) =
      ∑ m ∈ Finset.Icc 1 r, PowerSeries.coeff r (X ^ (2 * m ^ 2) * A4) := by
  classical
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => PowerSeries.coeff x S4 * PowerSeries.coeff y A4) r]
  have hS : ∀ i, PowerSeries.coeff i S4 = if ∃ k : ℕ, 0 < k ∧ 2 * k ^ 2 = i then 1 else 0 := by
    intro i; simp [S4]
  have hX : ∀ m, PowerSeries.coeff r (X ^ (2 * m ^ 2) * A4) =
      if 2 * m ^ 2 ≤ r then PowerSeries.coeff (r - 2 * m ^ 2) A4 else 0 := by
    intro m
    rw [PowerSeries.coeff_X_pow_mul']
  simp_rw [hS, hX, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter (p := fun i => ∃ k : ℕ, 0 < k ∧ 2 * k ^ 2 = i)]
  rw [← Finset.sum_filter (p := fun m => 2 * m ^ 2 ≤ r)]
  symm
  refine Finset.sum_bij (fun m _ => 2 * m ^ 2) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    exact ⟨by omega, m, by omega, rfl⟩
  · intro m1 _ m2 _ h
    have hsq : m1 ^ 2 = m2 ^ 2 := by omega
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rcases hi.2 with ⟨k, hk0, rfl⟩
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hk0, by nlinarith⟩, by omega⟩
  · intro m _
    rfl

private lemma zmod4_intCast_mod_four (z : ℤ) (c : ℕ) (hc : c < 4)
    (h : (z : ZMod 4) = (c : ZMod 4)) : z % 4 = (c : ℤ) := by
  have hdvd : ((4 : ℕ) : ℤ) ∣ z - c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr h
  rcases hdvd with ⟨q, hq⟩
  have hz : z = (c : ℤ) + 4 * q := by norm_num at hq; linarith
  rw [hz, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

end OMA.P_oeis_a363184

theorem OMA.solution : type_of% @OMA.S_oeis_a363184.main := by
  intro A hA0 hrec
  set f4 : ℤ →+* ZMod 4 := Int.castRingHom (ZMod 4)
  set F4 : PowerSeries ℤ →+* PowerSeries (ZMod 4) := PowerSeries.map f4
  set A4 : PowerSeries (ZMod 4) := F4 A
  set S : PowerSeries (ZMod 4) := OMA.P_oeis_a363184.S4
  have h12S : (1 + 2 * S) * A4 = 1 := by
    ext r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_add, map_one, map_ofNat]
      have hS0 : PowerSeries.constantCoeff S = 0 := by
        classical
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp only [S, OMA.P_oeis_a363184.S4, PowerSeries.coeff_mk]
        split_ifs with h
        · rcases h with ⟨k, hk0, hk⟩; nlinarith
        · rfl
      have hA40 : PowerSeries.constantCoeff A4 = 1 := by
        change f4 (PowerSeries.constantCoeff A) = 1
        rw [hA0]; simp [f4]
      rw [hS0, hA40]; ring
    · have hrec_r := hrec r
      rw [if_neg (by omega : r ≠ 0)] at hrec_r
      let B : ℕ → PowerSeries ℤ := fun n =>
        (-1 : PowerSeries ℤ) ^ n * ((n + 1 : ℕ) : PowerSeries ℤ) * PowerSeries.X ^ (2 * n ^ 2) * A +
        (-1 : PowerSeries ℤ) ^ n * (n : PowerSeries ℤ) * PowerSeries.X ^ (2 * (n + 1) ^ 2) * A
      have hmod16 :
          ((4 * (PowerSeries.coeff r A + ∑ n ∈ Finset.Icc 1 r, PowerSeries.coeff r (B n)) : ℤ) :
            ZMod 16) = 0 := by
        have hcast := congrArg (Int.castRingHom (ZMod 16)) hrec_r
        rw [map_zero, map_add, map_mul, map_ofNat, map_sum] at hcast
        have hsum :
            ∑ n ∈ Finset.Icc 1 r,
              (Int.castRingHom (ZMod 16))
                (PowerSeries.coeff r
                  ((-PowerSeries.X) ^ n * (4 * A + PowerSeries.X ^ (2 * n - 1)) ^ (n + 1) +
                   (-1 : PowerSeries ℤ) ^ (n + 1) * PowerSeries.X ^ (2 * n ^ 2 + 2 * n - 1) *
                     (Ring.inverse (1 + 4 * PowerSeries.X ^ (2 * n + 3) * A)) ^ n)) =
            ∑ n ∈ Finset.Icc 1 r,
              4 * (Int.castRingHom (ZMod 16)) (PowerSeries.coeff r (B n)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hm := congrArg (PowerSeries.coeff r) (OMA.P_oeis_a363184.map16_term A n hn1)
          rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hm
          rw [show (4 : PowerSeries ℤ) * B n = PowerSeries.C 4 * B n by rw [map_ofNat],
            PowerSeries.coeff_C_mul, map_mul, map_ofNat] at hm
          exact hm
        rw [hsum] at hcast
        push_cast
        rw [mul_add, Finset.mul_sum]
        simpa [Int.castRingHom] using hcast.symm
      have hdvd16 : (16 : ℤ) ∣ 4 * (PowerSeries.coeff r A + ∑ n ∈ Finset.Icc 1 r, PowerSeries.coeff r (B n)) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod16
      have hdvd4 : (4 : ℤ) ∣ PowerSeries.coeff r A + ∑ n ∈ Finset.Icc 1 r, PowerSeries.coeff r (B n) := by
        rcases hdvd16 with ⟨k, hk⟩
        exact ⟨k, by linarith⟩
      have hmod4 :
          PowerSeries.coeff r A4 +
            ∑ n ∈ Finset.Icc 1 r, PowerSeries.coeff r (F4 (B n)) = 0 := by
        have h0 : ((PowerSeries.coeff r A + ∑ n ∈ Finset.Icc 1 r, PowerSeries.coeff r (B n) : ℤ) : ZMod 4) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd4
        simpa [A4, F4, f4, PowerSeries.coeff_map] using h0
      have hF4X : F4 PowerSeries.X = PowerSeries.X := PowerSeries.map_X _
      have hB_expand : ∀ n : ℕ,
          PowerSeries.coeff r (F4 (B n)) =
          (-1 : ZMod 4) ^ n * ((n + 1 : ℕ) : ZMod 4) *
            PowerSeries.coeff r (PowerSeries.X ^ (2 * n ^ 2) * A4) +
          (-1 : ZMod 4) ^ n * (n : ZMod 4) *
            PowerSeries.coeff r (PowerSeries.X ^ (2 * (n + 1) ^ 2) * A4) := by
        intro n
        simp only [B, map_add, map_mul, map_pow, map_neg, map_one, map_natCast, hF4X, A4]
        have hmul1 :
            ((-1 : PowerSeries (ZMod 4)) ^ n * ((n + 1 : ℕ) : PowerSeries (ZMod 4)) *
              PowerSeries.X ^ (2 * n ^ 2) * A4) =
            PowerSeries.C ((-1 : ZMod 4) ^ n * ((n + 1 : ℕ) : ZMod 4)) *
              (PowerSeries.X ^ (2 * n ^ 2) * A4) := by
          simp [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
        have hmul2 :
            ((-1 : PowerSeries (ZMod 4)) ^ n * (n : PowerSeries (ZMod 4)) *
              PowerSeries.X ^ (2 * (n + 1) ^ 2) * A4) =
            PowerSeries.C ((-1 : ZMod 4) ^ n * (n : ZMod 4)) *
              (PowerSeries.X ^ (2 * (n + 1) ^ 2) * A4) := by
          simp [map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]
        rw [hmul1, hmul2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      simp_rw [hB_expand] at hmod4
      rw [Finset.sum_add_distrib] at hmod4
      have hshift :
          ∑ n ∈ Finset.Icc 1 r,
            (-1 : ZMod 4) ^ n * (n : ZMod 4) *
              PowerSeries.coeff r (PowerSeries.X ^ (2 * (n + 1) ^ 2) * A4) =
          ∑ m ∈ Finset.Icc 1 r,
            (-1 : ZMod 4) ^ (m - 1) * ((m - 1 : ℕ) : ZMod 4) *
              PowerSeries.coeff r (PowerSeries.X ^ (2 * m ^ 2) * A4) := by
        have hlast :
            PowerSeries.coeff r (PowerSeries.X ^ (2 * (r + 1) ^ 2) * A4) = 0 := by
          rw [PowerSeries.coeff_X_pow_mul']
          rw [if_neg (by nlinarith : ¬ 2 * (r + 1) ^ 2 ≤ r)]
        have h1 :
            ∑ n ∈ Finset.Icc 1 r,
              (-1 : ZMod 4) ^ n * (n : ZMod 4) *
                PowerSeries.coeff r (PowerSeries.X ^ (2 * (n + 1) ^ 2) * A4) =
            ∑ n ∈ Finset.range r,
              (-1 : ZMod 4) ^ n * (n : ZMod 4) *
                PowerSeries.coeff r (PowerSeries.X ^ (2 * (n + 1) ^ 2) * A4) := by
          have hIcc : Finset.Icc 1 r = insert r (Finset.Icc 1 (r - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : r ∉ Finset.Icc 1 (r - 1) := by
            simp only [Finset.mem_Icc]; omega
          have hrange : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          have hnotmem0 : (0 : ℕ) ∉ Finset.Icc 1 (r - 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnotmem, hlast, mul_zero, zero_add]
          rw [hrange, Finset.sum_insert hnotmem0]
          simp
        rw [h1]
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
        · intro n1 _ n2 _ h; omega
        · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢
          exact ⟨m - 1, by omega, by omega⟩
        · intro n _; simp
      rw [hshift, ← Finset.sum_add_distrib] at hmod4
      have hcomb :
          ∑ m ∈ Finset.Icc 1 r,
            ((-1 : ZMod 4) ^ m * ((m + 1 : ℕ) : ZMod 4) *
              PowerSeries.coeff r (PowerSeries.X ^ (2 * m ^ 2) * A4) +
             (-1 : ZMod 4) ^ (m - 1) * ((m - 1 : ℕ) : ZMod 4) *
              PowerSeries.coeff r (PowerSeries.X ^ (2 * m ^ 2) * A4)) =
          2 * ∑ m ∈ Finset.Icc 1 r,
            PowerSeries.coeff r (PowerSeries.X ^ (2 * m ^ 2) * A4) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [← add_mul, OMA.P_oeis_a363184.zmod4_coeff_combine m (Finset.mem_Icc.mp hm).1]
      rw [hcomb, ← OMA.P_oeis_a363184.coeff_S_mul A4 r hr] at hmod4
      have h1r : PowerSeries.coeff r (1 : PowerSeries (ZMod 4)) = 0 := by
        rw [PowerSeries.coeff_one, if_neg (by omega : r ≠ 0)]
      rw [h1r, add_mul, one_mul, map_add, mul_assoc]
      have h2mul : PowerSeries.coeff r (2 * (S * A4)) = 2 * PowerSeries.coeff r (S * A4) := by
        rw [show (2 : PowerSeries (ZMod 4)) * (S * A4) = PowerSeries.C (2 : ZMod 4) * (S * A4) by
          rw [map_ofNat], PowerSeries.coeff_C_mul]
      rw [h2mul]
      exact hmod4
  have hsq : (1 + 2 * S) * (1 + 2 * S) = 1 := by
    have h4 : (2 : PowerSeries (ZMod 4)) * 2 = 0 := OMA.P_oeis_a363184.zmod4_two_mul_two
    linear_combination (S + S ^ 2) * h4
  have hA4 : A4 = 1 + 2 * S := by
    calc
      A4 = 1 * A4 := (one_mul _).symm
      _ = ((1 + 2 * S) * (1 + 2 * S)) * A4 := by rw [hsq]
      _ = (1 + 2 * S) * ((1 + 2 * S) * A4) := by rw [mul_assoc]
      _ = (1 + 2 * S) * 1 := by rw [h12S]
      _ = 1 + 2 * S := mul_one _
  constructor
  · intro k hk
    have hcoeff : ((PowerSeries.coeff (2 * k ^ 2) A : ℤ) : ZMod 4) = 2 := by
      have h := congrArg (PowerSeries.coeff (2 * k ^ 2)) hA4
      have hne : 2 * k ^ 2 ≠ 0 := by nlinarith
      have h2S : PowerSeries.coeff (2 * k ^ 2) (2 * S) = 2 * PowerSeries.coeff (2 * k ^ 2) S := by
        rw [show (2 : PowerSeries (ZMod 4)) * S = PowerSeries.C (2 : ZMod 4) * S by rw [map_ofNat],
          PowerSeries.coeff_C_mul]
      simp only [A4, F4, f4, PowerSeries.coeff_map, map_add, PowerSeries.coeff_one,
        if_neg hne, zero_add, h2S] at h
      have hSk : PowerSeries.coeff (2 * k ^ 2) S = 1 := by
        classical
        simp only [S, OMA.P_oeis_a363184.S4, PowerSeries.coeff_mk]
        exact if_pos (⟨k, hk, rfl⟩ : ∃ m : ℕ, 0 < m ∧ 2 * m ^ 2 = 2 * k ^ 2)
      rw [hSk, mul_one] at h
      simpa [Int.castRingHom] using h
    exact OMA.P_oeis_a363184.zmod4_intCast_mod_four _ 2 (by omega) hcoeff
  · intro r hr hne
    have hcoeff : ((PowerSeries.coeff r A : ℤ) : ZMod 4) = 0 := by
      have h := congrArg (PowerSeries.coeff r) hA4
      have h2S : PowerSeries.coeff r (2 * S) = 2 * PowerSeries.coeff r S := by
        rw [show (2 : PowerSeries (ZMod 4)) * S = PowerSeries.C (2 : ZMod 4) * S by rw [map_ofNat],
          PowerSeries.coeff_C_mul]
      simp only [A4, F4, f4, PowerSeries.coeff_map, map_add, PowerSeries.coeff_one,
        if_neg (by omega : r ≠ 0), zero_add, h2S] at h
      have hSr : PowerSeries.coeff r S = 0 := by
        classical
        simp only [S, OMA.P_oeis_a363184.S4, PowerSeries.coeff_mk]
        refine if_neg ?_
        rintro ⟨k, _, hk⟩
        exact hne k hk
      rw [hSr, mul_zero] at h
      simpa [Int.castRingHom] using h
    exact OMA.P_oeis_a363184.zmod4_intCast_mod_four _ 0 (by omega) hcoeff
