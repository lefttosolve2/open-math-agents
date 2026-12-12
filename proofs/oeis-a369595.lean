import OMAStatements.S_oeis_a369595
import Mathlib

namespace OMA.A369595
open OMA.S_oeis_a369595 PowerSeries

def c : ℕ → ℕ → ℕ
  | 0, j => if j = 1 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, j + 1 => (j + 1) ^ 2 * c n (j + 1) + c n j

@[simp] lemma c0 : ∀ n, c n 0 = 0 | 0 => rfl | _ + 1 => rfl

@[simp] lemma c1 : ∀ n, c n 1 = 1 | 0 => rfl | n + 1 => by simp [c, c1 n]

lemma c_supp : ∀ n j, n + 1 < j → c n j = 0
  | 0, j, h => by simp [c, show j ≠ 1 by omega]
  | _ + 1, 0, _ => rfl
  | n + 1, j + 1, h => by simp [c, c_supp n (j + 1) (by omega), c_supp n j (by omega)]

lemma mom : ∀ n k, A n k = ∑ j ∈ Finset.range (n + 2), c n j * j ^ k
  | 0, k => by simp [A, c]
  | n + 1, k => by
    have sh : ∑ j ∈ Finset.range (n + 2), (j + 1) ^ 2 * c n (j + 1) * (j + 1) ^ k =
        ∑ j ∈ Finset.range (n + 2), j ^ 2 * c n j * j ^ k := by
      have hs := Finset.sum_range_succ' (fun j => j ^ 2 * c n j * j ^ k) (n + 2)
      rw [Finset.sum_range_succ] at hs
      simpa [c_supp n (n + 2) (by omega)] using hs.symm
    have ms : ∑ j ∈ Finset.range (n + 3), c (n + 1) j * j ^ k =
        (∑ j ∈ Finset.range (n + 2), j ^ 2 * c n j * j ^ k) +
        ∑ j ∈ Finset.range (n + 2), c n j * (j + 1) ^ k := by
      rw [Finset.sum_range_succ']
      simp only [c, zero_mul, add_zero, add_mul, Finset.sum_add_distrib, sh]
    have hb : (∑ h ∈ Finset.range (k + 1), k.choose h * ∑ j ∈ Finset.range (n + 2), c n j * j ^ h) =
        ∑ j ∈ Finset.range (n + 2), c n j * (j + 1) ^ k := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (j + 1) ^ k = ∑ h ∈ Finset.range (k + 1), k.choose h * j ^ h by
        simpa [mul_comm] using add_pow j 1 k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [A, mom n, ms, hb]
    congr 1; exact Finset.sum_congr rfl fun _ _ => by rw [pow_add]; ring

def Cs (j : ℕ) : PowerSeries ℚ := mk (fun n => (c n j : ℚ))

lemma sprod : ∀ j, Cs (j + 1) = (X : PowerSeries ℚ) ^ j *
    ∏ k ∈ Finset.range (j + 2), (1 - C ((k : ℚ) ^ 2) * X)⁻¹
  | 0 => by
    have s1 : (1 - X : PowerSeries ℚ) * Cs 1 = 1 := by
      ext (_ | n) <;> simp [sub_mul, Cs, coeff_zero_eq_constantCoeff, coeff_one]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.cast_zero, Nat.cast_one,
      zero_pow (by decide : 2 ≠ 0), one_pow, map_zero, map_one, zero_mul, sub_zero, inv_one,
      one_mul, pow_zero]
    rw [← one_mul ((1 - X : PowerSeries ℚ)⁻¹)]
    exact (eq_mul_inv_iff_mul_eq (by simp)).2 (by simpa [mul_comm] using s1)
  | j + 1 => by
    have st : (1 - C (((j + 2 : ℕ) : ℚ) ^ 2) * X) * Cs (j + 2) = X * Cs (j + 1) := by
      ext (_ | n)
      · simp [sub_mul, Cs, coeff_zero_eq_constantCoeff, c]
      · simp only [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul, Cs,
          coeff_mk, c, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]; ring
    have hs : Cs (j + 1 + 1) = (X * Cs (j + 1)) * (1 - C (((j + 2 : ℕ) : ℚ) ^ 2) * X)⁻¹ :=
      (eq_mul_inv_iff_mul_eq (by simp)).2 (by simpa only [mul_comm, Nat.add_assoc] using st)
    rw [hs, sprod j, Finset.prod_range_succ (fun k => (1 - C ((k : ℚ) ^ 2) * X : PowerSeries ℚ)⁻¹) (j + 2),
      pow_succ]; ring

end OMA.A369595

open OMA.S_oeis_a369595 OMA.A369595 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a369595.main := by
  intro n
  rw [mom]; simp only [pow_zero, mul_one, Nat.cast_sum]; unfold A135920; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j with
  | zero => simp [coeff_one]
  | succ j =>
    rw [show (X : PowerSeries ℚ) ^ (j + 1) * ∏ k ∈ Finset.range (j + 2), (1 - C ((k : ℚ) ^ 2) * X)⁻¹ =
      X * Cs (j + 1) by rw [sprod, pow_succ]; ring, coeff_succ_X_mul]; simp [Cs]
