import OMAStatements.S_mo_213076
import Mathlib

open Polynomial

namespace P213076

theorem even_odd (f : ℕ → ℂ[X]) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem key (k : ℕ) : (1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k =
    ∑ i ∈ Finset.range (k + 1), C (2 * ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ))) * X ^ (2 * i) := by
  have h1 : (1 + C Complex.I * X) ^ k =
      ∑ j ∈ Finset.range (k + 1), C (Complex.I ^ j * (k.choose j : ℂ)) * X ^ j := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow, one_pow, mul_one, ← C_pow, map_mul, map_natCast]
    ring
  have h2 : (1 - C Complex.I * X) ^ k =
      ∑ j ∈ Finset.range (k + 1), C ((-Complex.I) ^ j * (k.choose j : ℂ)) * X ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(C Complex.I * X) = C (-Complex.I) * X by simp]
    simp only [mul_pow, one_pow, mul_one, ← C_pow, map_mul, map_natCast]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hext : ∀ g : ℕ → ℂ[X], (∀ j, k < j → g j = 0) →
      ∑ j ∈ Finset.range (k + 1), g j = ∑ j ∈ Finset.range (2 * (k + 1)), g j := by
    intro g hz
    rw [show 2 * (k + 1) = (k + 1) + (k + 1) by ring, Finset.sum_range_add g (k + 1) (k + 1)]
    have h0 : ∑ j ∈ Finset.range (k + 1), g (k + 1 + j) = 0 :=
      Finset.sum_eq_zero (fun j _ => hz _ (by omega))
    rw [h0, add_zero]
  rw [hext _ (fun j hj => by simp [Nat.choose_eq_zero_of_lt hj]), even_odd]
  apply Finset.sum_congr rfl
  intro i _
  have e1 : (-Complex.I) ^ (2 * i) = (-1 : ℂ) ^ i := by
    rw [pow_mul, neg_sq, Complex.I_sq]
  have e2 : Complex.I ^ (2 * i) = (-1 : ℂ) ^ i := by
    rw [pow_mul, Complex.I_sq]
  have e3 : (-Complex.I) ^ (2 * i + 1) = -(Complex.I ^ (2 * i + 1)) := by
    rw [Odd.neg_pow ⟨i, rfl⟩]
  rw [e1, e2, e3]
  simp only [neg_mul, map_neg, map_mul, map_ofNat]
  ring

end P213076

theorem OMA.solution : type_of% @OMA.S_mo_213076.main := by
  intro k n hkn
  have hR : (1 + X : ℂ[X]) ^ (n - k) =
      ∑ r ∈ Finset.range (n - k + 1), C (((n - k).choose r : ℂ)) * X ^ r := by
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl
    intro r _
    simp only [one_pow, mul_one, map_natCast]
    ring
  rw [hR, mul_assoc, P213076.key, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have half : C (1 / 2 : ℂ) * C (2 * ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ))) =
      C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)) := by
    rw [← C_mul]; congr 1; ring
  rw [show C (1 / 2 : ℂ) * (C (2 * ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ))) * X ^ (2 * i) *
      (C (((n - k).choose r : ℂ)) * X ^ r)) =
      (C (1 / 2 : ℂ) * C (2 * ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ)))) * X ^ (2 * i) *
      (C (((n - k).choose r : ℂ)) * X ^ r) by ring, half]
  simp only [map_mul]
  ring
