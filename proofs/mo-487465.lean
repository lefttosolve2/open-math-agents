import OMAStatements.S_mo_487465
import Mathlib
open OMA.S_mo_487465
open Polynomial
namespace OMAAux_S_mo_487465
open Polynomial
theorem main_aux :
    ∀ (R : Type) [CommRing R] (y₁ y₂ : R) (d : ℕ), Odd d →
      (X + C y₂ ∣ P 0 d y₁ y₂) ∧ (X + C y₁ ∣ P d 0 y₁ y₂)  := by
  intro R _ y₁ y₂ d hd
  have key : ∀ y : R, ∑ i ∈ Finset.range (d + 1),
      ((d.choose i * d.choose i : ℕ) : R) * y ^ (d - i) * (-y) ^ i = 0 := by
    intro y
    refine Finset.sum_involution (fun i _ => d - i) ?_ ?_ ?_ ?_
    · intro i hi
      have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.choose_symm hi', Nat.sub_sub_self hi', neg_pow y i, neg_pow y (d - i)]
      have hs : (-1 : R) ^ (d - i) = -(-1) ^ i := by
        have h1 : (-1 : R) ^ (d - i) * (-1) ^ i = -1 := by
          rw [← pow_add, Nat.sub_add_cancel hi', hd.neg_one_pow]
        have h2 : (-1 : R) ^ i * (-1) ^ i = 1 := by
          rw [← mul_pow]; simp
        linear_combination (-1 : R) ^ i * h1 - (-1 : R) ^ (d - i) * h2
      rw [hs]
      ring
    · intro i hi _
      obtain ⟨k, hk⟩ := hd
      omega
    · intro i hi
      exact Finset.mem_range.mpr (by omega)
    · intro i hi
      have := Finset.mem_range.mp hi
      omega
  have hdvd : ∀ (y : R) (p : R[X]), p.eval (-y) = 0 → X + C y ∣ p := by
    intro y p hp
    have := dvd_iff_isRoot.mpr (show p.IsRoot (-y) from hp)
    rwa [map_neg, sub_neg_eq_add] at this
  constructor
  · apply hdvd
    unfold P
    rw [Finset.sum_range_one]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, zero_add, Nat.choose_self,
      Nat.sub_self, pow_zero, mul_one, Nat.zero_sub]
    exact key y₂
  · apply hdvd
    unfold P
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_range_one _)]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, add_zero,
      Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
    exact key y₁
end OMAAux_S_mo_487465

theorem OMA.solution : type_of% @OMA.S_mo_487465.main := by exact @OMAAux_S_mo_487465.main_aux
