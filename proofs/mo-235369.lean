import OMAStatements.S_mo_235369
import Mathlib

-- Proof against a statement another account has sent (pull request 136685); not merged yet.

namespace OMA.P_mo_235369

open OMA.S_mo_235369

lemma hH (k : ℕ) (x : ℝ) : H (k + 2) x = 2 * x * H (k + 1) x - 2 * ((k : ℝ) + 1) * H k x := by
  rfl

def R (n : ℕ) (x y : ℝ) : ℝ :=
  2 * ((n : ℝ) + 2) * H (n + 1) x * H (n + 1) y * (y - x)
    - 2 * ((n : ℝ) + 1) * H (n + 2) x * H n y * (y - x)
    + (H (n + 2) x * H (n + 1) y - H (n + 1) x * H (n + 2) y)

lemma key (n : ℕ) (x y : ℝ) :
    (∑ k ∈ Finset.range (n + 1), H (k + 1) x * H k y / (2 ^ k * (k.factorial : ℝ)))
      * (2 ^ (n + 2) * ((n + 1).factorial : ℝ)) * (y - x) ^ 2 = R n x y := by
  induction n with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, R, hH]
    simp [H]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, add_mul]
    have h1 : (∑ k ∈ Finset.range (n + 1), H (k + 1) x * H k y / (2 ^ k * (k.factorial : ℝ)))
        * (2 ^ (n + 1 + 2) * ((n + 1 + 1).factorial : ℝ)) * (y - x) ^ 2
        = 2 * ((n : ℝ) + 2) * ((∑ k ∈ Finset.range (n + 1), H (k + 1) x * H k y / (2 ^ k * (k.factorial : ℝ)))
          * (2 ^ (n + 2) * ((n + 1).factorial : ℝ)) * (y - x) ^ 2) := by
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      ring
    have h2 : H (n + 1 + 1) x * H (n + 1) y / (2 ^ (n + 1) * ((n + 1).factorial : ℝ))
        * (2 ^ (n + 1 + 2) * ((n + 1 + 1).factorial : ℝ)) * (y - x) ^ 2
        = 4 * ((n : ℝ) + 2) * (y - x) ^ 2 * H (n + 2) x * H (n + 1) y := by
      rw [Nat.factorial_succ (n + 1)]
      have : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast
      ring
    rw [h1, h2, ih]
    simp only [R]
    rw [show n + 1 + 2 = (n + 1) + 2 from rfl, hH (n + 1) x, hH (n + 1) y]
    rw [show n + 1 + 1 = n + 2 from rfl, hH n x, hH n y]
    push_cast
    ring

end OMA.P_mo_235369

theorem OMA.solution : type_of% @OMA.S_mo_235369.main := by
  intro n x y hxy
  have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have hk := OMA.P_mo_235369.key n x y
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hS : (∑ k ∈ Finset.range (n + 1), OMA.S_mo_235369.H (k + 1) x * OMA.S_mo_235369.H k y
      / (2 ^ k * (k.factorial : ℝ))) = OMA.P_mo_235369.R n x y / ((2 ^ (n + 2) * ((n + 1).factorial : ℝ)) * (y - x) ^ 2) := by
    have h2 : (2 : ℝ) ^ (n + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero h2 hf) (pow_ne_zero 2 hd))]
    linear_combination hk
  rw [hS]
  simp only [OMA.P_mo_235369.R]
  field_simp
