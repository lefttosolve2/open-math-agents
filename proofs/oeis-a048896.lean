import OMAStatements.S_oeis_a048896
import Mathlib

/-!
Disproof for OEIS A048896. The third observation of the entry (Spezia's numerator formula)
fails already at n = 1: the sum is 1^2/(2!*4!) + 2^2/(1!*5!) = 1/48 + 1/30 = 13/240, whose
numerator is 13, while a(1) = 2^(A000120(2) - 1) = 1. (The formula as printed matches
a(n-1) when n + 2 is replaced by n + 1; as printed it is false.)
-/

namespace OMA.A048896Disproof

open OMA.S_oeis_a048896

theorem sum_one : (∑ k ∈ Finset.Icc (1 : ℕ) (1 + 1),
    ((k : ℚ) ^ 2 / ((Nat.factorial (1 + 2 - k) : ℚ) * (Nat.factorial (1 + 2 + k) : ℚ)))) =
      13 / 240 := by
  rw [show Finset.Icc (1 : ℕ) (1 + 1) = {1, 2} from by decide, Finset.sum_pair (by norm_num)]
  norm_num [Nat.factorial]

theorem num_13 : ((13 : ℚ) / 240).num = 13 := by decide +kernel

theorem a_one : a 1 = 1 := by decide

end OMA.A048896Disproof

open OMA.A048896Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a048896.main) := by
  intro h
  have h1 := h.2.2 1
  rw [sum_one, num_13, a_one] at h1
  norm_num at h1
