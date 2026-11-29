import OMAStatements.S_mo_288849
import Mathlib

namespace OMA.P288849

open OMA.S_mo_288849

lemma key (x : ℤ) (n : ℕ) :
    (1 + x ^ 3) ^ n + (1 + x ^ 2 + x ^ 4) ^ n =
      (1 - x + x ^ 2) ^ n * ((1 + x) ^ n + (1 + x + x ^ 2) ^ n) := by
  have h1 : 1 + x ^ 3 = (1 + x) * (1 - x + x ^ 2) := by ring
  have h2 : 1 + x ^ 2 + x ^ 4 = (1 + x + x ^ 2) * (1 - x + x ^ 2) := by ring
  rw [h1, h2, mul_pow, mul_pow]; ring

end OMA.P288849

open OMA.S_mo_288849 in
theorem OMA.solution : type_of% @OMA.S_mo_288849.main := by
  intro x m n
  rw [OMA.P288849.key, OMA.P288849.key, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n m]
  ring
