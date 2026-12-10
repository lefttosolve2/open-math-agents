import OMAStatements.S_mo_236806
import Mathlib

namespace OMA236806

theorem icc_range {K : Type*} [Field K] (N : ℕ) (z : K) :
    ∏ t ∈ Finset.Icc 1 N, (2 - z ^ t) = ∏ j ∈ Finset.range (1 + N), (2 - z ^ j) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, show 1 + (n + 1) = (1 + n) + 1 by omega,
      Finset.prod_range_succ, show 1 + n = n + 1 by omega]

theorem key {K : Type*} [Field K] [CharZero K] (N : ℕ) (z : K) :
    ∏ t ∈ Finset.Icc 1 N, (1 / (2 - z ^ t)) =
      1 / (2 ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)) := by
  have h1 : (2 : K) ^ (1 + N) * ∏ j ∈ Finset.range (1 + N), (1 - (1 / 2 : K) * z ^ j)
      = ∏ j ∈ Finset.range (1 + N), (2 - z ^ j) := by
    have h2 : (2 : K) ^ (1 + N) = ∏ j ∈ Finset.range (1 + N), (2 : K) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [h2, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    rw [mul_sub, mul_one, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  rw [h1, ← icc_range]
  simp only [one_div, Finset.prod_inv_distrib]

end OMA236806

theorem OMA.solution : type_of% @OMA.S_mo_236806.main := by
  intro N
  refine ⟨fun z => OMA236806.key N z, fun k => ?_⟩
  congr 1
  funext z
  exact OMA236806.key N z
