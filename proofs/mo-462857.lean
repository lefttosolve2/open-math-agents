import OMAStatements.S_mo_462857
import Mathlib

open OMA.S_mo_462857

/-!
The formula is linearity of expectation: swap the two finite sums in the expectation, so that the
coefficient of `i + 1` is the total weight of the outcomes with a new species at draw `i`, which the
discovery law fixes as `alpha / (alpha + i)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := by
  classical
  intro n Ω _ _ alpha weights labels h
  obtain ⟨-, -, -, hnew⟩ := h
  unfold expectedArrivalTimeSum arrivalTimeSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hnew i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring
