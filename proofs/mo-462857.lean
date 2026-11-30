import OMAStatements.S_mo_462857
import Mathlib

open OMA.S_mo_462857

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := by
  intro n Ω _ _ alpha weights labels h
  classical
  have hp : ∀ i : Fin n,
      (∑ ω : Ω, if IsNewSpecies (labels ω) i then weights ω else 0) =
        alpha / (alpha + (i.val : ℝ)) := h.2.2.2
  unfold expectedArrivalTimeSum arrivalTimeSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ ω : Ω, weights ω * (if IsNewSpecies (labels ω) i then
        ((i.val : ℝ) + 1) else 0))
       = ∑ ω : Ω, (if IsNewSpecies (labels ω) i then weights ω else 0) *
           ((i.val : ℝ) + 1) := by
              apply Finset.sum_congr rfl
              intro ω _
              split_ifs <;> ring
    _ = ((i.val : ℝ) + 1) *
          (∑ ω : Ω, if IsNewSpecies (labels ω) i then weights ω else 0) := by
            rw [← Finset.sum_mul]
            ring
    _ = ((i.val : ℝ) + 1) *
          (alpha / (alpha + (i.val : ℝ))) := by rw [hp i]
