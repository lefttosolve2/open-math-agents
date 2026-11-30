import OMAStatements.S_mo_282979

open OMA.S_mo_282979
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_282979.main := by
  intro m n A S
  constructor
  · rintro ⟨c, hnn, hs⟩
    let t := ∑ j ∈ S, (rowCombo A c j)⁻¹
    have heq (j : Fin n) : rowCombo A (fun i => t * c i) j = t * rowCombo A c j := by
      simp only [rowCombo, Finset.mul_sum, mul_assoc]
    refine ⟨fun i => t * c i, ?_, ?_⟩
    · intro j hj
      have hp := lt_of_le_of_ne (hnn j) ((hs j).mpr hj).symm
      have ht : (rowCombo A c j)⁻¹ ≤ t := by
        exact Finset.single_le_sum (fun k _ => inv_nonneg.mpr (hnn k)) hj
      rw [heq]
      exact (inv_mul_cancel₀ hp.ne').ge.trans (mul_le_mul_of_nonneg_right ht hp.le)
    · intro j hj
      rw [heq, not_ne_iff.mp ((hs j).not.mpr hj), mul_zero]
  · rintro ⟨c, hpos, hz⟩
    refine ⟨c, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ S
      · linarith [hpos j hj]
      · rw [hz j hj]
    · intro j
      constructor
      · exact fun h => by_contra fun hj => h (hz j hj)
      · intro hj
        linarith [hpos j hj]
