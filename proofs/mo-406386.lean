import OMAStatements.S_mo_406386
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  constructor
  · intro h i
    have h1 := h ∅ {i}
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    have e : OMA.S_mo_406386.koszulEntry f ∅ {i} = f i := by
      have hc : ({i} : Finset (Fin n)).filter (· < i) = ∅ := by simp
      simp [OMA.S_mo_406386.koszulEntry, hc]
    rw [e] at h1
    exact h1
  · intro h t s
    rw [Ideal.Quotient.eq_zero_iff_mem]
    unfold OMA.S_mo_406386.koszulEntry
    apply Ideal.sum_mem
    intro i _
    split_ifs
    · exact Ideal.mul_mem_left _ _ (h i)
    · exact m.zero_mem
