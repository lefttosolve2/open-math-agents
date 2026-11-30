import OMAStatements.S_mo_475667

open Finset
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_475667.main := by
  classical
  intro ι α _ _ I U A f _
  let term := fun k => (-1 : ℤ)^k * f k
  trans ∑ J ∈ I.powerset, ∑ x ∈ U, if ∀ j ∈ J, x ∈ A j then term J.card else 0
  · apply sum_congr rfl
    intro J _
    rw [← sum_filter]
    simp [term, mul_assoc, mul_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter]
  have h : I.powerset.filter (fun J => ∀ j ∈ J, x ∈ A j) =
      (I.filter fun i => x ∈ A i).powerset := by
    ext J
    simp only [mem_filter, mem_powerset, subset_iff]
    constructor
    · rintro ⟨hJI, hA⟩ j hj
      exact ⟨hJI hj, hA j hj⟩
    · intro h
      exact ⟨fun j hj => (h hj).1, fun j hj => (h hj).2⟩
  rw [h, sum_powerset_apply_card]
  apply sum_congr rfl
  intro k _
  simp [term, mul_assoc, mul_left_comm]
