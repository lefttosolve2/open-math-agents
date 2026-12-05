import OMAStatements.S_mo_233413

namespace OMA.P_mo_233413

open OMA.S_mo_233413

theorem solution : type_of% @OMA.S_mo_233413.main := by
  refine ⟨inferInstance, ?_⟩
  rintro ⟨mul, hmul⟩
  let p : FreePath := ContinuousMap.const I ⟨0, le_rfl, zero_le_one⟩
  let q : FreePath := ContinuousMap.const I ⟨1, zero_le_one, le_rfl⟩
  have h1 := (hmul p q ⟨1, zero_le_one, le_rfl⟩).1
  have h2 := (hmul p q ⟨0, le_rfl, zero_le_one⟩).2
  have hhalf : leftHalf ⟨1, zero_le_one, le_rfl⟩ = rightHalf ⟨0, le_rfl, zero_le_one⟩ := by
    apply Subtype.ext
    simp only [leftHalf, rightHalf]
    norm_num
  rw [hhalf] at h1
  have heq : (p ⟨1, zero_le_one, le_rfl⟩).val = (q ⟨0, le_rfl, zero_le_one⟩).val :=
    congrArg Subtype.val (h1.symm.trans h2)
  simp only [p, q, ContinuousMap.const_apply] at heq
  norm_num at heq

end OMA.P_mo_233413

theorem OMA.solution : type_of% @OMA.S_mo_233413.main :=
  OMA.P_mo_233413.solution
