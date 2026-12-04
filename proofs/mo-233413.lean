import OMAStatements.S_mo_233413
open OMA.S_mo_233413
namespace OMAAux_S_mo_233413

theorem main_aux : ConnectedSpace I ∧
    ¬ ∃ mul : FreePath → FreePath → FreePath,
      ∀ p q : FreePath, ∀ t : I,
        (mul p q (leftHalf t) = p t) ∧
        (mul p q (rightHalf t) = q t)  := by
  refine ⟨Subtype.connectedSpace (isConnected_Icc zero_le_one), ?_⟩
  rintro ⟨mul, h⟩
  let a0 : I := ⟨0, le_rfl, zero_le_one⟩
  let a1 : I := ⟨1, zero_le_one, le_rfl⟩
  have h1 := (h (ContinuousMap.const I a1) (ContinuousMap.const I a0) a1).1
  have h2 := (h (ContinuousMap.const I a1) (ContinuousMap.const I a0) a0).2
  have e : leftHalf a1 = rightHalf a0 := by
    apply Subtype.ext
    simp [leftHalf, rightHalf, a0, a1]
  rw [e, h2] at h1
  have h3 := congrArg Subtype.val h1
  simp [a0, a1] at h3
end OMAAux_S_mo_233413

theorem OMA.solution : type_of% @OMA.S_mo_233413.main := by exact @OMAAux_S_mo_233413.main_aux
