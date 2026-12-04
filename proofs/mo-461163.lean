import OMAStatements.S_mo_461163
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_461163.main := by
  refine ⟨⟨0, 0, 0, ⟨1, one_pos, fun x y => by simp⟩, ?_⟩, ⟨-1/2, ⟨1, one_pos, ?_⟩, ?_⟩⟩
  · rintro ⟨p, hp, h⟩
    have := h 0 (by simp)
    norm_num at this
  · intro D _ h01 _
    rw [h01]
    norm_num
  · rintro ⟨p, hp, h⟩
    have hc : OMA.S_mo_461163.contraction !![0, 1; 0, 0] := by
      intro x y
      simp
      nlinarith [sq_nonneg x]
    have := h _ hc
    simp at this
    nlinarith
