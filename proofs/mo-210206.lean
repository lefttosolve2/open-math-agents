import OMAStatements.S_mo_210206
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  refine ⟨fun d V _ _ b => ⟨b.constr ℝ (fun _ => (1 : ℝ)), fun i => by simp⟩, ?_⟩
  intro V _ _ r hr
  obtain ⟨v, hv⟩ : ∃ v, r v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hr (LinearMap.ext h)
  refine ⟨(r v)⁻¹ • v, by simp [hv], fun x => ?_⟩
  have hw : r ((r v)⁻¹ • v) = 1 := by simp [hv]
  refine ⟨⟨x - r x • ((r v)⁻¹ • v), by simp [LinearMap.mem_ker, hw]⟩, by simp, ?_⟩
  intro z hz
  apply Subtype.ext
  exact eq_sub_iff_add_eq.2 hz.symm
