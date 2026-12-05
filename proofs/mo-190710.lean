import OMAStatements.S_mo_190710
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A J K B hA hJK
    refine ⟨sup_le hA Ideal.mul_le_left, ?_⟩
    intro x hx
    rw [Submodule.mem_colon]
    intro k hk
    have h : x * k ∈ J * K := Ideal.mul_mem_mul hx hk
    simpa [smul_eq_mul] using hJK h
  · intro R _ n M D r
    refine ⟨?_, ?_⟩
    · intro hr
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hr
      refine ⟨s • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hs]
    · rintro ⟨C, hC⟩
      have h := congrArg Matrix.det hC
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h
      exact Ideal.mem_span_singleton'.2 ⟨C.det, by rw [mul_comm]; exact h⟩
