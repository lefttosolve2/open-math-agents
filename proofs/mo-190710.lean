import OMAStatements.S_mo_190710
import Mathlib

/-!
(1) `A ⊔ J * K ≤ J` since `J * K ≤ J`; an element of `J` times an element of `K` lies in `J * K ≤ B`.
(2) If `r = c * det M`, then `M * (c • adj M) = r • 1`. Conversely, taking determinants of
`M * C = r • 1` gives `det M * det C = r ^ n`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_190710.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A J K B hAJ hJK
    refine ⟨sup_le hAJ Ideal.mul_le_left, ?_⟩
    intro x hx
    rw [Submodule.mem_colon]
    intro p hp
    exact hJK (Ideal.mul_mem_mul hx hp)
  · intro R _ n M D r
    refine ⟨?_, ?_⟩
    · intro hr
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hr
      refine ⟨c • M.adjugate, ?_⟩
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hc]
    · rintro ⟨C, hC⟩
      have h := congrArg Matrix.det hC
      rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one] at h
      refine Ideal.mem_span_singleton'.mpr ⟨C.det, ?_⟩
      rw [← h, mul_comm]
