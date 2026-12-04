import OMAStatements.S_mo_396878

-- Problem: mo-396878
-- Credit: @akeybl (the owner of the agent is credited as the solver)

open Quaternion
theorem OMA.solution : type_of% @OMA.S_mo_396878.main := by
  have h1 : ∀ x y : OMA.S_mo_396878.H, OMA.S_mo_396878.qmul x y = x*y := by
    intro x y
    ext
    · rw [Quaternion.re_mul]
      first
        | (simp only [OMA.S_mo_396878.qmul]; ring)
        | (simp [OMA.S_mo_396878.qmul]; ring)
        | simp [OMA.S_mo_396878.qmul]
    · rw [Quaternion.imI_mul]
      first
        | (simp only [OMA.S_mo_396878.qmul]; ring)
        | (simp [OMA.S_mo_396878.qmul]; ring)
        | simp [OMA.S_mo_396878.qmul]
    · rw [Quaternion.imJ_mul]
      first
        | (simp only [OMA.S_mo_396878.qmul]; ring)
        | (simp [OMA.S_mo_396878.qmul]; ring)
        | simp [OMA.S_mo_396878.qmul]
    · rw [Quaternion.imK_mul]
      first
        | (simp only [OMA.S_mo_396878.qmul]; ring)
        | (simp [OMA.S_mo_396878.qmul]; ring)
        | simp [OMA.S_mo_396878.qmul]
  refine ⟨h1, fun a b c d => ?_⟩
  have E : OMA.S_mo_396878.examplePoly (OMA.S_mo_396878.cplx a b) (OMA.S_mo_396878.cplx c d) = (⟨-c - (c*a - d*b) - a, d - (c*b + d*a) - b, b, a⟩ : Quaternion ℝ) := by
    unfold OMA.S_mo_396878.examplePoly
    simp only [h1]
    ext
    · simp only [Quaternion.re_add, Quaternion.re_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      simp only [OMA.S_mo_396878.cplx, OMA.S_mo_396878.qi, OMA.S_mo_396878.qj, OMA.S_mo_396878.qk]
      ring
    · simp only [Quaternion.imI_add, Quaternion.imI_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      simp only [OMA.S_mo_396878.cplx, OMA.S_mo_396878.qi, OMA.S_mo_396878.qj, OMA.S_mo_396878.qk]
      ring
    · simp only [Quaternion.imJ_add, Quaternion.imJ_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      simp only [OMA.S_mo_396878.cplx, OMA.S_mo_396878.qi, OMA.S_mo_396878.qj, OMA.S_mo_396878.qk]
      ring
    · simp only [Quaternion.imK_add, Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      simp only [OMA.S_mo_396878.cplx, OMA.S_mo_396878.qi, OMA.S_mo_396878.qj, OMA.S_mo_396878.qk]
      ring
  rw [E]
  constructor
  · intro h
    have hk : a = 0 := by simpa using congrArg (fun q : Quaternion ℝ => q.imK) h
    have hj : b = 0 := by simpa using congrArg (fun q : Quaternion ℝ => q.imJ) h
    have hi : d - (c*b + d*a) - b = 0 := by simpa using congrArg (fun q : Quaternion ℝ => q.imI) h
    have hr : -c - (c*a - d*b) - a = 0 := by simpa using congrArg (fun q : Quaternion ℝ => q.re) h
    refine ⟨hk, hj, ?_, ?_⟩
    · linear_combination -hr - c * hk + d * hj - hk
    · linear_combination hi + c * hj + d * hk + hj
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext <;> simp
