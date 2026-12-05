import OMAStatements.S_mo_94521

-- Upstream: statements/mo-94521.lean (declaration OMA.S_mo_94521.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_94521 in
theorem OMA.solution : type_of% @OMA.S_mo_94521.main := by
  let P : Submodule ℝ V :=
    { carrier := {x | x.2 = 0 ∧ x.1.imJ = 0 ∧ x.1.imK = 0}
      add_mem' := by
        rintro a b ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
        simp_all
      zero_mem' := by simp [Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      smul_mem' := by
        rintro c x ⟨h1, h2, h3⟩
        simp_all }
  let L : Submodule ℝ V :=
    { carrier := {x | x.2 = 0}
      add_mem' := by
        rintro a b h1 h2
        simp_all
      zero_mem' := by simp
      smul_mem' := by
        rintro c x h1
        simp_all }
  have hPI : stable I P := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1
    refine ⟨by simp [act], ?_, ?_⟩
    · show (I * x).imJ = 0
      rw [Quaternion.imJ_mul]
      simp [I, h2, h3]
    · show (I * x).imK = 0
      rw [Quaternion.imK_mul]
      simp [I, h2, h3]
  refine ⟨P, L, fun x => Iff.rfl, fun x => Iff.rfl, hPI, ?_, ?_, ?_⟩
  · refine ⟨I, ⟨rfl, by simp [dot, I]⟩, hPI, ?_⟩
    rintro b hb hab ⟨x, x'⟩ ⟨h1, h2, h3⟩ ⟨y, y'⟩ ⟨h4, h5, h6⟩
    simp only at h1 h2 h3 h4 h5 h6
    subst h1 h4
    simp [dot, I] at hab
    simp [metric, act, dot, hb, hab, h2, h3, h5, h6, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rintro ⟨x, y⟩ h
    show I * y = 0
    have h' : y = 0 := h
    rw [h', mul_zero]
  · rintro ⟨a, ⟨ha0, ha1⟩, -, h⟩
    have key : ∀ b : H, b.re = 0 → dot a b = 0 → dot b b = 0 := by
      intro b hb hab
      have := h b hb hab ((1 : H), 0) rfl (b, 0) rfl
      simp only [metric, act, mul_one, mul_zero] at this
      simp only [dot, Quaternion.re_zero, Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at this ⊢
      linarith
    have k1 := key ⟨0, -a.imJ, a.imI, 0⟩ rfl (by simp only [dot]; ring)
    have k2 := key ⟨0, -a.imK, 0, a.imI⟩ rfl (by simp only [dot]; ring)
    have k3 := key ⟨0, 0, -a.imK, a.imJ⟩ rfl (by simp only [dot]; ring)
    simp only [dot, ha0] at k1 k2 k3 ha1
    nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]
