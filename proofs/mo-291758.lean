import OMAStatements.S_mo_291758

theorem OMA.solution : type_of% @OMA.S_mo_291758.main := by
  intro X₁ Y₁ CX CY pull push hleft m hm L D hLD
  constructor
  · rintro ⟨E, rfl⟩
    rw [hleft E]
    exact E.2
  · intro h
    refine ⟨⟨push (L : Y₁ →₀ ℤ), h⟩, ?_⟩
    have hE : m • (⟨push (L : Y₁ →₀ ℤ), h⟩ : CX) = D := by
      apply Subtype.ext
      have h1 := hleft D
      rw [← hLD] at h1
      rw [← h1]
      simp
    have h2 : m • pull ⟨push (L : Y₁ →₀ ℤ), h⟩ = m • L := by
      rw [← map_nsmul, hE, hLD]
    apply Subtype.ext
    have h3 := congrArg (fun z : CY => (z : Y₁ →₀ ℤ)) h2
    simp only [AddSubgroup.coe_nsmul] at h3
    ext y
    have h4 := DFunLike.congr_fun h3 y
    simp only [Finsupp.smul_apply, nsmul_eq_mul] at h4
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    exact mul_left_cancel₀ hm' h4
