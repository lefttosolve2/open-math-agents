import OMAStatements.S_mo_331067
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331067.main) := by
  intro h
  have hK : Dense ((AddSubgroup.zmultiples ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ)) :
      AddSubgroup _) : Set (AddCircle (1:ℝ))) := by
    rw [AddSubgroup.coe_zmultiples]
    have h2 := (AddCircle.denseRange_zsmul_coe_iff (a := Real.sqrt 2) (p := 1)).2
      (by simpa using irrational_sqrt_two)
    exact h2
  obtain ⟨e⟩ := h ⊤ (AddSubgroup.zmultiples ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ)))
    (by simp) hK
  have hsub : Subsingleton (AddCircle (1:ℝ) ⧸ (⊤ : AddSubgroup (AddCircle (1:ℝ)))) :=
    QuotientAddGroup.subsingleton_quotient_top
  have hsub2 : Subsingleton
      (AddCircle (1:ℝ) ⧸ AddSubgroup.zmultiples ((Real.sqrt 2 : ℝ) : AddCircle (1:ℝ))) :=
    e.symm.injective.subsingleton
  have h3 := hsub2.elim
    (QuotientAddGroup.mk ((Real.sqrt 2 / 2 : ℝ) : AddCircle (1:ℝ))) 0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at h3
  obtain ⟨n, hn⟩ := h3
  rw [← AddCircle.coe_zsmul, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff] at hn
  obtain ⟨m, hm⟩ := hn
  simp at hm
  have hne : ((n:ℝ) - 1/2) ≠ 0 := by
    intro h0
    have h4 : (2*n : ℤ) = 1 := by exact_mod_cast (by linarith : (2*(n:ℝ)) = 1)
    omega
  have h5 : Real.sqrt 2 = (m:ℝ) / ((n:ℝ) - 1/2) := by
    rw [eq_div_iff hne]
    linarith
  apply irrational_sqrt_two
  rw [h5]
  exact ⟨(m:ℚ)/((n:ℚ) - 1/2), by push_cast; ring⟩
