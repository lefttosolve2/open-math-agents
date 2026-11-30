import OMAStatements.S_mo_345034

-- Problem: a countably infinite index subgroup of (ℝ, +) (MathOverflow 345034)
-- Upstream: formal-conjectures statements/mo-345034.lean (declaration OMA.S_mo_345034.main)
-- Credit: @yhay81
-- A Hamel basis of ℝ over ℚ gives a coordinate functional F : ℝ → ℚ, surjective since
-- F(q • bᵢ) = q; its kernel H has ℝ ⧸ H ≃ ℚ, which is countable and infinite.

theorem OMA.solution : type_of% @OMA.S_mo_345034.main := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hne : Nonempty (Module.Basis.ofVectorSpaceIndex ℚ ℝ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := B.repr.injective (a₁ := 1) (a₂ := 0) (Subsingleton.elim _ _)
    exact one_ne_zero this
  obtain ⟨i⟩ := hne
  let F : ℝ →+ ℚ := (B.coord i).toAddMonoidHom
  have hF : Function.Surjective F := fun q => ⟨q • B i, by simp [F]⟩
  let e := QuotientAddGroup.quotientKerEquivOfSurjective F hF
  refine ⟨F.ker, ?_, ?_⟩
  · exact Countable.of_equiv _ e.toEquiv.symm
  · exact Infinite.of_injective e.symm e.symm.injective
