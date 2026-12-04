import OMAStatements.S_arxiv_2410_17129

open OMA.S_arxiv_2410_17129

theorem OMA241017129.relBS_one (n : ℕ) :
    (PresentedGroup.of 0 : PresentedGroup (relBS n)) ^ n *
      (PresentedGroup.of 1 * (PresentedGroup.of 0) ^ n * (PresentedGroup.of 1)⁻¹)⁻¹ = 1 := by
  have h : (QuotientGroup.mk' (Subgroup.normalClosure (relBS n)))
      (FreeGroup.of 0 ^ n * (FreeGroup.of 1 * FreeGroup.of 0 ^ n * (FreeGroup.of 1)⁻¹)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  simp only [map_mul, map_pow, map_inv] at h
  exact h

theorem OMA241017129.relDA_one (n : ℕ) :
    ((PresentedGroup.of 0 : PresentedGroup (relDA n)) * PresentedGroup.of 1) ^ n *
      ((PresentedGroup.of 1 * PresentedGroup.of 0) ^ n)⁻¹ = 1 := by
  have h : (QuotientGroup.mk' (Subgroup.normalClosure (relDA n)))
      ((FreeGroup.of 0 * FreeGroup.of 1) ^ n * ((FreeGroup.of 1 * FreeGroup.of 0) ^ n)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  simp only [map_mul, map_pow, map_inv] at h
  exact h

noncomputable def OMA241017129.fwd (n : ℕ) : PresentedGroup (relDA n) →* PresentedGroup (relBS n) :=
  PresentedGroup.toGroup (f := ![PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹, PresentedGroup.of 1])
    (by
      intro r hr
      rw [relDA, Set.mem_singleton_iff] at hr
      subst hr
      simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [inv_mul_cancel_right, ← mul_assoc, conj_pow]
      exact relBS_one n)

noncomputable def OMA241017129.bwd (n : ℕ) : PresentedGroup (relBS n) →* PresentedGroup (relDA n) :=
  PresentedGroup.toGroup (f := ![PresentedGroup.of 0 * PresentedGroup.of 1, PresentedGroup.of 1])
    (by
      intro r hr
      rw [relBS, Set.mem_singleton_iff] at hr
      subst hr
      simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← conj_pow, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
      exact relDA_one n)

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17129.main := by
  intro n _
  have h1 : (OMA241017129.bwd n).comp (OMA241017129.fwd n) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · simp [OMA241017129.fwd, OMA241017129.bwd]
    · simp [OMA241017129.fwd, OMA241017129.bwd]
  have h2 : (OMA241017129.fwd n).comp (OMA241017129.bwd n) = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · simp [OMA241017129.fwd, OMA241017129.bwd]
    · simp [OMA241017129.fwd, OMA241017129.bwd]
  refine ⟨MonoidHom.toMulEquiv (OMA241017129.fwd n) (OMA241017129.bwd n) h1 h2, ?_, ?_⟩
  · simp [OMA241017129.fwd]
  · simp [OMA241017129.fwd]
