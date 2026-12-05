import OMAStatements.S_mo_338026

-- Credit: @menelikbaye-digitalmethod

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338026

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338026.main) := by
  classical
  intro h
  let M : Vec := ModuleCat.of ℚ ℚ
  let K : Cpx := (HomologicalComplex.single Vec (ComplexShape.up ℤ) 0).obj M
  have off (i : ℤ) (hi : i ≠ 0) : IsZero (K.X i) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have fin (i : ℤ) : FiniteDimensional ℚ (K.X i) := by
    by_cases hi : i = 0
    · subst i
      have eq : K.X 0 = M := HomologicalComplex.single_obj_X_self _ _ _
      exact (congrArg (fun A : Vec => FiniteDimensional ℚ A) eq).mpr
        (inferInstance : FiniteDimensional ℚ ℚ)
    · letI := ModuleCat.isZero_iff_subsingleton.mp (off i hi)
      infer_instance
  have hU := (isClosed_singleton : IsClosed ({false} : Set Bool))
  have hV := (isClosed_singleton : IsClosed ({true} : Set Bool))
  have cover : ({false} : Set Bool) ∪ {true} = Set.univ := by
    ext x
    cases x <;> simp
  have exc : ¬ ({false} : Set Bool) ⊆ closure {true} := by
    rw [hV.closure_eq]
    intro sub
    have := sub (Set.mem_singleton false)
    simp at this
  obtain ⟨i, hu, hv⟩ := h Bool {false} {true} hU.isLocallyClosed hV.isLocallyClosed
    cover exc (fun _ => K) (fun _ => M) (fun _ => fin)
    ⟨0, 0, fun _ j hj => off j (by omega)⟩ (fun _ => ⟨Iso.refl _⟩)
  obtain ⟨e⟩ := hu ⟨false, rfl⟩
  have hz : IsZero (K.homology i) := hv true (by simp)
  have hs : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso e.symm)
  exact zero_ne_one (hs.elim 0 1)
