import OMAStatements.S_mo_27360
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_27360.main := by
  intro A _ _ M N _ _ I n
  have key : ∀ f : M ⟶ I.cocomplex.X n,
      OMA.S_mo_27360.differential M I n (n+1) f = f ≫ I.cocomplex.d n (n+1) := fun f => rfl
  let φ : OMA.S_mo_27360.cycles M I n →ₗ[A] Abelian.Ext M N n :=
    { toFun := fun f => I.extMk f.1 (n+1) rfl (by rw [← key]; exact f.2)
      map_add' := fun f g => by
        rw [InjectiveResolution.add_extMk]; rfl
      map_smul' := fun a f => by
        have h1 : (a • f).1 = (a • 𝟙 M) ≫ f.1 := by
          simp
        simp only [RingHom.id_apply]
        rw [show I.extMk (a • f).1 (n+1) rfl _ = I.extMk ((a • 𝟙 M) ≫ f.1) (n+1) rfl
          (by rw [Category.assoc, ← key, f.2, Limits.comp_zero]) from by congr 1]
        rw [← InjectiveResolution.mk₀_comp_extMk, Abelian.Ext.mk₀_smul,
          Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp] }
  have hker : LinearMap.ker φ = OMA.S_mo_27360.boundaries M I n := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_range]
    have e : φ f = I.extMk f.1 (n+1) rfl (by rw [← key]; exact f.2) := rfl
    rw [e]
    rcases n with _ | p
    · have hd : I.cocomplex.d 0 0 = 0 := I.cocomplex.shape _ _ (by simp)
      constructor
      · intro h
        refine ⟨0, ?_⟩
        have hf : f.1 = 0 := by
          simp only [← I.extEquivCohomologyClass.apply_eq_iff_eq,
            InjectiveResolution.extEquivCohomologyClass_extMk,
            InjectiveResolution.extEquivCohomologyClass_zero,
            CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff] at h
          rw [CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _
            (-1) (by simp)] at h
          obtain ⟨g, hg⟩ := h
          have hz : g = 0 :=
            (CochainComplex.isZero_of_isStrictlyGE I.cochainComplex 0 (-1)).eq_of_tgt _ _
          rw [hz, Limits.zero_comp] at hg
          rw [← cancel_mono (I.cochainComplexXIso 0 0 rfl).inv, Limits.zero_comp]
          exact hg.symm
        rw [map_zero]
        exact hf.symm
      · rintro ⟨g, hg⟩
        have hf : f.1 = 0 := by
          have h2 : f.1 = g ≫ I.cocomplex.d (0-1) 0 := hg.symm
          rw [h2, I.cocomplex.shape _ _ (by simp), Limits.comp_zero]
        have e2 : f = 0 := Subtype.ext hf
        subst e2
        exact InjectiveResolution.extMk_zero _ _ _
    · rw [InjectiveResolution.extMk_eq_zero_iff _ _ _ _ _ p rfl]
      rfl
  have : Module.Finite A (OMA.S_mo_27360.cycles M I n ⧸ LinearMap.ker φ) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  rw [hker] at this
  exact this

