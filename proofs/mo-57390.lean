import OMAStatements.S_mo_57390

open OMA.S_mo_57390

lemma lK (C : Type) [CommRing C] [IsArtinianRing C] [IsReduced C] (P : Ideal C) [P.IsMaximal]
    (x : C) (hx : x ∈ P) : ∃ y, y ∉ P ∧ x * y = 0 := by
  classical
  let I0 : MaximalSpectrum C := ⟨P, inferInstance⟩
  refine ⟨(IsArtinianRing.equivPi C).symm (Pi.single I0 1), ?_, ?_⟩
  · intro hy
    have h1 := IsArtinianRing.equivPi_apply (R := C)
      ((IsArtinianRing.equivPi C).symm (Pi.single I0 1)) I0
    rw [AlgEquiv.apply_symm_apply] at h1
    have h2 : Ideal.Quotient.mk P ((IsArtinianRing.equivPi C).symm (Pi.single I0 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have h3 : (Pi.single I0 (1 : C ⧸ I0.asIdeal) : ∀ I : MaximalSpectrum C, C ⧸ I.asIdeal) I0
        = 0 := h1.trans h2
    simp at h3
  · apply (IsArtinianRing.equivPi C).injective
    ext I
    simp only [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply, AlgEquiv.apply_symm_apply]
    by_cases hI : I = I0
    · subst hI
      have : (IsArtinianRing.equivPi C) x I0 = 0 := by
        rw [IsArtinianRing.equivPi_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
      rw [this, zero_mul]
    · rw [Pi.single_eq_of_ne hI, mul_zero]

lemma l1 (K C : Type) [Field K] [PerfectField K] [CommRing C] [Algebra K C] [Module.Finite K C]
    [IsReduced C] : Algebra.FormallyUnramified K C := by
  have : IsArtinianRing C := .of_finite K C
  have h : ∀ I : MaximalSpectrum C, Algebra.FormallyUnramified K (C ⧸ I.asIdeal) := by
    intro I
    let _ := Ideal.Quotient.field I.asIdeal
    have : Module.Finite K (C ⧸ I.asIdeal) := Module.Finite.quotient K _
    have : Algebra.IsAlgebraic K (C ⧸ I.asIdeal) := Algebra.IsAlgebraic.of_finite K _
    exact Algebra.FormallyUnramified.of_isSeparable K _
  have : Algebra.FormallyUnramified K (Π I : MaximalSpectrum C, C ⧸ I.asIdeal) := inferInstance
  exact Algebra.FormallyUnramified.of_equiv ((IsArtinianRing.equivPi C).restrictScalars K).symm


lemma lart (A B : Type) [CommRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (m : Ideal A) [m.IsMaximal]
    : IsArtinianRing (B ⧸ m.map (algebraMap A B)) := by
  let _ := Ideal.Quotient.field m
  have : Module.Finite (A ⧸ m) (B ⧸ m.map (algebraMap A B)) := by
    have : Module.Finite A (B ⧸ m.map (algebraMap A B)) := inferInstance
    exact Module.Finite.of_restrictScalars_finite A (A ⧸ m) _
  exact IsArtinianRing.of_finite (A ⧸ m) _

lemma l2 (k A B : Type) [Field k] [PerfectField k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [Algebra A B] [IsScalarTower k A B] [Module.Finite A B]
    (h : ∀ m : Ideal A, m.IsMaximal → IsReduced (B ⧸ m.map (algebraMap A B)))
    (M : Ideal B) [M.IsMaximal] : Algebra.IsUnramifiedAt A M := by
  have hint : Algebra.IsIntegral A B := inferInstance
  have : (M.comap (algebraMap A B)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M
  have : M.LiesOver (M.comap (algebraMap A B)) := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver (M.comap (algebraMap A B)) M
  rw [Algebra.isUnramifiedAt_iff_map_eq A (M.comap (algebraMap A B)) M]
  constructor
  · have hB : Algebra.FiniteType k M.ResidueField :=
      Algebra.FiniteType.of_surjective (R := k) (A := B)
        (IsScalarTower.toAlgHom k B _) (Ideal.algebraMap_residueField_surjective _)
    have : Module.Finite k M.ResidueField := finite_of_finite_type_of_isJacobsonRing k _
    have : Algebra.IsAlgebraic k M.ResidueField := Algebra.IsAlgebraic.of_finite k _
    have : Algebra.IsSeparable k M.ResidueField := inferInstance
    exact Algebra.isSeparable_tower_top_of_isSeparable k (M.comap (algebraMap A B)).ResidueField
      M.ResidueField
  · set m := M.comap (algebraMap A B) with hm
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A B (Localization.AtPrime M),
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ ha
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro x hx
      have hred := h m inferInstance
      have hart := lart A B m
      have hmax : (M.map (Ideal.Quotient.mk (m.map (algebraMap A B)))).IsMaximal := by
        apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        rw [Ideal.mk_ker]
        exact Ideal.map_le_iff_le_comap.mpr (fun a ha => ha)
      obtain ⟨y, hy, hxy⟩ := lK _ (M.map (Ideal.Quotient.mk (m.map (algebraMap A B))))
        (Ideal.Quotient.mk (m.map (algebraMap A B)) x) (Ideal.mem_map_of_mem _ hx)
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
      have hy' : y' ∉ M := fun h' => hy (Ideal.mem_map_of_mem _ h')
      have hxy' : x * y' ∈ m.map (algebraMap A B) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact hxy
      have h1 : algebraMap B (Localization.AtPrime M) (x * y') ∈
          m.map (algebraMap A (Localization.AtPrime M)) := by
        have := Ideal.mem_map_of_mem (algebraMap B (Localization.AtPrime M)) hxy'
        rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
        exact this
      rw [map_mul] at h1
      have hu : IsUnit (algebraMap B (Localization.AtPrime M) y') :=
        IsLocalization.map_units (Localization.AtPrime M) (⟨y', hy'⟩ : M.primeCompl)
      exact (Ideal.mul_unit_mem_iff_mem _ hu).mp h1

theorem OMA.solution : type_of% @OMA.S_mo_57390.main := by
  intro k A B _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · intro h
    have hfu : Algebra.FormallyUnramified A B := by
      rw [← Algebra.unramifiedLocus_eq_univ_iff, Set.eq_univ_iff_forall]
      intro q
      by_contra hq
      rw [Algebra.unramifiedLocus_eq_compl_support] at hq
      have hq' : q ∈ Module.support B Ω[B⁄A] := by simpa using hq
      rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus] at hq'
      obtain ⟨M, hM, hqM⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
      have hU := l2 k A B h M
      have hMs : (⟨M, hM.isPrime⟩ : PrimeSpectrum B) ∈ Module.support B Ω[B⁄A] := by
        rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]
        exact hq'.trans hqM
      have : (⟨M, hM.isPrime⟩ : PrimeSpectrum B) ∈ Algebra.unramifiedLocus A B := hU
      rw [Algebra.unramifiedLocus_eq_compl_support] at this
      exact this hMs
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
    have : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    exact Algebra.Etale.of_formallyUnramified_of_flat
  · intro _ m hm
    have := Algebra.FormallyUnramified.isRadical_map_isMaximal A B m
    exact (Ideal.isRadical_iff_quotient_reduced _).mp this
