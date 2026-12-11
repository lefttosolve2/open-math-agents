import OMAStatements.S_mo_329807
import Mathlib

-- Problem: mo-329807
-- Upstream: https://mathoverflow.net/questions/329807
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_329807

open OMA.S_mo_329807

theorem abelian_iff {G : Type} [Group G] (n : ℕ) :
    HasAbelianSeries G n ↔ derivedSeries G n = ⊥ := by
  constructor
  · rintro ⟨S, h0, hn, _, hS⟩
    have h : ∀ i, derivedSeries G i ≤ S i := by
      intro i
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        rw [derivedSeries_succ]
        exact (Subgroup.commutator_mono ih ih).trans (hS i)
    simpa [hn] using h n
  · intro h
    exact ⟨derivedSeries G, rfl, h, derivedSeries_antitone G, fun _ => le_rfl⟩

variable {A : Type} [Field A] [Algebra ℚ A] [IsAlgClosure ℚ A]

theorem fixed_sup {k K : Type} [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (H : Subgroup (K ≃ₐ[k] K)) [H.Normal] :
    IntermediateField.fixedField H =
      ⨆ E : FiniteGaloisIntermediateField k K,
        ⨆ _ : H ≤ E.toIntermediateField.fixingSubgroup, E.toIntermediateField := by
  apply le_antisymm
  · intro x hx
    let E := FiniteGaloisIntermediateField.adjoin k ({x} : Set K)
    have he : E.toIntermediateField ≤ IntermediateField.fixedField H := by
      change IntermediateField.normalClosure k (IntermediateField.adjoin k {x}) K ≤ _
      rw [IntermediateField.normalClosure_le_iff_of_normal, IntermediateField.adjoin_le_iff]
      simpa using hx
    have hh : H ≤ E.toIntermediateField.fixingSubgroup :=
      (IntermediateField.le_iff_le H E.toIntermediateField).mp he
    have hle : E.toIntermediateField ≤ ⨆ E : FiniteGaloisIntermediateField k K,
        ⨆ _ : H ≤ E.toIntermediateField.fixingSubgroup, E.toIntermediateField :=
      le_iSup_of_le E (le_iSup_of_le hh le_rfl)
    exact hle
      (FiniteGaloisIntermediateField.subset_adjoin k ({x} : Set K) (Set.mem_singleton x))
  · exact iSup_le fun E => iSup_le fun h =>
      (IntermediateField.le_iff_le H E.toIntermediateField).mpr h

theorem fixing_closure (H : Subgroup (A ≃ₐ[ℚ] A)) :
    (IntermediateField.fixedField H).fixingSubgroup = H.topologicalClosure := by
  have hle : H ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    (IntermediateField.le_iff_le H _).mp le_rfl
  have hc : H.topologicalClosure ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    Subgroup.topologicalClosure_minimal H hle (InfiniteGalois.fixingSubgroup_isClosed _)
  have hf : IntermediateField.fixedField H.topologicalClosure = IntermediateField.fixedField H := by
    apply le_antisymm
    · exact IntermediateField.fixedField_antitone (Subgroup.le_topologicalClosure H)
    · exact (IntermediateField.le_iff_le _ _).mpr hc
  rw [← hf]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨H.topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩

theorem lower_condition {k K : Type} [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (n : ℕ) (E : FiniteGaloisIntermediateField k K) :
    (⊤ : Subgroup (K ≃ₐ[k] K)).lowerCentralSeries n ≤ E.toIntermediateField.fixingSubgroup ↔
      Subgroup.upperCentralSeries (E ≃ₐ[k] E) n = ⊤ := by
  rw [← E.toIntermediateField.restrictNormalHom_ker, ← MonoidHom.comap_bot, ← Subgroup.map_le_iff_le_comap, Subgroup.map_lowerCentralSeries,
    Subgroup.map_top_of_surjective _ (AlgEquiv.restrictNormalHom_surjective K), le_bot_iff,
    Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]

theorem derived_condition {k K : Type} [Field k] [Field K] [Algebra k K] [IsGalois k K]
    (n : ℕ) (E : FiniteGaloisIntermediateField k K) :
    derivedSeries (K ≃ₐ[k] K) n ≤ E.toIntermediateField.fixingSubgroup ↔
      HasAbelianSeries (E ≃ₐ[k] E) n := by
  rw [← E.toIntermediateField.restrictNormalHom_ker, ← MonoidHom.comap_bot, ← Subgroup.map_le_iff_le_comap, map_derivedSeries_eq (AlgEquiv.restrictNormalHom_surjective K),
    le_bot_iff, abelian_iff]

theorem fixed_lower (n : ℕ) :
    IntermediateField.fixedField ((⊤ : Subgroup (A ≃ₐ[ℚ] A)).lowerCentralSeries n) =
      nilpotentTower A n := by
  rw [fixed_sup, nilpotentTower]
  congr 1
  funext E
  exact le_antisymm (iSup_le fun h => le_iSup_of_le ((lower_condition n E).mp h) le_rfl)
    (iSup_le fun h => le_iSup_of_le ((lower_condition n E).mpr h) le_rfl)

theorem fixed_derived (n : ℕ) :
    IntermediateField.fixedField (derivedSeries (A ≃ₐ[ℚ] A) n) = solvableTower A n := by
  rw [fixed_sup, solvableTower]
  congr 1
  funext E
  exact le_antisymm (iSup_le fun h => le_iSup_of_le ((derived_condition n E).mp h) le_rfl)
    (iSup_le fun h => le_iSup_of_le ((derived_condition n E).mpr h) le_rfl)

end OMA.Aux_mo_329807

namespace OMA.Aux_mo_329807

abbrev CAlg := ↥(algebraicClosure ℚ ℂ)

noncomputable local instance : Algebra ℚ CAlg := (algebraicClosure ℚ ℂ).algebra'

noncomputable def cConj : CAlg ≃ₐ[ℚ] CAlg :=
  (Complex.conjAe.restrictScalars ℚ).algebraicClosure

theorem cConj_coe (x : CAlg) : (cConj x : ℂ) = (starRingEnd ℂ) (x : ℂ) := rfl

theorem re_preserved (s : CAlg ≃ₐ[ℚ] CAlg)
    (hs : s ∈ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg)) :
    ∀ x : CAlg, (x : ℂ).im = 0 → (s x : ℂ).im = 0 := by
  intro x hx
  have he : cConj x = x := Subtype.ext (by
    rw [cConj_coe]
    exact Complex.conj_eq_iff_im.mpr hx)
  have h := congrArg (fun f : CAlg ≃ₐ[ℚ] CAlg => f x)
    (Subgroup.mem_center_iff.mp hs cConj)
  change cConj (s x) = s (cConj x) at h
  rw [he] at h
  exact Complex.conj_eq_iff_im.mp (by
    rw [← cConj_coe, h])

theorem re_nonneg (s : CAlg ≃ₐ[ℚ] CAlg)
    (hs : s ∈ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg)) (x : CAlg)
    (hx : (x : ℂ).im = 0) (h : 0 ≤ (x : ℂ).re) :
    0 ≤ (s x : ℂ).re := by
  let y : ℂ := (Real.sqrt (x : ℂ).re : ℝ)
  have hsq : y ^ 2 = (x : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h]
    exact Complex.ext (by simp) (by simpa using hx.symm)
  let z : CAlg := ⟨y, mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (n := 2) (by norm_num) (hsq ▸ mem_algebraicClosure_iff.mp x.2))⟩
  have hz : z ^ 2 = x := Subtype.ext hsq
  have him : (s z : ℂ).im = 0 := re_preserved s hs z (by simp [z, y])
  have eq := congrArg (fun a : CAlg => (a : ℂ).re) (congrArg s hz)
  rw [map_pow] at eq
  change (((s z : ℂ) ^ 2).re) = (s x : ℂ).re at eq
  rw [← eq, pow_two, Complex.mul_re, him]
  nlinarith [sq_nonneg (s z : ℂ).re]

theorem fixes_real (s : CAlg ≃ₐ[ℚ] CAlg)
    (hs : s ∈ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg))
    (x : CAlg) (hx : (x : ℂ).im = 0) : s x = x := by
  apply Subtype.ext
  apply Complex.ext _ (by rw [re_preserved s hs x hx, hx])
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
    have hreal : ((x - (q : CAlg) : CAlg) : ℂ).im = 0 := by
      simp [Complex.sub_im, hx]
    have hpos : 0 ≤ ((x - (q : CAlg) : CAlg) : ℂ).re := by
      simp [Complex.sub_re, le_of_lt hq']
    have hnon := re_nonneg s hs (x - (q : CAlg)) hreal hpos
    rw [map_sub, map_ratCast] at hnon
    simp [Complex.sub_re] at hnon
    linarith
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hgt
    have hreal : (((q : CAlg) - x : CAlg) : ℂ).im = 0 := by
      simp [Complex.sub_im, hx]
    have hpos : 0 ≤ (((q : CAlg) - x : CAlg) : ℂ).re := by
      simp [Complex.sub_re, le_of_lt hq]
    have hnon := re_nonneg s hs ((q : CAlg) - x) hreal hpos
    rw [map_sub, map_ratCast] at hnon
    simp [Complex.sub_re] at hnon
    linarith

noncomputable def cI : CAlg :=
  ⟨Complex.I, mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (n := 2) (by norm_num) (by
      rw [Complex.I_sq]
      exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg))⟩

noncomputable def cRe (z : CAlg) : CAlg := (z + cConj z) / 2
noncomputable def cIm (z : CAlg) : CAlg := (z - cConj z) / (2 * cI)

theorem cRe_coe (z : CAlg) : (cRe z : ℂ) = ((z : ℂ).re : ℂ) := by
  change ((z : ℂ) + (cConj z : ℂ)) / 2 = _
  rw [cConj_coe, Complex.re_eq_add_conj]

theorem cIm_coe (z : CAlg) : (cIm z : ℂ) = ((z : ℂ).im : ℂ) := by
  change ((z : ℂ) - (cConj z : ℂ)) / (2 * Complex.I) = _
  rw [cConj_coe, Complex.im_eq_sub_conj]

theorem c_decompose (z : CAlg) : cRe z + cIm z * cI = z := by
  apply Subtype.ext
  change (cRe z : ℂ) + (cIm z : ℂ) * Complex.I = (z : ℂ)
  rw [cRe_coe, cIm_coe, Complex.re_add_im]

theorem exists_nonreal_image : ∃ x : CAlg, ∃ t : CAlg ≃ₐ[ℚ] CAlg,
    (x : ℂ).im = 0 ∧ (t x : ℂ).im ≠ 0 := by
  let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3)
  have hr : r ^ 3 = 2 := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrc : (r : ℂ) ^ 3 = 2 := by exact_mod_cast hr
  let x : CAlg := ⟨(r : ℂ), mem_algebraicClosure_iff.mpr
    (IsAlgebraic.of_pow (n := 3) (by norm_num) (by
      rw [hrc]
      exact isAlgebraic_ratCast ℚ (2 : ℚ)))⟩
  have hx : x ^ 3 = 2 := Subtype.ext hrc
  have hirr : Irrational r := by dsimp [r]; norm_num
  by_contra h
  have hfix : ∀ t : CAlg ≃ₐ[ℚ] CAlg, t x = x := by
    intro t
    have ht : (t x : ℂ).im = 0 := by
      by_contra hne
      exact h ⟨x, t, by simp [x], hne⟩
    have hpow := congrArg (fun a : CAlg => (a : ℂ)) (congrArg t hx)
    simp only [map_pow, map_ofNat] at hpow
    change (t x : ℂ) ^ 3 = 2 at hpow
    have hre : ((t x : ℂ).re : ℂ) = (t x : ℂ) :=
      Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr ht)
    rw [← hre, ← Complex.ofReal_pow] at hpow
    have hre' : (t x : ℂ).re ^ 3 = r ^ 3 := by
      rw [hr]
      exact_mod_cast hpow
    have heq := (Odd.pow_injective (show Odd 3 by decide)) hre'
    exact Subtype.ext (by rw [← hre, heq])
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hfix
  have hqr := congrArg (fun a : CAlg => (a : ℂ).re) hq
  have hq' : (q : ℝ) = r := by
    simpa [x, Algebra.algebraMap_eq_smul_one] using hqr
  exact hirr ⟨q, hq'⟩

theorem complex_center_trivial (s : CAlg ≃ₐ[ℚ] CAlg)
    (hs : s ∈ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg)) : s = 1 := by
  have hR (z : CAlg) : s (cRe z) = cRe z :=
    fixes_real s hs _ (by simp [cRe_coe])
  have hI (z : CAlg) : s (cIm z) = cIm z :=
    fixes_real s hs _ (by simp [cIm_coe])
  obtain ⟨x, t, hx, ht⟩ := exists_nonreal_image
  have heq : s (t x) = t x := by
    have h := congrArg (fun f : CAlg ≃ₐ[ℚ] CAlg => f x)
      (Subgroup.mem_center_iff.mp hs t)
    change t (s x) = s (t x) at h
    rw [fixes_real s hs x hx] at h
    exact h.symm
  have hne : cIm (t x) ≠ 0 := by
    intro he
    apply ht
    have h := congrArg (fun a : CAlg => (a : ℂ).re) he
    simpa [cIm_coe] using h
  have hsi : s cI = cI := by
    have h := congrArg s (c_decompose (t x))
    rw [map_add, map_mul, hR, hI, heq] at h
    have h' := h.trans (c_decompose (t x)).symm
    exact mul_left_cancel₀ hne (add_left_cancel h')
  apply AlgEquiv.ext
  intro z
  change s z = z
  calc
    s z = s (cRe z + cIm z * cI) := congrArg s (c_decompose z).symm
    _ = cRe z + cIm z * cI := by rw [map_add, map_mul, hR, hI, hsi]
    _ = z := c_decompose z

theorem abs_center_trivial {A : Type} [Field A] [Algebra ℚ A] [IsAlgClosure ℚ A]
    (s : A ≃ₐ[ℚ] A) (hs : s ∈ Subgroup.center (A ≃ₐ[ℚ] A)) : s = 1 := by
  let e := (IsAlgClosure.equiv ℚ A CAlg).autCongr
  have h : e s ∈ Subgroup.center (CAlg ≃ₐ[ℚ] CAlg) := by
    rw [Subgroup.mem_center_iff]
    intro t
    obtain ⟨t', rfl⟩ := e.surjective t
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hs t']
  apply e.injective
  rw [map_one, complex_center_trivial _ h]

theorem upper_trivial {A : Type} [Field A] [Algebra ℚ A] [IsAlgClosure ℚ A] (n : ℕ) :
    Subgroup.upperCentralSeries (A ≃ₐ[ℚ] A) n = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply le_antisymm _ bot_le
    intro s hs
    rw [Subgroup.mem_bot]
    apply abs_center_trivial s
    rw [Subgroup.mem_center_iff]
    intro t
    have h := Subgroup.mem_upperCentralSeries_succ_iff.mp hs t
    rw [ih, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h
    exact h.symm

end OMA.Aux_mo_329807

theorem OMA.solution : type_of% @OMA.S_mo_329807.main := by
  intro A _ _ _ n
  dsimp only
  have hl := OMA.Aux_mo_329807.fixed_lower (A := A) n
  have hd := OMA.Aux_mo_329807.fixed_derived (A := A) n
  have hu := OMA.Aux_mo_329807.upper_trivial (A := A) n
  refine ⟨hl, ?_, hd, ?_, hu, ?_⟩
  · rw [← hl, OMA.Aux_mo_329807.fixing_closure]
  · rw [← hd, OMA.Aux_mo_329807.fixing_closure]
  · rw [hu, IntermediateField.fixedField_bot]
