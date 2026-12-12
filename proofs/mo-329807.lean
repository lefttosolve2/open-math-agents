import OMAStatements.S_mo_329807

open Polynomial
open scoped commutatorElement

namespace OMA.MO329807

variable {A : Type} [Field A] [Algebra ℚ A] [algClosure : IsAlgClosure ℚ A]

include algClosure

noncomputable local instance : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ

local instance : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ A).injective

local instance (E : IntermediateField ℚ A) : Algebra ℚ E := E.algebra'

local instance (E : FiniteGaloisIntermediateField ℚ A) : IsGalois ℚ E.toIntermediateField :=
  E.isGalois

private abbrev AutQ (K : Type) [Field K] [Algebra ℚ K] := K ≃ₐ[ℚ] K

private noncomputable def emb : A →ₐ[ℚ] ℂ := IsAlgClosed.lift

private theorem exists_preimage (z : ℂ) (hz : IsIntegral ℚ z) :
    ∃ x : A, (emb (A := A)) x = z := by
  let : IsAlgClosed (emb (A := A)).fieldRange := IsAlgClosed.of_ringEquiv A _ (emb (A := A)).equivFieldRange.toRingEquiv
  exact (emb (A := A)).mem_fieldRange.mp
    (hz.mem_intermediateField_of_minpoly_splits (IsAlgClosed.splits _))

private noncomputable def conjHom : ℂ →ₐ[ℚ] ℂ :=
  (Complex.conjAe.restrictScalars ℚ).toAlgHom

private noncomputable def conjugation : (AutQ A) := by
  let f : A →ₐ[ℚ] (emb (A := A)).fieldRange :=
    (conjHom.comp (emb (A := A))).codRestrict (emb (A := A)).fieldRange.toSubalgebra fun x =>
      (emb (A := A)).mem_fieldRange.mpr (exists_preimage (A := A) _ (((Algebra.IsIntegral.isIntegral x).map (emb (A := A))).map conjHom))
  exact AlgEquiv.ofBijective ((emb (A := A)).equivFieldRange.symm.toAlgHom.comp f)
    (IsAlgClosure.isAlgebraic.algHom_bijective₂ _ (AlgHom.id ℚ A)).1

private theorem emb_conjugation (x : A) :
    (emb (A := A)) (conjugation x) = (starRingEnd ℂ) ((emb (A := A)) x) := by
  change (emb (A := A)) ((emb (A := A)).equivFieldRange.symm _) = _
  rw [← show (((emb (A := A)).equivFieldRange ((emb (A := A)).equivFieldRange.symm _)) : ℂ) =
    (emb (A := A)) ((emb (A := A)).equivFieldRange.symm _) from rfl, AlgEquiv.apply_symm_apply]
  rfl

private theorem map_real_to_real (g : (AutQ A)) (hg : g ∈ Subgroup.center (AutQ A))
    (x : A) (hx : ((emb (A := A)) x).im = 0) : ((emb (A := A)) (g x)).im = 0 := by
  have hx' : conjugation x = x := by
    apply (emb (A := A)).injective
    change (emb (A := A)) (conjugation x) = (emb (A := A)) x
    rw [emb_conjugation]
    apply Complex.ext <;> simp [hx]
  have hc := congrArg (fun f : (AutQ A) => f x) ((Subgroup.mem_center_iff.mp hg) conjugation)
  change conjugation (g x) = g (conjugation x) at hc
  rw [hx'] at hc
  have he := congrArg (fun a : A => ((emb (A := A)) a).im) hc
  change ((emb (A := A)) (conjugation (g x))).im = _ at he
  rw [emb_conjugation, Complex.conj_im] at he
  linarith

private theorem map_nonnegative (g : (AutQ A)) (hg : g ∈ Subgroup.center (AutQ A))
    (x : A) (hx : ((emb (A := A)) x).im = 0) (hx₀ : 0 ≤ ((emb (A := A)) x).re) :
    0 ≤ ((emb (A := A)) (g x)).re := by
  obtain ⟨y, hsq⟩ := IsAlgClosed.exists_pow_nat_eq x (n := 2) (by decide)
  have hs := congrArg (emb (A := A)) hsq
  rw [map_pow] at hs
  have hre := congrArg Complex.re hs
  have him := congrArg Complex.im hs
  simp only [pow_two, Complex.mul_re] at hre
  simp only [pow_two, Complex.mul_im, hx] at him
  have hy₀ : ((emb (A := A)) y).im = 0 := by
    by_contra h
    have hr : ((emb (A := A)) y).re = 0 := by
      by_contra hh
      have hp := mul_ne_zero hh h
      apply hp
      nlinarith
    rw [hr] at hre
    nlinarith [sq_pos_of_ne_zero h]
  rw [← hsq, map_pow, map_pow, pow_two, Complex.mul_re, map_real_to_real g hg y hy₀]
  simpa [pow_two] using sq_nonneg ((emb (A := A)) (g y)).re

/-- A central automorphism fixes real algebraic elements because it preserves their rational cuts. -/
private theorem fixes_real (g : (AutQ A)) (hg : g ∈ Subgroup.center (AutQ A))
    (x : A) (hx : ((emb (A := A)) x).im = 0) : g x = x := by
  have hgx := map_real_to_real g hg x hx
  apply (emb (A := A)).injective
  apply Complex.ext
  · apply le_antisymm
    · by_contra! h
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
      have hq := map_nonnegative g hg (algebraMap ℚ A q - x) (by simp [hx]) (by
        simpa [sub_nonneg] using hq₁.le)
      simp only [map_sub, AlgEquiv.commutes, AlgHom.commutes, Complex.sub_re] at hq
      exact (not_le_of_gt hq₂) (by simpa using sub_nonneg.mp hq)
    · by_contra! h
      obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn h
      have hq := map_nonnegative g hg (x - algebraMap ℚ A q) (by simp [hx]) (by
        simpa [sub_nonneg] using hq₂.le)
      simp only [map_sub, AlgEquiv.commutes, AlgHom.commutes, Complex.sub_re] at hq
      exact (not_le_of_gt hq₁) (by simpa using sub_nonneg.mp hq)
  · simp [hx, hgx]

omit [Field A] [Algebra ℚ A] algClosure in
private theorem quadratic_irreducible : Irreducible (X ^ 2 - C 2 : ℚ[X]) := by
  have hroot : ∀ q : ℚ, ¬ IsRoot (X ^ 2 - C 2 : ℚ[X]) q := by
    intro q hq
    have hq₂ : (q : ℝ) ^ 2 = 2 := by exact_mod_cast (by
      simpa [Polynomial.IsRoot, sub_eq_zero] using hq : q ^ 2 = 2)
    have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    have h : (q : ℝ) = √2 ∨ (q : ℝ) = -√2 := sq_eq_sq_iff_eq_or_eq_neg.mp (hq₂.trans hs.symm)
    rcases h with h | h
    · exact irrational_sqrt_two ⟨q, h⟩
    · exact irrational_sqrt_two ⟨-q, by push_cast; linarith⟩
  have hd : (X ^ 2 - C 2 : ℚ[X]).natDegree = 2 := by
    exact natDegree_X_pow_sub_C
  exact irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) hroot

private theorem square_real_nonnegative (x : A) (hx : (((emb (A := A)) x) ^ 2).im = 0)
    (hx₀ : 0 ≤ (((emb (A := A)) x) ^ 2).re) : ((emb (A := A)) x).im = 0 := by
  simp only [pow_two, Complex.mul_re] at hx₀
  simp only [pow_two, Complex.mul_im] at hx
  by_contra h
  have hr : ((emb (A := A)) x).re = 0 := by
    by_contra hh
    have hp := mul_ne_zero hh h
    apply hp
    nlinarith
  rw [hr] at hx₀
  nlinarith [sq_pos_of_ne_zero h]

private theorem real_conjugation_iff (x : A) :
    conjugation x = x ↔ ((emb (A := A)) x).im = 0 := by
  constructor
  · intro h
    have he : ((starRingEnd ℂ) ((emb (A := A)) x)).im = ((emb (A := A)) x).im := by rw [← emb_conjugation, h]
    rw [Complex.conj_im] at he
    linarith
  · intro h
    apply (emb (A := A)).injective
    change (emb (A := A)) (conjugation x) = (emb (A := A)) x
    rw [emb_conjugation]
    apply Complex.ext <;> simp [h]

/-- A square root of `1 + √2` is real and has a nonreal conjugate. -/
private theorem exists_nonreal_conjugate :
    ∃ (τ : (AutQ A)) (y : A), ((emb (A := A)) y).im = 0 ∧ ((emb (A := A)) (τ y)).im ≠ 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
  have hsC : ((↑(√2 : ℝ) : ℂ)) ^ 2 = 2 := by exact_mod_cast hs
  have hInt : IsIntegral ℚ (↑(√2 : ℝ) : ℂ) := by
    refine ⟨X ^ 2 - C 2, monic_X_pow_sub_C _ (by decide), ?_⟩
    simp [hsC]
  obtain ⟨x, hx⟩ := exists_preimage (A := A) _ hInt
  have hxₐ : x ^ 2 = 2 := by
    apply (emb (A := A)).injective
    change (emb (A := A)) (x ^ 2) = (emb (A := A)) 2
    rw [map_pow, hx, hsC, map_ofNat (emb (A := A)) 2]
  have hmin : minpoly ℚ x = X ^ 2 - C 2 := by
    have h := minpoly.eq_of_irreducible (x := x) quadratic_irreducible (by simp [hxₐ])
    simpa [(monic_X_pow_sub_C (2 : ℚ) (by decide : (2 : ℕ) ≠ 0)).leadingCoeff] using h.symm
  have hroot : aeval (-x) (minpoly ℚ x) = 0 := by rw [hmin]; simp [hxₐ]
  obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic x) hroot
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (1 + x) (n := 2) (by decide)
  have he : ((emb (A := A)) y) ^ 2 = 1 + (↑(√2 : ℝ) : ℂ) := by
    simpa [hx] using congrArg (emb (A := A)) hy
  have hey : ((emb (A := A)) y).im = 0 := square_real_nonnegative y (by simp [he]) (by
    simp [he, add_nonneg, Real.sqrt_nonneg])
  refine ⟨τ, y, hey, fun h => ?_⟩
  have heτ : ((emb (A := A)) (τ y)) ^ 2 = 1 - (↑(√2 : ℝ) : ℂ) := by
    simpa [hτ, hx, sub_eq_add_neg] using congrArg (fun z => (emb (A := A)) (τ z)) hy
  have hr := congrArg Complex.re heτ
  simp only [pow_two, Complex.mul_re, h, mul_zero, sub_zero, Complex.sub_re,
    Complex.one_re, Complex.ofReal_re] at hr
  nlinarith [Real.sqrt_nonneg (2 : ℝ), sq_nonneg ((emb (A := A)) (τ y)).re]

private theorem center_eq_bot : Subgroup.center (AutQ A) = ⊥ := by
  refine bot_unique fun g hg => ?_
  change g = 1
  obtain ⟨τ, y, hy, hτy⟩ := exists_nonreal_conjugate (A := A)
  let z := τ y
  have hz : conjugation z ≠ z := fun h => hτy (real_conjugation_iff z |>.mp h)
  have hgz : g z = z := by
    have hc := congrArg (fun f : (AutQ A) => f y) ((Subgroup.mem_center_iff.mp hg) τ)
    change τ (g y) = g (τ y) at hc
    rwa [fixes_real g hg y hy, eq_comm] at hc
  have hgz' : g (conjugation z) = conjugation z := by
    have hc := congrArg (fun f : (AutQ A) => f z) ((Subgroup.mem_center_iff.mp hg) conjugation)
    change conjugation (g z) = g (conjugation z) at hc
    rwa [hgz, eq_comm] at hc
  ext x
  change g x = x
  let s := (x - conjugation x) / (z - conjugation z)
  have con_invol (w : A) : conjugation (conjugation w) = w := by
    apply (emb (A := A)).injective
    change (emb (A := A)) (conjugation (conjugation w)) = (emb (A := A)) w
    rw [emb_conjugation, emb_conjugation]
    simp
  have hs : conjugation s = s := by
    dsimp [s]
    rw [map_div₀, map_sub, map_sub, con_invol, con_invol]
    calc
      _ = -(x - conjugation x) / -(z - conjugation z) := by congr 1 <;> ring
      _ = _ := neg_div_neg_eq _ _
  have hxAdd : g (x + conjugation x) = x + conjugation x := by
    apply fixes_real g hg
    apply (real_conjugation_iff _).mp
    rw [map_add, con_invol, add_comm]
  have hxSub : g (x - conjugation x) = x - conjugation x := by
    have h := fixes_real g hg s ((real_conjugation_iff s).mp hs)
    have hz₀ : z - conjugation z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    dsimp [s] at h
    rw [map_div₀, map_sub, map_sub, hgz, hgz'] at h
    have h' := congrArg (fun t => t * (z - conjugation z)) h
    simpa [hz₀] using h'
  rw [map_add] at hxAdd
  rw [map_sub] at hxSub
  have h : 2 * (g x - x) = 0 := by linear_combination hxAdd + hxSub
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by norm_num))


open OMA.S_mo_329807

private theorem upper_eq_bot (n : ℕ) : Subgroup.upperCentralSeries (AutQ A) n = ⊥ := by
  induction n with
  | zero => exact Subgroup.upperCentralSeries_zero (AutQ A)
  | succ n ih =>
    rw [← center_eq_bot (A := A)]
    ext g
    rw [Subgroup.mem_upperCentralSeries_succ_iff, ih]
    change (∀ y : (AutQ A), ⁅g, y⁆ = 1) ↔ g ∈ Subgroup.center (AutQ A)
    rw [Subgroup.mem_center_iff]
    exact ⟨fun h y => (commutatorElement_eq_one_iff_mul_comm.mp (h y)).symm,
      fun h y => commutatorElement_eq_one_iff_mul_comm.mpr (h y).symm⟩

omit [Field A] [Algebra ℚ A] algClosure in
private theorem hasAbelianSeries_iff {H : Type} [Group H] (n : ℕ) :
    HasAbelianSeries H n ↔ derivedSeries H n = ⊥ := by
  constructor
  · rintro ⟨S, hZero, hEnd, _, hStep⟩
    have hle : ∀ i, derivedSeries H i ≤ S i := by
      intro i
      induction i with
      | zero => rw [hZero]; exact le_top
      | succ i ih =>
        rw [derivedSeries_succ]
        exact (Subgroup.commutator_mono ih ih).trans (hStep i)
    exact bot_unique (hEnd ▸ hle n)
  · intro h
    exact ⟨derivedSeries H, derivedSeries_zero H, h, derivedSeries_antitone H,
      fun i => (derivedSeries_succ H i).symm.le⟩

/-- Taking a fixed field only depends on the Krull closure of the subgroup. -/
private theorem fixingSubgroup_fixedField_eq_closure (H : Subgroup (AutQ A)) :
    (IntermediateField.fixedField H).fixingSubgroup = H.topologicalClosure := by
  have h₁ : H ≤ (IntermediateField.fixedField H).fixingSubgroup :=
    (IntermediateField.le_iff_le _ _).mp le_rfl
  have h₂ := H.topologicalClosure_minimal h₁
    (InfiniteGalois.fixingSubgroup_isClosed (IntermediateField.fixedField H))
  have hEq : IntermediateField.fixedField H = IntermediateField.fixedField H.topologicalClosure :=
    le_antisymm ((IntermediateField.le_iff_le _ _).mpr h₂)
      (IntermediateField.fixedField_le H.le_topologicalClosure)
  rw [hEq]
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩

/-- Every element of a Galois fixed field belongs to a finite Galois subextension. -/
private theorem fixedField_eq_compositum (H : Subgroup (AutQ A)) [H.Normal] :
    IntermediateField.fixedField H =
      ⨆ E : FiniteGaloisIntermediateField ℚ A,
        ⨆ _ : H.map (AlgEquiv.restrictNormalHom E) = ⊥, E.toIntermediateField := by
  let F := IntermediateField.fixedField H
  have below_iff (E : FiniteGaloisIntermediateField ℚ A) :
      E.toIntermediateField ≤ F ↔ H.map (AlgEquiv.restrictNormalHom E) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, IntermediateField.restrictNormalHom_ker E.toIntermediateField]
    exact IntermediateField.le_iff_le _ _
  refine le_antisymm ?_ (iSup_le fun E => iSup_le fun he => (below_iff E).mpr he)
  intro x hx
  have : F.fixingSubgroup.Normal := by
    rw [fixingSubgroup_fixedField_eq_closure]
    constructor
    intro y hy g
    have hc : Continuous (fun t : (AutQ A) => g * t * g⁻¹) := by fun_prop
    have hsub : (H : Set (AutQ A)) ⊆ (fun t : (AutQ A) => g * t * g⁻¹) ⁻¹' (H.topologicalClosure : Set (AutQ A)) :=
      fun t ht => H.le_topologicalClosure ((inferInstance : H.Normal).conj_mem t ht g)
    exact closure_minimal hsub (H.isClosed_topologicalClosure.preimage hc) hy
  have : IsGalois ℚ F := (InfiniteGalois.normal_iff_isGalois F).mp inferInstance
  let E := FiniteGaloisIntermediateField.adjoin ℚ ({x} : Set A)
  have hEF : E.toIntermediateField ≤ F :=
    IntermediateField.normalClosure_le_iff_of_normal.mpr
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx))
  let P (J : FiniteGaloisIntermediateField ℚ A) :=
    H.map (AlgEquiv.restrictNormalHom J) = ⊥
  have hE : E.toIntermediateField ≤
      ⨆ J : FiniteGaloisIntermediateField ℚ A, ⨆ _ : P J, J.toIntermediateField :=
    (le_iSup (fun _ : P E => E.toIntermediateField) ((below_iff E).mp hEF)).trans
      (le_iSup (fun J => ⨆ _ : P J, J.toIntermediateField) E)
  exact hE (FiniteGaloisIntermediateField.subset_adjoin ℚ {x} rfl)

private theorem lower_eq_tower (n : ℕ) :
    IntermediateField.fixedField ((⊤ : Subgroup (AutQ A)).lowerCentralSeries n) =
      nilpotentTower A n := by
  rw [fixedField_eq_compositum, nilpotentTower]
  congr 1
  funext E
  have h := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) A
  have hMap : ((⊤ : Subgroup (AutQ A)).lowerCentralSeries n).map
      (AlgEquiv.restrictNormalHom E) = (⊤ : Subgroup (E ≃ₐ[ℚ] E)).lowerCentralSeries n := by
    rw [Subgroup.map_lowerCentralSeries, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top_of_surjective _ h]
  simp only [hMap, Subgroup.lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top]

private theorem derived_eq_tower (n : ℕ) :
    IntermediateField.fixedField (derivedSeries (AutQ A) n) = solvableTower A n := by
  rw [fixedField_eq_compositum, solvableTower]
  congr 1
  funext E
  rw [map_derivedSeries_eq (AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) A),
    ← hasAbelianSeries_iff]

private theorem complete_solution (n : ℕ) :
    let L := (⊤ : Subgroup (AutQ A)).lowerCentralSeries n
    let D := derivedSeries (AutQ A) n
    IntermediateField.fixedField L = nilpotentTower A n ∧
    (nilpotentTower A n).fixingSubgroup = L.topologicalClosure ∧
    IntermediateField.fixedField D = solvableTower A n ∧
    (solvableTower A n).fixingSubgroup = D.topologicalClosure ∧
    Subgroup.upperCentralSeries (AutQ A) n = ⊥ ∧
    IntermediateField.fixedField (Subgroup.upperCentralSeries (AutQ A) n) = ⊤ := by
  dsimp only
  refine ⟨lower_eq_tower n, ?_, derived_eq_tower n, ?_, upper_eq_bot n, ?_⟩
  · rw [← lower_eq_tower]
    exact fixingSubgroup_fixedField_eq_closure _
  · rw [← derived_eq_tower]
    exact fixingSubgroup_fixedField_eq_closure _
  · rw [upper_eq_bot, IntermediateField.fixedField_bot]

end OMA.MO329807

theorem OMA.solution : type_of% @OMA.S_mo_329807.main := by
  intros
  apply OMA.MO329807.complete_solution
