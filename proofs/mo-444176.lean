import OMAStatements.S_mo_444176

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped OMA.S_mo_444176
open OMA.S_mo_444176

private theorem coordinates_adjoin {n : ℕ} (weights : Fin (n + 1) → ℕ) :
    Algebra.adjoin (weightedGrading weights 0) (Set.range (coordinate (n := n))) = ⊤ := by
  suffices h : ∀ p : MvPolynomial (Fin (n + 1)) ℂ,
      p ∈ Algebra.adjoin (weightedGrading weights 0) (Set.range (coordinate (n := n))) from
    top_unique fun p _ ↦ h p
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact Subalgebra.algebraMap_mem _
      (⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C weights c⟩ : weightedGrading weights 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

private theorem fractions_generate {n : ℕ} (weights : Fin (n + 1) → ℕ)
    (positive : ∀ j, 0 < weights j) (i : Fin (n + 1)) :
    Subring.closure (Set.range (chartConstant weights i) ∪ monomialFractions weights i) = ⊤ := by
  have hconstants : Set.range (chartConstant weights i) =
      Set.range (algebraMap (weightedGrading weights 0) (Away (weightedGrading weights) (coordinate i))) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C weights c⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      have hp := MvPolynomial.IsWeightedHomogeneous.weightedHomogeneousComponent_same p.property
      rw [MvPolynomial.weightedHomogeneousComponent_zero _ (fun j ↦ (positive j).ne')] at hp
      exact ⟨MvPolynomial.coeff 0 p.val, congrArg (algebraMap (weightedGrading weights 0) _)
        (Subtype.ext hp)⟩
  rw [hconstants, ← Algebra.adjoin_eq_ring_closure]
  have h : Algebra.adjoin (weightedGrading weights 0) (monomialFractions weights i) = ⊤ :=
    Away.adjoin_mk_prod_pow_eq_top (coordinate_degree weights i) (Fin (n + 1)) coordinate
      (coordinates_adjoin weights) weights (coordinate_degree weights)
  rw [h]
  rfl

private theorem closure_image_eq_range {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {s : Set A} (h : Subring.closure s = ⊤) :
    Subring.closure (f '' s) = f.range := by
  rw [← f.map_closure, h]
  ext x
  simp [Subring.mem_map]

private theorem chart_closure_iff {n : ℕ} (weights : Fin (n + 1) → ℕ)
    (positive : ∀ j, 0 < weights j) (i : Fin (n + 1)) {Z : Scheme} (ψ : Z ⟶ weightedProjective weights) :
    Subring.closure (chartPullback weights i (positive i) ψ ''
      (Set.range (chartConstant weights i) ∪ monomialFractions weights i)) = ⊤ ↔
      Function.Surjective (ψ ∣_ coordinateOpen weights i).appTop := by
  rw [closure_image_eq_range _ (fractions_generate weights positive i), RingHom.range_eq_top]
  let e := Proj.basicOpenIsoAway (weightedGrading weights) (coordinate i)
    (coordinate_degree weights i) (positive i) ≪≫ (coordinateOpen weights i).topIso.symm
  change Function.Surjective ((ψ ∣_ coordinateOpen weights i).appTop ∘ e.hom) ↔ _
  exact Function.Surjective.of_comp_iff _ e.commRingCatIsoToRingEquiv.surjective

theorem OMA.solution : type_of% @OMA.S_mo_444176.main := by
  intro n weights positive Z ψ
  have cover : ⨆ i, coordinateOpen weights i = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (weightedGrading weights) coordinate
      (fun i ↦ ⟨weights i, coordinate_degree weights i⟩) (coordinates_adjoin weights)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _ cover]
  apply forall_congr'
  intro i
  let : IsAffine (coordinateOpen weights i).toScheme :=
    Proj.isAffineOpen_basicOpen _ _ (coordinate_degree weights i) (positive i)
  constructor
  · intro h
    let := h
    obtain ⟨affine, surjective⟩ :=
      IsClosedImmersion.isAffine_surjective_of_isAffine (ψ ∣_ coordinateOpen weights i)
    exact ⟨affine, (chart_closure_iff weights positive i ψ).mpr surjective⟩
  · rintro ⟨affine, generates⟩
    let := affine
    exact IsClosedImmersion.of_surjective_of_isAffine (ψ ∣_ coordinateOpen weights i)
      ((chart_closure_iff weights positive i ψ).mp generates)
