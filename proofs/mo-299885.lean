import OMAStatements.S_mo_299885

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

noncomputable section

namespace Mo299885Projective

universe u

local instance lineGrading (R : Type*) [CommRing R] :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) R) :=
  MvPolynomial.gradedAlgebra

variable (R : Type u) [CommRing R]

open OMA.S_mo_299885

abbrev x₀ : MvPolynomial (Fin 2) R := MvPolynomial.X 0

abbrev x₁ : MvPolynomial (Fin 2) R := MvPolynomial.X 1

theorem x₀_mem : x₀ R ∈ projectiveLineGrading R 1 := MvPolynomial.isHomogeneous_X R (0 : Fin 2)

theorem x₁_mem : x₁ R ∈ projectiveLineGrading R 1 := MvPolynomial.isHomogeneous_X R (1 : Fin 2)

variable {R}

variable {B : Type u} [CommRing B] [Algebra R B]

def evaluate (w : B) : MvPolynomial (Fin 2) R →+* B :=
  MvPolynomial.eval₂Hom (algebraMap R B) (fun i ↦ if i = 0 then 1 else w)

theorem evaluate_x₀ (w : B) : evaluate w (x₀ R) = 1 := by
  simp [evaluate, x₀]

def chartMap (w : B) : Away (projectiveLineGrading R) (x₀ R) →+* B :=
  (Localization.awayLift (evaluate w) (x₀ R)
      (isUnit_iff_exists_inv.mpr ⟨1, by simp [evaluate_x₀]⟩)).comp
    (algebraMap _ (Localization.Away (x₀ R)))

theorem chartMap_mk (w : B) (n : ℕ) (f : MvPolynomial (Fin 2) R)
    (hf : f ∈ projectiveLineGrading R (n • 1)) :
    chartMap w (Away.mk (projectiveLineGrading R) (x₀_mem R) n f hf) = evaluate w f := by
  change Localization.awayLift (evaluate w) (x₀ R)
      (isUnit_iff_exists_inv.mpr ⟨1, by simp [evaluate_x₀]⟩)
      ((Away.mk (projectiveLineGrading R) (x₀_mem R) n f hf).val) = _
  rw [Away.val_mk, Localization.awayLift_mk (evaluate w) (x₀ R) f 1
    (by simp [evaluate_x₀]) n]
  simp only [one_pow, mul_one]

set_option maxHeartbeats 1500000 in
theorem chartMap_const (w : B) (c : projectiveLineGrading R 0) :
    chartMap w (fromZeroRingHom (projectiveLineGrading R) (.powers (x₀ R)) c) =
      algebraMap R B ((lineConstants R).symm c) := by
  obtain ⟨r, rfl⟩ := (lineConstants R).surjective c
  rw [RingEquiv.symm_apply_apply]
  have hf : MvPolynomial.C r ∈ projectiveLineGrading R (0 • 1) := by
    rw [zero_smul]
    exact MvPolynomial.isHomogeneous_C (Fin 2) r
  change chartMap w (Away.mk (projectiveLineGrading R) (x₀_mem R) 0 (MvPolynomial.C r) hf) = _
  exact (chartMap_mk (R := R) w 0 (MvPolynomial.C r) hf).trans (by simp [evaluate])

theorem chartMap_x₁ (w : B) :
    chartMap w (Away.mk (projectiveLineGrading R) (x₀_mem R) 1 (x₁ R) (by simpa using x₁_mem R)) = w := by
  rw [chartMap_mk]
  simp only [evaluate, x₁, MvPolynomial.eval₂Hom_X']
  exact if_neg (by decide)

theorem chartMap_surj (w : B)
    (h : ∀ b : B, ∃ r s : R, b = algebraMap R B r + algebraMap R B s * w) :
    Function.Surjective (chartMap (R := R) w) := by
  intro b
  obtain ⟨r, s, rfl⟩ := h b
  let c := fromZeroRingHom (projectiveLineGrading R) (.powers (x₀ R))
  refine ⟨c (lineConstants R r) + c (lineConstants R s) *
      Away.mk (projectiveLineGrading R) (x₀_mem R) 1 (x₁ R) (by simpa using x₁_mem R), ?_⟩
  simp only [map_add, map_mul, c, chartMap_const (R := R),
    chartMap_x₁ (R := R), RingEquiv.symm_apply_apply]

set_option maxHeartbeats 1500000 in
theorem projective [Module.Finite R B] (w : B)
    (h : ∀ b : B, ∃ r s : R, b = algebraMap R B r + algebraMap R B s * w) :
    ∃ j : Spec (.of B) ⟶ Proj (projectiveLineGrading R), IsClosedImmersion j ∧
      j ≫ projectiveLineOver R = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  let ψ := CommRingCat.ofHom (chartMap (R := R) w)
  let j := Spec.map ψ ≫ Proj.awayι (projectiveLineGrading R) (x₀ R) (x₀_mem R) (by decide)
  have hj : j ≫ Proj.toSpecZero (projectiveLineGrading R) =
      Spec.map (CommRingCat.ofHom ((algebraMap R B).comp (lineConstants R).symm.toRingHom)) := by
    dsimp only [j]
    rw [Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext (chartMap_const (R := R) w)
  have : IsFinite (j ≫ Proj.toSpecZero (projectiveLineGrading R)) := by
    rw [hj, IsFinite.SpecMap_iff]
    exact (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite R B)).comp
      (RingHom.Finite.of_surjective _ (lineConstants R).symm.surjective)
  have : IsClosedImmersion (Spec.map ψ) :=
    IsClosedImmersion.spec_of_surjective ψ (chartMap_surj w h)
  have : Mono j := by dsimp only [j]; infer_instance
  refine ⟨j, (IsClosedImmersion.iff_isFinite_and_mono j).mpr
    ⟨IsFinite.of_comp j (Proj.toSpecZero (projectiveLineGrading R)), inferInstance⟩, ?_⟩
  rw [projectiveLineOver, ← Category.assoc, hj, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change algebraMap R B ((lineConstants R).symm (lineConstants R c)) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem quadraticProjective (a b : R) :
    ∃ j : Spec (.of (QuadraticAlgebra R a b)) ⟶ Proj (projectiveLineGrading R), IsClosedImmersion j ∧
      j ≫ projectiveLineOver R = Spec.map (CommRingCat.ofHom (algebraMap R (QuadraticAlgebra R a b))) := by
  refine projective QuadraticAlgebra.omega ?_
  rintro ⟨r, s⟩
  exact ⟨r, s, by simpa only [Algebra.smul_def] using
    (QuadraticAlgebra.mk_eq_add_smul_omega (a := a) (b := b) r s)⟩

end Mo299885Projective

end
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace Mo299885Fibers

noncomputable section


universe u

abbrev Model (R : Type u) [CommRing R] (b : R) := QuadraticAlgebra R 0 b

variable {R : Type u} [CommRing R]

/-- The map on the affine chart sending the target coordinate to a multiple of the source
coordinate. The source parameter is one, so its two sections are disjoint. -/
def compare (π : R) : Model R π →ₐ[R] Model R 1 :=
  QuadraticAlgebra.lift ⟨π • QuadraticAlgebra.omega, by
    apply QuadraticAlgebra.ext <;> simp [Algebra.smul_def]⟩

@[simp]
lemma compare_omega (π : R) :
    compare π QuadraticAlgebra.omega = π • QuadraticAlgebra.omega := by
  simp [compare]

abbrev structureMap (b : R) :
    Spec (CommRingCat.of (Model R b)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Model R b)))

def modelMap (π : R) :
    Spec (CommRingCat.of (Model R 1)) ⟶ Spec (CommRingCat.of (Model R π)) :=
  Spec.map (CommRingCat.ofHom (compare π).toRingHom)

lemma modelMap_over (π : R) : modelMap π ≫ structureMap π = structureMap (1 : R) := by
  rw [modelMap, structureMap, structureMap, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (compare π).commutes

section BaseChange

variable {K : Type u} [CommRing K] [Algebra R K]

abbrev baseMap : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

def mapOnPullbacks (π : R) {T : Scheme} (g : T ⟶ Spec (CommRingCat.of R)) :
    pullback (structureMap (1 : R)) g ⟶ pullback (structureMap π) g :=
  pullback.lift (pullback.fst _ _ ≫ modelMap π) (pullback.snd _ _) (by
    rw [Category.assoc, modelMap_over, pullback.condition])

abbrev baseChangedMap (π : R) :
    pullback (structureMap (1 : R)) (baseMap (K := K)) ⟶
      pullback (structureMap π) (baseMap (K := K)) :=
  mapOnPullbacks π baseMap

def sectionMap (b : R) (x : K) (hx : x * x = (0 : R) • 1 + b • x) :
    Spec (CommRingCat.of K) ⟶ pullback (structureMap b) (baseMap (K := K)) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (QuadraticAlgebra.lift (A := K)
    (a := (0 : R)) (b := b) ⟨x, hx⟩).toRingHom)) (𝟙 _) (by
      rw [Category.id_comp, structureMap, baseMap, ← Spec.map_comp]
      congr 1
      ext r
      exact (QuadraticAlgebra.lift (A := K) (a := (0 : R)) (b := b) ⟨x, hx⟩).commutes r)

theorem generic_sections (π : R) (hp : algebraMap R K π ≠ 0) :
    ∃ s₀ s₁ : Spec (CommRingCat.of K) ⟶
        pullback (structureMap (1 : R)) (baseMap (K := K)),
      s₀ ≫ pullback.snd _ _ = 𝟙 _ ∧ s₁ ≫ pullback.snd _ _ = 𝟙 _ ∧
        s₀ ≫ baseChangedMap (K := K) π ≠ s₁ ≫ baseChangedMap (K := K) π := by
  let s₀ := sectionMap (K := K) (1 : R) 0 (by simp)
  let s₁ := sectionMap (K := K) (1 : R) 1 (by simp)
  refine ⟨s₀, s₁, pullback.lift_snd .., pullback.lift_snd .., ?_⟩
  intro he
  have hfst := congrArg (fun f => f ≫ pullback.fst (structureMap π) (baseMap (K := K))) he
  simp only [baseChangedMap, mapOnPullbacks, s₀, s₁, sectionMap, Category.assoc, pullback.lift_fst_assoc,
    pullback.lift_fst, modelMap, ← Spec.map_comp] at hfst
  have h := Spec.map_injective hfst
  have hw := congrArg (fun f : CommRingCat.of (Model R π) ⟶ CommRingCat.of K =>
    f.hom QuadraticAlgebra.omega) h
  have hzero : (0 : K) = algebraMap R K π := by
    simpa [Algebra.smul_def] using hw
  exact hp hzero.symm

theorem special_factors (π : R) (hp : algebraMap R K π = 0) :
    ∃ s : Spec (CommRingCat.of K) ⟶ pullback (structureMap π) (baseMap (K := K)),
      s ≫ pullback.snd _ _ = 𝟙 _ ∧
        baseChangedMap (K := K) π = pullback.snd _ _ ≫ s := by
  let evaluate : Model R π →ₐ[R] K := QuadraticAlgebra.lift ⟨0, by simp⟩
  refine ⟨sectionMap (K := K) π 0 (by simp), pullback.lift_snd .., ?_⟩
  let e : pullback (structureMap (1 : R)) (baseMap (K := K)) ≅
      Spec (CommRingCat.of (K ⊗[R] Model R 1)) :=
    pullbackSymmetry _ _ ≪≫ pullbackSpecIso R K (Model R 1)
  let left : K →ₐ[R] K ⊗[R] Model R 1 := Algebra.TensorProduct.includeLeft
  let right : Model R 1 →ₐ[R] K ⊗[R] Model R 1 := Algebra.TensorProduct.includeRight
  have hc : left.comp evaluate = right.comp (compare π) := by
    apply QuadraticAlgebra.algHom_ext
    have hz : π • (1 : K) = 0 := by simp [Algebra.smul_def, hp]
    have he : evaluate QuadraticAlgebra.omega = 0 := by simp [evaluate]
    simp only [AlgHom.comp_apply, he, map_zero, compare_omega, right,
      Algebra.TensorProduct.includeRight_apply]
    rw [← TensorProduct.smul_tmul, hz, TensorProduct.zero_tmul]
  have hleft : e.inv ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom right.toRingHom) := by
    dsimp only [e, Iso.trans_inv]
    rw [Category.assoc, pullbackSymmetry_inv_comp_fst]
    exact pullbackSpecIso_inv_snd R K (Model R 1)
  have hright : e.inv ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom left.toRingHom) := by
    dsimp only [e, Iso.trans_inv]
    rw [Category.assoc, pullbackSymmetry_inv_comp_snd]
    exact pullbackSpecIso_inv_fst R K (Model R 1)
  rw [← cancel_epi e.inv]
  apply pullback.hom_ext
  · simp only [Category.assoc, baseChangedMap, mapOnPullbacks, pullback.lift_fst, sectionMap]
    rw [← Category.assoc, hleft, ← Category.assoc, hright, modelMap, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun f : Model R π →ₐ[R] K ⊗[R] Model R 1 =>
      Spec.map (CommRingCat.ofHom f.toRingHom)) hc.symm
  · simp only [baseChangedMap, mapOnPullbacks, sectionMap, Category.assoc, pullback.lift_snd, Category.comp_id]

end BaseChange

section CanonicalFibers

abbrev baseScheme (R : Type u) [CommRing R] : Scheme := Spec (CommRingCat.of R)

abbrev residueAlg (p : PrimeSpectrum R) :
    Algebra R ((baseScheme R).residueField p) :=
  (((Scheme.Spec.residueFieldIso (CommRingCat.of R) p).inv).hom.comp
    (algebraMap R p.asIdeal.ResidueField)).toAlgebra

lemma baseMap_residue (p : baseScheme R) :
    letI := residueAlg p
    baseMap (K := (baseScheme R).residueField p) = (baseScheme R).fromSpecResidueField p := by
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp] <;> rfl

lemma residueAlg_eq_zero (p : PrimeSpectrum R) (π : R) :
    letI := residueAlg p
    algebraMap R ((baseScheme R).residueField p) π = 0 ↔ π ∈ p.asIdeal := by
  let e := Scheme.Spec.residueFieldIso (CommRingCat.of R) p
  change e.inv.hom (algebraMap R p.asIdeal.ResidueField π) = 0 ↔ π ∈ p.asIdeal
  rw [← map_zero e.inv.hom,
    (ConcreteCategory.bijective_of_isIso e.inv).injective.eq_iff,
    Ideal.algebraMap_residueField_eq_zero]

def canonicalMap (π : R) (p : baseScheme R) :
    (structureMap (1 : R)).fiber p ⟶ (structureMap π).fiber p :=
  mapOnPullbacks π ((baseScheme R).fromSpecResidueField p)

theorem canonical_special (π : R) (p : baseScheme R) (hp : π ∈ p.asIdeal) :
    ∃ s : Spec ((baseScheme R).residueField p) ⟶ (structureMap π).fiber p,
      s ≫ (structureMap π).fiberToSpecResidueField p = 𝟙 _ ∧
      canonicalMap π p = (structureMap (1 : R)).fiberToSpecResidueField p ≫ s := by
  letI := residueAlg p
  let P (g : Spec ((baseScheme R).residueField p) ⟶ baseScheme R) : Prop :=
    ∃ s : Spec ((baseScheme R).residueField p) ⟶ pullback (structureMap π) g,
      s ≫ pullback.snd _ _ = 𝟙 _ ∧ mapOnPullbacks π g = pullback.snd _ _ ≫ s
  change P ((baseScheme R).fromSpecResidueField p)
  rw [← baseMap_residue p]
  exact special_factors (K := (baseScheme R).residueField p) π ((residueAlg_eq_zero p π).2 hp)

theorem canonical_generic (π : R) (p : baseScheme R) (hp : π ∉ p.asIdeal) :
    ∃ s₀ s₁ : Spec ((baseScheme R).residueField p) ⟶ (structureMap (1 : R)).fiber p,
      s₀ ≫ (structureMap (1 : R)).fiberToSpecResidueField p = 𝟙 _ ∧
      s₁ ≫ (structureMap (1 : R)).fiberToSpecResidueField p = 𝟙 _ ∧
      s₀ ≫ canonicalMap π p ≠ s₁ ≫ canonicalMap π p := by
  letI := residueAlg p
  let P (g : Spec ((baseScheme R).residueField p) ⟶ baseScheme R) : Prop :=
    ∃ s₀ s₁ : Spec ((baseScheme R).residueField p) ⟶ pullback (structureMap (1 : R)) g,
      s₀ ≫ pullback.snd _ _ = 𝟙 _ ∧ s₁ ≫ pullback.snd _ _ = 𝟙 _ ∧
      s₀ ≫ mapOnPullbacks π g ≠ s₁ ≫ mapOnPullbacks π g
  change P ((baseScheme R).fromSpecResidueField p)
  rw [← baseMap_residue p]
  exact generic_sections (K := (baseScheme R).residueField p) π
    (fun h ↦ hp ((residueAlg_eq_zero p π).1 h))

end CanonicalFibers

end

end Mo299885Fibers

open AlgebraicGeometry CategoryTheory Limits
open OMA.S_mo_299885

noncomputable section

/-- The projective counterexample on the generic and special scheme-theoretic fibers. -/
theorem OMA.solution : type_of% @OMA.S_mo_299885.main := by
  change ProjectiveSpecializationCounterexample
  let p : R := PowerSeries.X
  obtain ⟨iX, hiX, hX⟩ := Mo299885Projective.quadraticProjective (R := R) 0 1
  obtain ⟨iY, hiY, hY⟩ := Mo299885Projective.quadraticProjective (R := R) 0 p
  have hX' : iX ≫ projectiveLineOver R = Mo299885Fibers.structureMap (1 : R) := hX
  have hY' : iY ≫ projectiveLineOver R = Mo299885Fibers.structureMap p := hY
  refine ⟨inferInstance, _, _, iX, iY, Mo299885Fibers.modelMap p, hiX, hiY, ?_⟩
  rw [hX', hY']
  have fiberMap_eq (q : Base) :
      fiberMap (Mo299885Fibers.modelMap_over p) q = Mo299885Fibers.canonicalMap p q := rfl
  refine ⟨Mo299885Fibers.modelMap_over p, ?_, ?_⟩
  · simp only [fiberMap_eq]
    exact Mo299885Fibers.canonical_generic p generic (by
        change (PowerSeries.X : R) ∉ (⊥ : Ideal R)
        simpa only [Ideal.mem_bot] using (PowerSeries.X_ne_zero (R := ℚ)))
  · simp only [fiberMap_eq]
    exact Mo299885Fibers.canonical_special p special (by
        change (PowerSeries.X : R) ∈ IsLocalRing.maximalIdeal R
        rw [PowerSeries.maximalIdeal_eq_span_X]
        exact Ideal.subset_span (Set.mem_singleton _))

end
