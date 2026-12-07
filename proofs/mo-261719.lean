import OMAStatements.S_mo_261719

noncomputable section

namespace MO261719

section Coefficients

variable {A S : Type*} [CommRing A] [CommRing S]

/-- The iterated polynomial ring with coordinates, from outermost to innermost, `x,y,z`. -/
abbrev ThreeCoordinates (A : Type*) [CommRing A] := Polynomial (Polynomial (Polynomial A))

/-- The coefficient inclusion into the iterated polynomial ring. -/
def coefficientEmbedding : A →+* ThreeCoordinates A :=
  Polynomial.C.comp (Polynomial.C.comp Polynomial.C)

/-- Specialization at the origin in the three polynomial coordinates. -/
def specializeXYZ : ThreeCoordinates A →+* A :=
  Polynomial.constantCoeff.comp (Polynomial.constantCoeff.comp Polynomial.constantCoeff)

theorem factor_through_specializeXYZ (q : ThreeCoordinates A →+* S)
    (hx : q Polynomial.X = 0)
    (hy : q (Polynomial.C Polynomial.X) = 0)
    (hz : q (Polynomial.C (Polynomial.C Polynomial.X)) = 0) :
    q = (q.comp coefficientEmbedding).comp specializeXYZ := by
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · ext a
        simp [coefficientEmbedding, specializeXYZ]
      · simpa [coefficientEmbedding, specializeXYZ] using hz
    · simpa [coefficientEmbedding, specializeXYZ] using hy
  · simpa [coefficientEmbedding, specializeXYZ] using hx

variable {I : Type*}

private theorem coefficient_relations_vanish (q : ThreeCoordinates A →+* S) (f : I → A)
    (hf : ∀ i, q (coefficientEmbedding (f i)) = 0) :
    ∀ a ∈ Ideal.span (Set.range f), (q.comp coefficientEmbedding) a = 0 := by
  change Ideal.span (Set.range f) ≤ RingHom.ker (q.comp coefficientEmbedding)
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hf i

/-- A map vanishing on the given coefficient relations induces a map on the coefficient quotient. -/
def descendCoefficients (q : ThreeCoordinates A →+* S) (f : I → A)
    (hf : ∀ i, q (coefficientEmbedding (f i)) = 0) :
    (A ⧸ Ideal.span (Set.range f)) →+* S :=
  Ideal.Quotient.lift _ (q.comp coefficientEmbedding) (coefficient_relations_vanish q f hf)

@[simp]
theorem descendCoefficients_mk (q : ThreeCoordinates A →+* S) (f : I → A)
    (hf : ∀ i, q (coefficientEmbedding (f i)) = 0) (a : A) :
    descendCoefficients q f hf (Ideal.Quotient.mk _ a) = q (coefficientEmbedding a) := rfl

theorem factor_through_coefficient_quotient (q : ThreeCoordinates A →+* S) (f : I → A)
    (hx : q Polynomial.X = 0)
    (hy : q (Polynomial.C Polynomial.X) = 0)
    (hz : q (Polynomial.C (Polynomial.C Polynomial.X)) = 0)
    (hf : ∀ i, q (coefficientEmbedding (f i)) = 0) :
    q = (descendCoefficients q f hf).comp
      ((Ideal.Quotient.mk (Ideal.span (Set.range f))).comp specializeXYZ) := by
  rw [← RingHom.comp_assoc]
  exact factor_through_specializeXYZ q hx hy hz

end Coefficients

end MO261719

open scoped BigOperators

namespace Mo261719

section Pairing

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def row (w : ι → R) : (ι → R) →ₗ[R] R where
  toFun a := w ⬝ᵥ a
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' r a := dotProduct_smul r w a

@[simp]
theorem row_apply (w a : ι → R) : row w a = w ⬝ᵥ a := rfl

def pairing (w : ι → R) : (ι → R) →ₗ[R] Module.Dual R (LinearMap.ker (row w)) where
  toFun v := (row v).comp (LinearMap.ker (row w)).subtype
  map_add' u v := by
    ext a
    exact add_dotProduct _ _ _
  map_smul' r v := by
    ext a
    exact smul_dotProduct _ _ _

@[simp]
theorem pairing_apply (w v : ι → R) (a : LinearMap.ker (row w)) :
    pairing w v a = v ⬝ᵥ (a : ι → R) := rfl

def pairRelation (w : ι → R) (i j : ι) : LinearMap.ker (row w) :=
  ⟨w i • Pi.single j 1 - w j • Pi.single i 1, by
    change w ⬝ᵥ (w i • Pi.single j 1 - w j • Pi.single i 1) = 0
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul,
      dotProduct_single_one, dotProduct_single_one]
    change w i * w j - w j * w i = 0
    ring⟩

@[simp]
theorem pairing_pairRelation (w v : ι → R) (i j : ι) :
    pairing w v (pairRelation w i j) = w i * v j - w j * v i := by
  change v ⬝ᵥ (w i • Pi.single j 1 - w j • Pi.single i 1) = _
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_single_one, dotProduct_single_one]
  rfl

theorem pairRelation_triangle (w : ι → R) (i j k : ι) :
    w j • pairRelation w i k - w k • pairRelation w i j = w i • pairRelation w j k := by
  apply Subtype.ext
  funext s
  change w j * (w i * (Pi.single k 1 : ι → R) s - w k * (Pi.single i 1 : ι → R) s) -
    w k * (w i * (Pi.single j 1 : ι → R) s - w j * (Pi.single i 1 : ι → R) s) =
      w i * (w j * (Pi.single k 1 : ι → R) s - w k * (Pi.single j 1 : ι → R) s)
  ring

theorem sum_pairRelation (w : ι → R) (i : ι) (a : LinearMap.ker (row w)) :
    (∑ j, (a : ι → R) j • pairRelation w i j) = w i • a := by
  apply Subtype.ext
  funext s
  have ha : (∑ j, w j * (a : ι → R) j) = 0 := a.property
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    pairRelation, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  trans w i * (∑ j, (a : ι → R) j * (Pi.single j 1 : ι → R) s) -
      (∑ j, w j * (a : ι → R) j) * (Pi.single i 1 : ι → R) s
  · rw [Finset.mul_sum, Finset.sum_mul]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring
  · rw [ha, zero_mul, sub_zero]
    congr 1
    rw [Finset.sum_eq_single s]
    · simp
    · intro j hj hjs
      simp [Pi.single_eq_of_ne hjs.symm]
    · simp

end Pairing

section Polynomial

open Polynomial

variable {S ι : Type*} [CommRing S] [IsDomain S] [Fintype ι] [DecidableEq ι]

theorem pairing_ker (w : ι → S[X]) (i j : ι) (y : S)
    (hX : w i = Polynomial.X) (hy : w j = Polynomial.C y) (hy0 : y ≠ 0) :
    LinearMap.ker (pairing w) = Submodule.span S[X] {w} := by
  ext v
  constructor
  · intro hv
    rw [LinearMap.mem_ker] at hv
    have hrel (k : ι) : Polynomial.X * v k = w k * v i := by
      have hk : pairing w v (pairRelation w i k) = 0 :=
        DFunLike.congr_fun hv (pairRelation w i k)
      simpa only [pairing_pairRelation, hX, sub_eq_zero] using hk
    have hc : (v i).coeff 0 = 0 := by
      have hk := congrArg Polynomial.constantCoeff (hrel j)
      rw [map_mul, map_mul] at hk
      have hk' : y * (v i).coeff 0 = 0 := by
        simpa [hy, Polynomial.constantCoeff_apply, eq_comm] using hk
      exact (mul_eq_zero.mp hk').resolve_left hy0
    obtain ⟨a, ha⟩ := Polynomial.X_dvd_iff.mpr hc
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    funext k
    change a * w k = v k
    apply mul_left_cancel₀ Polynomial.X_ne_zero
    rw [hrel k, ha]
    ring
  · intro hv
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro b
    have hb : w ⬝ᵥ (b : ι → S[X]) = 0 := b.property
    simp [hb]

theorem pairing_surjective (w : ι → S[X]) (i j k : ι) (y z : S)
    (hX : w i = Polynomial.X) (hy : w j = Polynomial.C y)
    (hz : w k = Polynomial.C z) (hy0 : y ≠ 0)
    (hyz : ∀ a b : S, z * a = y * b → y ∣ a) :
    Function.Surjective (pairing w) := by
  intro φ
  let t (l : ι) : S[X] := φ (pairRelation w i l)
  have htri (l m : ι) :
      w l * t m - w m * t l = Polynomial.X * φ (pairRelation w l m) := by
    simpa [t, hX] using congrArg (fun a => φ a) (pairRelation_triangle w i l m)
  have hcc (l m : ι) :
      (w l).coeff 0 * (t m).coeff 0 = (w m).coeff 0 * (t l).coeff 0 := by
    have hh := congrArg Polynomial.constantCoeff (htri l m)
    rw [map_sub, map_mul, map_mul, map_mul] at hh
    simpa [Polynomial.constantCoeff_apply, sub_eq_zero] using hh
  have hyz' : z * (t j).coeff 0 = y * (t k).coeff 0 := by
    simpa [hy, hz] using hcc k j
  obtain ⟨c, hc⟩ := hyz _ _ hyz'
  have ht (l : ι) : (t l).coeff 0 = c * (w l).coeff 0 := by
    have h := hcc j l
    rw [hy, Polynomial.coeff_C_zero, hc] at h
    apply mul_left_cancel₀ hy0
    linear_combination h
  have hp (l : ι) : Polynomial.X ∣ t l - Polynomial.C c * w l := by
    apply Polynomial.X_dvd_iff.mpr
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, ht, sub_self]
  choose a ha using hp
  let v (l : ι) : S[X] := if l = i then -Polynomial.C c else a l
  have hv (l : ι) : pairing w v (pairRelation w i l) = t l := by
    rw [pairing_pairRelation, hX]
    by_cases hl : l = i
    · subst l
      have hs : pairRelation w i i = 0 := by
        apply Subtype.ext
        change w i • Pi.single i 1 - w i • Pi.single i 1 = 0
        exact sub_self _
      rw [← hX, sub_self]
      simp [t, hs]
    · simp only [v, if_pos rfl, if_neg hl]
      linear_combination -(ha l)
  refine ⟨v, ?_⟩
  apply LinearMap.ext
  intro b
  apply mul_left_cancel₀ Polynomial.X_ne_zero
  rw [← hX]
  change (w i) • (pairing w v b) = (w i) • φ b
  rw [← map_smul, ← map_smul, ← sum_pairRelation w i b, map_sum, map_sum]
  exact Finset.sum_congr rfl fun l _ => by
    rw [map_smul, map_smul, hv]

noncomputable def dualBlockEquiv
    (w : ι → S[X]) (i j k : ι) (y z : S)
    (hX : w i = Polynomial.X) (hy : w j = Polynomial.C y)
    (hz : w k = Polynomial.C z) (hy0 : y ≠ 0)
    (hyz : ∀ a b : S, z * a = y * b → y ∣ a) :
    ((ι → S[X]) ⧸ Submodule.span S[X] {w}) ≃ₗ[S[X]] Module.Dual S[X] (LinearMap.ker (row w)) :=
  (Submodule.quotEquivOfEq _ _ (pairing_ker w i j y hX hy hy0).symm).trans
    ((pairing w).quotKerEquivOfSurjective (pairing_surjective w i j k y z hX hy hz hy0 hyz))

@[simp]
theorem dualBlockEquiv_apply_mk
    (w : ι → S[X]) (i j k : ι) (y z : S)
    (hX : w i = Polynomial.X) (hy : w j = Polynomial.C y)
    (hz : w k = Polynomial.C z) (hy0 : y ≠ 0)
    (hyz : ∀ a b : S, z * a = y * b → y ∣ a)
    (v : ι → S[X]) (b : LinearMap.ker (row w)) :
    dualBlockEquiv w i j k y z hX hy hz hy0 hyz (Submodule.Quotient.mk v) b =
      v ⬝ᵥ (b : ι → S[X]) := by
  simp [dualBlockEquiv]

theorem outerX_dvd_of_innerX_mul_eq {D : Type*} [CommRing D] [IsDomain D]
    (a b : D[X][X]) (h : Polynomial.C Polynomial.X * a = Polynomial.X * b) :
    Polynomial.X ∣ a := by
  apply Polynomial.X_dvd_iff.mpr
  have hc := congrArg Polynomial.constantCoeff h
  rw [map_mul, map_mul] at hc
  have he : (Polynomial.X : D[X]) * a.coeff 0 = 0 := by
    simpa [Polynomial.constantCoeff_apply] using hc
  exact (mul_eq_zero.mp he).resolve_left Polynomial.X_ne_zero

noncomputable def triplePolynomialDualBlock
    {D : Type*} [CommRing D] [IsDomain D]
    (w : ι → D[X][X][X]) (i j k : ι)
    (hx : w i = Polynomial.X) (hy : w j = Polynomial.C Polynomial.X)
    (hz : w k = Polynomial.C (Polynomial.C Polynomial.X)) :=
  dualBlockEquiv (S := D[X][X]) w i j k Polynomial.X (Polynomial.C Polynomial.X) hx hy hz
    Polynomial.X_ne_zero outerX_dvd_of_innerX_mul_eq

end Polynomial
end Mo261719

open scoped BigOperators

namespace Mo261719

section Family

variable {R J : Type*} {I : J → Type*} [CommRing R] [Fintype J] [DecidableEq J]

/-- The relation map for a family of independent blocks. -/
def columns (w : ∀ j, I j → R) : (J → R) →ₗ[R] (∀ j, I j → R) :=
  LinearMap.pi fun j => ((LinearMap.proj j : (J → R) →ₗ[R] R).smulRight (w j))

@[simp]
theorem columns_apply (w : ∀ j, I j → R) (a : J → R) (j : J) (i : I j) :
    columns w a j i = a j * w j i := rfl

theorem range_columns_eq_pi (w : ∀ j, I j → R) :
    LinearMap.range (columns w) =
      Submodule.pi Set.univ (fun j => Submodule.span R {w j}) := by
  ext v
  rw [Submodule.mem_pi]
  constructor
  · rintro ⟨a, rfl⟩ j _
    exact Submodule.mem_span_singleton.mpr ⟨a j, rfl⟩
  · intro hv
    have hw (j : J) : ∃ a : R, a • w j = v j :=
      Submodule.mem_span_singleton.mp (hv j (Set.mem_univ j))
    choose a h using hw
    exact ⟨a, funext h⟩

theorem columns_single_one (w : ∀ j, I j → R) (j : J) :
    columns w (Pi.single j (1 : R)) = Pi.single j (w j) := by
  funext k i
  rw [columns_apply]
  by_cases hk : k = j
  · subst k
    simp
  · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk]
    exact zero_mul _

theorem columns_eq_sum (w : ∀ j, I j → R) (a : J → R) :
    columns w a = ∑ j, a j • Pi.single j (w j) := by
  funext k i
  simp only [columns_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  symm
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj.symm]
    exact mul_zero _
  · simp

/-- The canonical relation submodule is generated by the individual columns. -/
theorem range_columns_eq_span (w : ∀ j, I j → R) :
    LinearMap.range (columns w) =
      Submodule.span R (Set.range fun j => (Pi.single j (w j) : ∀ j, I j → R)) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    rw [columns_eq_sum]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j (1 : R), columns_single_one w j⟩

variable {K : J → Type*} [∀ j, AddCommGroup (K j)] [∀ j, Module R (K j)]

/-- The block quotient and product dual are identified by summing the given block pairings. -/
noncomputable def familyDualEquiv (w : ∀ j, I j → R)
    (duals : ∀ j, ((I j → R) ⧸ Submodule.span R {w j}) ≃ₗ[R] Module.Dual R (K j)) :
    ((∀ j, I j → R) ⧸ LinearMap.range (columns w)) ≃ₗ[R] Module.Dual R (∀ j, K j) :=
  (Submodule.quotEquivOfEq _ _ (range_columns_eq_pi w)).trans
    ((Submodule.quotientPi (fun j => Submodule.span R {w j})).trans
      ((LinearEquiv.piCongrRight duals).trans (LinearMap.lsum R K R)))

@[simp]
theorem familyDualEquiv_apply_mk (w : ∀ j, I j → R)
    (duals : ∀ j, ((I j → R) ⧸ Submodule.span R {w j}) ≃ₗ[R] Module.Dual R (K j))
    (v : ∀ j, I j → R) (b : ∀ j, K j) :
    familyDualEquiv w duals (Submodule.Quotient.mk v) b =
      ∑ j, duals j (Submodule.Quotient.mk (v j)) (b j) := by
  have h :
      Submodule.quotientPi (fun j => Submodule.span R {w j}) (Submodule.Quotient.mk v) =
        fun j => Submodule.Quotient.mk (v j) := rfl
  simp only [familyDualEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk, h,
    LinearEquiv.piCongrRight_apply, LinearMap.lsum_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

end Family

end Mo261719

open AlgebraicGeometry CategoryTheory Opposite

namespace MO261719

noncomputable section AffineRelative

universe u

variable (R : CommRingCat.{u}) (M : Type u) [AddCommGroup M] [Module R M]

/-- The relative spectrum of the symmetric algebra of an affine module. -/
def affineSymmetricSpec : Over (Spec R) :=
  (algSpec R).obj (op (CommAlgCat.of R (SymmetricAlgebra R M)))

theorem affineSymmetricSpec_left :
    (affineSymmetricSpec R M).left = Spec (CommRingCat.of (SymmetricAlgebra R M)) := rfl

theorem affineSymmetricSpec_hom :
    (affineSymmetricSpec R M).hom =
      Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M))) :=
  algSpec_obj_hom _

/-- The representing property holds for every test scheme over the affine base. -/
def affineSymmetricSpecHomEquiv (T : Over (Spec R)) :
    (T ⟶ affineSymmetricSpec R M) ≃ (M →ₗ[R] ((algΓ R).obj T).unop) := by
  let A := CommAlgCat.of R (SymmetricAlgebra R M)
  let B := ((algΓ R).obj T).unop
  let bundle : (A ⟶ B) ≃ (SymmetricAlgebra R M →ₐ[R] B) :=
    ⟨fun f => CommAlgCat.Hom.hom f, fun f => CommAlgCat.ofHom f,
      fun f => CommAlgCat.ofHom_hom f, fun f => CommAlgCat.hom_ofHom f⟩
  exact ((algΓAlgSpecAdjunction R).homEquiv T (op A)).symm.trans
    ((CategoryTheory.opEquiv ((algΓ R).obj T) (op A)).trans
      (bundle.trans SymmetricAlgebra.lift.symm))

theorem principalOpen_range (r : R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).opensRange =
      PrimeSpectrum.basicOpen r :=
  Scheme.Hom.opensRange_localizationAway r

theorem smoothPolynomialProjection (ι : Type u) [Finite ι] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial ι R)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  change (algebraMap R (MvPolynomial ι R)).Smooth
  exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

end AffineRelative

end MO261719

open AlgebraicGeometry
open scoped AlgebraicGeometry

namespace MO261719

noncomputable section AffineDualLocal

universe u

variable {R : CommRingCat.{u}} (E : ModuleCat.{u} R) (r : R)

private abbrev basicRing (R : CommRingCat.{u}) (r : R) : CommRingCat.{u} :=
  Γ(Spec R, PrimeSpectrum.basicOpen r)

private abbrev basicSections (E : ModuleCat.{u} R) (r : R) : AddCommGrpCat.{u} :=
  Γ(tilde E, PrimeSpectrum.basicOpen r)

local instance basicRingAlgebra : Algebra R (basicRing R r) :=
  IsAffineOpen.instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpens
    (R := R) (U := PrimeSpectrum.basicOpen r)

local instance basicRingIsLocalization : IsLocalization.Away r (basicRing R r) :=
  IsAffineOpen.instAwayCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpensBasicOpen
    (R := R) (f := r)

local instance basicSectionsBaseModule : Module R (basicSections E r) :=
  Scheme.Modules.instModuleCarrierCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecAbPresheafOp
    (M := tilde E) (U := PrimeSpectrum.basicOpen r)

local instance basicSectionsModule : Module (basicRing R r) (basicSections E r) :=
  ((tilde E).val.obj (.op (PrimeSpectrum.basicOpen r))).isModule

local instance basicSectionsScalarTower :
    IsScalarTower R (basicRing R r) (basicSections E r) :=
  Scheme.Modules.instIsScalarTowerCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpensCarrierAbPresheaf
    (M := tilde E) (U := PrimeSpectrum.basicOpen r)

private abbrev affineBasicSectionsMap : E →ₗ[R] (basicSections E r) :=
  (tilde.toOpen E (PrimeSpectrum.basicOpen r)).hom

private instance affineBasicSectionsMap_localized :
    IsLocalizedModule (Submonoid.powers r) (affineBasicSectionsMap E r) := by
  change IsLocalizedModule.Away r (tilde.toOpen E (PrimeSpectrum.basicOpen r)).hom
  exact tilde.instAwayCarrierCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecModuleCatPresheafModulesSheafModulesSpecToSheafOpBasicOpenHomToOpen E r

/-- Torsion-freeness of the affine module gives torsion-freeness on principal opens. -/
theorem affineBasicTorsionFree [IsDomain R] [Module.IsTorsionFree R E] :
    Module.IsTorsionFree (basicRing R r) (basicSections E r) := by
  let _ : IsLocalizedModule (Submonoid.powers r) (affineBasicSectionsMap E r) :=
    affineBasicSectionsMap_localized E r
  exact IsLocalizedModule.isTorsionFree (A := (basicRing R r)) (affineBasicSectionsMap E r) (Submonoid.powers r)

/-- A linear functional on the affine module induces the corresponding functional on
the sections over the principal open. -/
def affineBasicDualMap :
    Module.Dual R E →ₗ[R] ((basicSections E r) →ₗ[(basicRing R r)] (basicRing R r)) :=
  IsLocalizedModule.mapExtendScalars (Submonoid.powers r)
    (affineBasicSectionsMap E r) (Algebra.linearMap R (basicRing R r)) (basicRing R r)

instance [Module.FinitePresentation R E] :
    IsLocalizedModule (Submonoid.powers r) (affineBasicDualMap E r) := by
  unfold affineBasicDualMap
  infer_instance

/-- Sections of the sheaf associated to the dual on a principal open are the
linear functionals on the sections of the original sheaf there. -/
def affineBasicDualEquiv [Module.FinitePresentation R E] :
    basicSections (ModuleCat.of R (Module.Dual R E)) r ≃ₗ[(basicRing R r)] ((basicSections E r) →ₗ[(basicRing R r)] (basicRing R r)) :=
  let _ : IsLocalizedModule (Submonoid.powers r) (affineBasicSectionsMap (ModuleCat.of R (Module.Dual R E)) r) :=
    affineBasicSectionsMap_localized (ModuleCat.of R (Module.Dual R E)) r
  (IsLocalizedModule.linearEquiv (Submonoid.powers r)
    (affineBasicSectionsMap (ModuleCat.of R (Module.Dual R E)) r) (affineBasicDualMap E r)).extendScalarsOfIsLocalization
      (Submonoid.powers r) (basicRing R r)

/-- The equivalence localizes the original evaluation pairing. -/
theorem affineBasicDualEquiv_toOpen [Module.FinitePresentation R E]
    (φ : Module.Dual R E) (e : E) :
    affineBasicDualEquiv E r ((tilde.toOpen (ModuleCat.of R (Module.Dual R E)) (PrimeSpectrum.basicOpen r)).hom φ)
      ((tilde.toOpen E (PrimeSpectrum.basicOpen r)).hom e) = algebraMap R (basicRing R r) (φ e) := by
  let _ : IsLocalizedModule (Submonoid.powers r) (affineBasicSectionsMap (ModuleCat.of R (Module.Dual R E)) r) :=
    affineBasicSectionsMap_localized (ModuleCat.of R (Module.Dual R E)) r
  change IsLocalizedModule.linearEquiv (Submonoid.powers r)
    (affineBasicSectionsMap (ModuleCat.of R (Module.Dual R E)) r) (affineBasicDualMap E r) (affineBasicSectionsMap (ModuleCat.of R (Module.Dual R E)) r φ)
      (affineBasicSectionsMap E r e) = _
  rw [IsLocalizedModule.linearEquiv_apply]
  simp [affineBasicDualMap, IsLocalizedModule.mapExtendScalars_apply_apply]

end AffineDualLocal

end MO261719

open Module

namespace MO261719

noncomputable section

section Presentation

variable {R F I : Type*} [CommRing R] [AddCommGroup F] [Module R F]

private noncomputable def equations (basis : Basis I R F) (relations : Submodule R F) :
    Ideal (MvPolynomial I R) :=
  Ideal.span (Set.range fun relation : relations =>
    Basis.constr basis R MvPolynomial.X (relation : F))

private noncomputable def generators (basis : Basis I R F) (relations : Submodule R F) :
    MvPolynomial I R →ₐ[R] SymmetricAlgebra R (F ⧸ relations) :=
  MvPolynomial.aeval fun i => SymmetricAlgebra.ι R _ (relations.mkQ (basis i))

private lemma generators_relations (basis : Basis I R F) (relations : Submodule R F) :
    (generators basis relations).toLinearMap.comp (Basis.constr basis R MvPolynomial.X) =
      (SymmetricAlgebra.ι R _).comp relations.mkQ := by
  apply basis.ext
  intro i
  simp [generators]

private noncomputable def presentation (basis : Basis I R F) (relations : Submodule R F) :
    SymmetricAlgebra R (F ⧸ relations) ≃ₐ[R] MvPolynomial I R ⧸ equations basis relations := by
  let quotient := Ideal.Quotient.mkₐ R (equations basis relations)
  let linear : F →ₗ[R] MvPolynomial I R ⧸ equations basis relations :=
    quotient.toLinearMap.comp (Basis.constr basis R MvPolynomial.X)
  have kills : relations ≤ LinearMap.ker linear := by
    intro x hx
    change Ideal.Quotient.mk (equations basis relations)
      (Basis.constr basis R MvPolynomial.X x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨⟨x, hx⟩, rfl⟩)
  let forward := SymmetricAlgebra.lift (relations.liftQ linear kills)
  have vanishes : ∀ a ∈ equations basis relations, generators basis relations a = 0 := by
    change equations basis relations ≤ RingHom.ker (generators basis relations).toRingHom
    apply Ideal.span_le.mpr
    rintro a ⟨⟨a, ha⟩, rfl⟩
    change ((generators basis relations).toLinearMap.comp
      (Basis.constr basis R MvPolynomial.X)) a = 0
    rw [generators_relations]
    change SymmetricAlgebra.ι R (F ⧸ relations) (Submodule.Quotient.mk a) = 0
    have hmk : (Submodule.Quotient.mk a : F ⧸ relations) = 0 :=
      (Submodule.Quotient.mk_eq_zero relations).2 ha
    rw [hmk, map_zero]
  let backward := Ideal.Quotient.liftₐ (equations basis relations) (generators basis relations)
    vanishes
  have backward_quotient : backward.comp quotient = generators basis relations :=
    Ideal.Quotient.liftₐ_comp _ _ _
  have forward_generators : forward.comp (generators basis relations) = quotient := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [forward, generators, linear, Submodule.mkQ_apply]
  refine AlgEquiv.ofAlgHom forward backward ?_ ?_
  · apply Ideal.Quotient.algHom_ext R
    change (forward.comp backward).comp quotient =
      (AlgHom.id R (MvPolynomial I R ⧸ equations basis relations)).comp quotient
    rw [AlgHom.comp_assoc, backward_quotient, forward_generators, AlgHom.id_comp]
  · apply SymmetricAlgebra.algHom_ext
    apply relations.linearMap_qext
    apply basis.ext
    intro i
    have hi := AlgHom.congr_fun backward_quotient (MvPolynomial.X i)
    simpa [forward, generators, linear, Submodule.mkQ_apply] using hi

private theorem equations_span {J : Type*} (basis : Basis I R F) (columns : J → F) :
    equations basis (Submodule.span R (Set.range columns)) =
      Ideal.span (Set.range fun j => Basis.constr basis R MvPolynomial.X (columns j)) := by
  let L : F →ₗ[R] MvPolynomial I R := Basis.constr basis R MvPolynomial.X
  let target : Ideal (MvPolynomial I R) := Ideal.span (Set.range fun j => L (columns j))
  have inTarget : Submodule.span R (Set.range columns) ≤
      (target.restrictScalars R).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, rfl⟩
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact inTarget hx
  · rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨⟨columns j, Submodule.subset_span ⟨j, rfl⟩⟩, rfl⟩

end Presentation

section Elimination

open Matrix

private theorem equations_on_open {P J I : Type*} [CommRing P] [Fintype J] [DecidableEq J]
    (U : Matrix J J P) (x : J → P) (b : I → J → P) (t f : I → P)
    (unitDet : IsUnit U.det) (unitT : ∀ i, IsUnit (t i)) :
    Ideal.span (Set.range (U *ᵥ x) ∪ Set.range (fun i => b i ⬝ᵥ x + t i * f i)) =
      Ideal.span (Set.range x ∪ Set.range f) := by
  let relations := Ideal.span
    (Set.range (U *ᵥ x) ∪ Set.range (fun i => b i ⬝ᵥ x + t i * f i))
  let simplified := Ideal.span (Set.range x ∪ Set.range f)
  change relations = simplified
  refine le_antisymm ?_ ?_
  · let q := Ideal.Quotient.mk simplified
    have xZero (j : J) : q (x j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
    have fZero (i : I) : q (f i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
    apply Ideal.span_le.mpr
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q ((U *ᵥ x) j) = 0
      simp [Matrix.mulVec, dotProduct, xZero]
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (b i ⬝ᵥ x + t i * f i) = 0
      simp [dotProduct, xZero, fZero]
  · let q := Ideal.Quotient.mk relations
    have mappedDet : IsUnit (U.map q).det := q.map_det U ▸ unitDet.map q
    have killsMatrix : U.map q *ᵥ (q ∘ x) = 0 := by
      ext j
      rw [← q.map_mulVec U x j]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
    have xZero : q ∘ x = 0 :=
      Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero
        mappedDet.mem_nonZeroDivisors killsMatrix
    apply Ideal.span_le.mpr
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun xZero j)
    · apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hi : q (b i ⬝ᵥ x + t i * f i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
      have productZero : q (t i) * q (f i) = 0 := by
        simpa only [map_add, map_mul, q.map_dotProduct, xZero, dotProduct_zero, zero_add] using hi
      have ht := (unitT i).map q
      exact (mem_nonZeroDivisors_iff_left.mp ht.mem_nonZeroDivisors) _ productZero

end Elimination

section Chart

open Matrix Polynomial

private abbrev Base (A : Type*) [CommRing A] := Polynomial (Polynomial (Polynomial A))

private abbrev Fiber (m : ℕ) := (Fin 3 × Fin 3) ⊕ (Fin m × (Fin 3 ⊕ Unit))

local instance chartBaseRing {A : Type*} [CommRing A] :
    CommRing (Base A) := @Polynomial.commRing (Polynomial (Polynomial A))
  (@Polynomial.commRing (Polynomial A) (@Polynomial.commRing A ‹CommRing A›))

local instance chartPolynomialRing {A : Type*} [CommRing A] {m : ℕ} :
    CommRing (MvPolynomial (Fiber m) (Base A)) :=
  AddMonoidAlgebra.commRing

private def baseC (A : Type*) [CommRing A] : A →+* Base A :=
  Polynomial.C.comp (Polynomial.C.comp Polynomial.C)

private def baseOrigin (A : Type*) [CommRing A] : Base A →+* A :=
  constantCoeff.comp (constantCoeff.comp constantCoeff)

private def baseCoords (A : Type*) [CommRing A] : Fin 3 → Base A :=
  ![Polynomial.X, Polynomial.C Polynomial.X, Polynomial.C (Polynomial.C Polynomial.X)]

private lemma origin_coords (A : Type*) [CommRing A] (i : Fin 3) :
    baseOrigin A (baseCoords A i) = 0 := by
  fin_cases i <;> simp [baseOrigin, baseCoords]

private lemma origin_C (A : Type*) [CommRing A] (a : A) :
    baseOrigin A (baseC A a) = a := by simp [baseOrigin, baseC]

private def fiberMatrix (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fiber m) R) :=
  Matrix.of fun i j => MvPolynomial.X (.inl (i, j))

private def fiberRow (R : Type*) [CommRing R] {m : ℕ} (i : Fin m) :
    Fin 3 → MvPolynomial (Fiber m) R :=
  fun j => MvPolynomial.X (.inr (i, .inl j))

private def lastCoord (R : Type*) [CommRing R] {m : ℕ} (i : Fin m) :
    MvPolynomial (Fiber m) R :=
  MvPolynomial.X (.inr (i, .inr ()))

private noncomputable def openParameter (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fiber m) R :=
  (fiberMatrix R m).det * ∏ i : Fin m, lastCoord R i

private lemma map_openParameter {R S : Type*} [CommRing R] [CommRing S]
    (h : R →+* S) (m : ℕ) :
    MvPolynomial.map h (openParameter R m) = openParameter S m := by
  have matrixMap : (fiberMatrix R m).map (MvPolynomial.map h) = fiberMatrix S m := by
    ext i j
    simp [fiberMatrix]
  simp [openParameter, RingHom.map_det, matrixMap, lastCoord]

private def baseIdeal {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) : Ideal A :=
  Ideal.span (Set.range f)

private def eraseBase {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    Base A →+* A ⧸ baseIdeal f :=
  (Ideal.Quotient.mk (baseIdeal f)).comp (baseOrigin A)

private noncomputable def chartRelations {A : Type*} [CommRing A] {m : ℕ}
    (f : Fin m → A) : Ideal (MvPolynomial (Fiber m) (Base A)) :=
  Ideal.span
    (Set.range (fiberMatrix (Base A) m *ᵥ (MvPolynomial.C ∘ baseCoords A)) ∪
     Set.range (fun i =>
       fiberRow (Base A) i ⬝ᵥ (MvPolynomial.C ∘ baseCoords A) +
       lastCoord (Base A) i * MvPolynomial.C (baseC A (f i))))

private noncomputable def eraseQuotient {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    (MvPolynomial (Fiber m) (Base A) ⧸ chartRelations f) →+*
      MvPolynomial (Fiber m) (A ⧸ baseIdeal f) := by
  let g : MvPolynomial (Fiber m) (Base A) →+* MvPolynomial (Fiber m) (A ⧸ baseIdeal f) :=
    MvPolynomial.map (eraseBase f)
  refine Ideal.Quotient.lift (chartRelations f) g ?_
  change chartRelations f ≤ RingHom.ker g
  apply Ideal.span_le.mpr
  rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
  · change g ((fiberMatrix (Base A) m *ᵥ (MvPolynomial.C ∘ baseCoords A)) j) = 0
    simp [g, Matrix.mulVec, dotProduct, eraseBase, origin_coords]
  · change g (fiberRow (Base A) i ⬝ᵥ (MvPolynomial.C ∘ baseCoords A) +
       lastCoord (Base A) i * MvPolynomial.C (baseC A (f i))) = 0
    have hf : Ideal.Quotient.mk (baseIdeal f) (f i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    simp [g, dotProduct, eraseBase, origin_C, origin_coords, hf]

private lemma eraseQuotient_mk {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A)
    (v : MvPolynomial (Fiber m) (Base A)) :
    eraseQuotient f (Ideal.Quotient.mk _ v) = MvPolynomial.map (eraseBase f) v :=
  Ideal.Quotient.lift_mk _ _ _

private noncomputable def chartParameter {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    MvPolynomial (Fiber m) (Base A) ⧸ chartRelations f :=
  Ideal.Quotient.mk _ (openParameter (Base A) m)

private noncomputable def chartForward {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    Localization.Away (chartParameter f) →+*
      Localization.Away (openParameter (A ⧸ baseIdeal f) m) := by
  let q := eraseQuotient f
  let j := algebraMap (MvPolynomial (Fiber m) (A ⧸ baseIdeal f))
    (Localization.Away (openParameter (A ⧸ baseIdeal f) m))
  apply IsLocalization.Away.lift (chartParameter f) (g := j.comp q)
  change IsUnit (j (eraseQuotient f (Ideal.Quotient.mk _ (openParameter (Base A) m))))
  rw [eraseQuotient_mk, map_openParameter]
  exact IsLocalization.Away.algebraMap_isUnit _

private abbrev ChartOpen {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :=
  Localization.Away (chartParameter f)

private noncomputable def chartMap {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    MvPolynomial (Fiber m) (Base A) →+* ChartOpen f :=
  (algebraMap _ _).comp (Ideal.Quotient.mk (chartRelations f))

private lemma chartUnit_of_dvd {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A)
    {a : MvPolynomial (Fiber m) (Base A)} (ha : a ∣ openParameter (Base A) m) :
    IsUnit (chartMap f a) :=
  IsLocalization.Away.isUnit_of_dvd (chartParameter f)
    (map_dvd (Ideal.Quotient.mk (chartRelations f)) ha)

private lemma chartMap_vanishes {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    (∀ j, chartMap f (MvPolynomial.C (baseCoords A j)) = 0) ∧
      (∀ i, chartMap f (MvPolynomial.C (baseC A (f i))) = 0) := by
  let q := chartMap f
  let U := (fiberMatrix (Base A) m).map q
  let x : Fin 3 → ChartOpen f := q ∘ MvPolynomial.C ∘ baseCoords A
  let b : Fin m → Fin 3 → ChartOpen f := fun i => q ∘ fiberRow (Base A) i
  let t : Fin m → ChartOpen f := fun i => q (lastCoord (Base A) i)
  let g : Fin m → ChartOpen f := fun i => q (MvPolynomial.C (baseC A (f i)))
  have unitDet : IsUnit U.det := by
    change IsUnit (q.mapMatrix (fiberMatrix (Base A) m)).det
    rw [← q.map_det]
    apply chartUnit_of_dvd
    exact dvd_mul_right _ _
  have unitT (i : Fin m) : IsUnit (t i) := by
    apply chartUnit_of_dvd
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (dvd_mul_left _ _)
  have kills (a : MvPolynomial (Fiber m) (Base A)) (ha : a ∈ chartRelations f) : q a = 0 := by
    change algebraMap _ (ChartOpen f) (Ideal.Quotient.mk (chartRelations f) a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  have relationsZero :
      Ideal.span (Set.range (U *ᵥ x) ∪ Set.range (fun i => b i ⬝ᵥ x + t i * g i)) ≤ ⊥ := by
    apply Ideal.span_le.mpr
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · apply Ideal.mem_bot.mpr
      change ((fiberMatrix (Base A) m).map q *ᵥ (q ∘ (MvPolynomial.C ∘ baseCoords A))) j = 0
      rw [← q.map_mulVec]
      exact kills _ (Ideal.subset_span (Or.inl ⟨j, rfl⟩))
    · apply Ideal.mem_bot.mpr
      change (q ∘ fiberRow (Base A) i) ⬝ᵥ (q ∘ (MvPolynomial.C ∘ baseCoords A)) +
          q (lastCoord (Base A) i) * q (MvPolynomial.C (baseC A (f i))) = 0
      rw [← q.map_dotProduct, ← map_mul, ← map_add]
      exact kills _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  rw [equations_on_open U x b t g unitDet unitT] at relationsZero
  exact ⟨fun j => Ideal.mem_bot.mp (relationsZero (Ideal.subset_span (Or.inl ⟨j, rfl⟩))),
    fun i => Ideal.mem_bot.mp (relationsZero (Ideal.subset_span (Or.inr ⟨i, rfl⟩)))⟩

private noncomputable def chartBackBase {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    (A ⧸ baseIdeal f) →+* ChartOpen f :=
  descendCoefficients ((chartMap f).comp MvPolynomial.C) f (chartMap_vanishes f).2

private lemma chartBackBase_apply_eraseBase {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A)
    (a : Base A) : chartBackBase f (eraseBase f a) = chartMap f (MvPolynomial.C a) := by
  have h := (chartMap_vanishes f).1
  have eq := factor_through_coefficient_quotient ((chartMap f).comp MvPolynomial.C) f
    (h 0) (h 1) (h 2) (chartMap_vanishes f).2
  exact (RingHom.congr_fun eq a).symm

private noncomputable def chartBackPolynomial {A : Type*} [CommRing A] {m : ℕ}
    (f : Fin m → A) : MvPolynomial (Fiber m) (A ⧸ baseIdeal f) →+* ChartOpen f :=
  MvPolynomial.eval₂Hom (chartBackBase f) (fun i => chartMap f (MvPolynomial.X i))

private lemma chartBackPolynomial_C {A : Type*} [CommRing A] {m : ℕ}
    (f : Fin m → A) (a : A ⧸ baseIdeal f) :
    chartBackPolynomial f (MvPolynomial.C a) = chartBackBase f a :=
  MvPolynomial.eval₂Hom_C _ _ _

private lemma chartBackPolynomial_parameter {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    chartBackPolynomial f (openParameter (A ⧸ baseIdeal f) m) =
      chartMap f (openParameter (Base A) m) := by
  have matrixMap : (fiberMatrix (A ⧸ baseIdeal f) m).map (chartBackPolynomial f) =
      (fiberMatrix (Base A) m).map (chartMap f) := by
    ext i j
    simp [fiberMatrix, chartBackPolynomial]
  have detMap : chartBackPolynomial f (fiberMatrix (A ⧸ baseIdeal f) m).det =
      chartMap f (fiberMatrix (Base A) m).det :=
    ((chartBackPolynomial f).map_det _).trans <|
      (congrArg Matrix.det matrixMap).trans ((chartMap f).map_det _).symm
  simp only [openParameter, map_mul, map_prod, detMap]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [lastCoord, chartBackPolynomial]

private noncomputable def chartBackward {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    Localization.Away (openParameter (A ⧸ baseIdeal f) m) →+* ChartOpen f := by
  refine IsLocalization.Away.lift (openParameter (A ⧸ baseIdeal f) m)
    (g := chartBackPolynomial f) ?_
  rw [chartBackPolynomial_parameter]
  exact chartUnit_of_dvd f (dvd_refl _)

private lemma chartForward_mk {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A)
    (v : MvPolynomial (Fiber m) (Base A)) :
    chartForward f (chartMap f v) =
      algebraMap _ (Localization.Away (openParameter (A ⧸ baseIdeal f) m))
        (MvPolynomial.map (eraseBase f) v) := by
  simp [chartForward, chartMap, eraseQuotient_mk]

private lemma chartBackward_mk {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A)
    (v : MvPolynomial (Fiber m) (A ⧸ baseIdeal f)) :
    chartBackward f (algebraMap _ (Localization.Away (openParameter (A ⧸ baseIdeal f) m)) v) =
      chartBackPolynomial f v := by
  simp [chartBackward]

private noncomputable def chartEquiv {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    ChartOpen f ≃+* Localization.Away (openParameter (A ⧸ baseIdeal f) m) := by
  let q := Ideal.Quotient.mk (baseIdeal f)
  let j := algebraMap (MvPolynomial (Fiber m) (A ⧸ baseIdeal f))
    (Localization.Away (openParameter (A ⧸ baseIdeal f) m))
  refine RingEquiv.ofRingHom (chartForward f) (chartBackward f) ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (openParameter (A ⧸ baseIdeal f) m))
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      change chartForward f (chartBackward f (j (MvPolynomial.C (q a)))) = j (MvPolynomial.C (q a))
      have erase_C : eraseBase f (baseC A a) = q a := by simp [eraseBase, origin_C, q]
      rw [← erase_C, chartBackward_mk, chartBackPolynomial_C,
        chartBackBase_apply_eraseBase, chartForward_mk, MvPolynomial.map_C, erase_C]
    · intro i
      change chartForward f (chartBackward f (j (MvPolynomial.X i))) = j (MvPolynomial.X i)
      rw [chartBackward_mk]
      simp [chartBackPolynomial, chartForward_mk, j]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (chartParameter f))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change chartBackward f (chartForward f (chartMap f (MvPolynomial.C a))) =
        chartMap f (MvPolynomial.C a)
      rw [chartForward_mk, chartBackward_mk]
      rw [MvPolynomial.map_C, chartBackPolynomial_C, chartBackBase_apply_eraseBase]
    · intro i
      change chartBackward f (chartForward f (chartMap f (MvPolynomial.X i))) =
        chartMap f (MvPolynomial.X i)
      rw [chartForward_mk, chartBackward_mk]
      simp [chartBackPolynomial]

private def identityFiberPoint (R : Type*) [CommRing R] {m : ℕ} : Fiber m → R
  | .inl (i, j) => if i = j then 1 else 0
  | .inr (_, .inl _) => 0
  | .inr (_, .inr _) => 1

private noncomputable def chartSection (R : Type*) [CommRing R] (m : ℕ) :
    Localization.Away (openParameter R m) →+* R := by
  let ev := MvPolynomial.aeval (R := R) (identityFiberPoint R (m := m))
  apply IsLocalization.Away.lift (openParameter R m) (g := ev.toRingHom)
  have diag : ev.toRingHom.mapMatrix (fiberMatrix R m) = 1 := by
    ext i j
    simp [RingHom.mapMatrix_apply, ev, fiberMatrix, identityFiberPoint, Matrix.one_apply]
  have hdet : ev ((fiberMatrix R m).det) = 1 := by
    change ev.toRingHom (fiberMatrix R m).det = 1
    rw [RingHom.map_det, diag, Matrix.det_one]
  have hlast : ∀ i : Fin m, ev (lastCoord R i) = 1 := by
    intro i
    simp [ev, lastCoord, identityFiberPoint]
  change IsUnit (ev (openParameter R m))
  simp [openParameter, hdet, hlast]

private lemma chartSection_split (R : Type*) [CommRing R] (m : ℕ) :
    (chartSection R m).comp
      (algebraMap R (Localization.Away (openParameter R m))) = RingHom.id R := by
  ext r
  change chartSection R m
    (algebraMap (MvPolynomial (Fiber m) R) (Localization.Away (openParameter R m))
      (MvPolynomial.C r)) = r
  simp [chartSection]

private abbrev Block (m : ℕ) := Fin 3 ⊕ Fin m

private abbrev Arity {m : ℕ} : Block m → Type
  | .inl _ => Fin 3
  | .inr _ => Fin 3 ⊕ Unit

local instance {m : ℕ} (j : Block m) : Fintype (Arity j) := by
  cases j with
  | inl i => exact inferInstanceAs (Fintype (Fin 3))
  | inr i => exact inferInstanceAs (Fintype (Fin 3 ⊕ Unit))

local instance {m : ℕ} (j : Block m) : DecidableEq (Arity j) := by
  cases j with
  | inl i => exact inferInstanceAs (DecidableEq (Fin 3))
  | inr i => exact inferInstanceAs (DecidableEq (Fin 3 ⊕ Unit))

private def blockIndex {m : ℕ} : (j : Block m) → Arity j → Fiber m
  | .inl i, k => .inl (i, k)
  | .inr i, k => .inr (i, k)

private def blockIndices (m : ℕ) : (Σ j : Block m, Arity j) ≃ Fiber m where
  toFun jk := blockIndex jk.1 jk.2
  invFun v := match v with
    | .inl (i, k) => ⟨.inl i, k⟩
    | .inr (i, k) => ⟨.inr i, k⟩
  left_inv := by rintro ⟨i, k⟩; cases i <;> rfl
  right_inv := by rintro (⟨i, k⟩ | ⟨i, k⟩) <;> rfl

private noncomputable def blocksBasis (R : Type*) [CommRing R] (m : ℕ) :
    Basis (Fiber m) R (∀ j : Block m, Arity j → R) :=
  (Pi.basis (fun j => Pi.basisFun R (Arity j))).reindex (blockIndices m)

private def blocks {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    (j : Block m) → Arity j → Base A
  | .inl _, k => baseCoords A k
  | .inr _, .inl k => baseCoords A k
  | .inr i, .inr _ => baseC A (f i)

private lemma blocksBasis_repr {R : Type*} [CommRing R] {m : ℕ}
    (v : ∀ j : Block m, Arity j → R) (j : Block m) (k : Arity j) :
    (blocksBasis R m).repr v (blockIndices m ⟨j,k⟩) = v j k := by
  simp [blocksBasis, Pi.basis_repr]

private lemma equationForBlock {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) (j : Block m) :
    Basis.constr (blocksBasis (Base A) m) (Base A) MvPolynomial.X (Pi.single j (blocks f j)) =
      ∑ k : Arity j, MvPolynomial.C (blocks f j k) * MvPolynomial.X (blockIndex j k) := by
  classical
  rw [Basis.constr_apply_fintype]
  rw [← (blockIndices m).sum_comp]
  rw [Fintype.sum_sigma]
  simp only [Basis.equivFun_apply, blocksBasis_repr, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [Finset.sum_eq_single j]
  · simp [blockIndices]
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem blocks_presentation_ideal {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :
    equations (blocksBasis (Base A) m) (LinearMap.range (Mo261719.columns (blocks f))) =
      chartRelations f := by
  rw [Mo261719.range_columns_eq_span, equations_span]
  have h :
      (fun j => Basis.constr (blocksBasis (Base A) m) (Base A) MvPolynomial.X
        (Pi.single j (blocks f j))) =
        Sum.elim (fiberMatrix (Base A) m *ᵥ (MvPolynomial.C ∘ baseCoords A))
          (fun i => fiberRow (Base A) i ⬝ᵥ (MvPolynomial.C ∘ baseCoords A) +
            lastCoord (Base A) i * MvPolynomial.C (baseC A (f i))) := by
    funext j
    rw [equationForBlock]
    cases j with
    | inl i =>
      simp [blocks, blockIndex, Matrix.mulVec, dotProduct, fiberMatrix, mul_comm]
    | inr i =>
      change (∑ k : Fin 3 ⊕ Unit, _) = _
      rw [Fintype.sum_sum_type]
      simp [blocks, blockIndex, dotProduct, fiberRow, lastCoord, mul_comm]
  rw [h, Set.Sum.elim_range]
  rfl

private abbrev originalModule {A : Type*} [CommRing A] {m : ℕ} (f : Fin m → A) :=
  ∀ j : Block m, LinearMap.ker (Mo261719.row (blocks f j))

private noncomputable def blocksDual {A : Type*} [CommRing A] [IsDomain A]
    {m : ℕ} (f : Fin m → A) :
    ((∀ j : Block m, Arity j → Base A) ⧸ LinearMap.range (Mo261719.columns (blocks f))) ≃ₗ[Base A]
      Module.Dual (Base A) (originalModule f) := by
  apply Mo261719.familyDualEquiv (blocks f)
  intro j
  cases j with
  | inl i =>
    exact Mo261719.triplePolynomialDualBlock (blocks f (.inl i))
      (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) rfl rfl rfl
  | inr i =>
    exact Mo261719.triplePolynomialDualBlock (blocks f (.inr i))
      (Sum.inl (0 : Fin 3)) (Sum.inl 1) (Sum.inl 2) rfl rfl rfl

private noncomputable def symCongr {R E F : Type*} [CommRing R]
    [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F] (e : E ≃ₗ[R] F) :
    SymmetricAlgebra R E ≃ₐ[R] SymmetricAlgebra R F :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R F).comp e.toLinearMap))
    (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R E).comp e.symm.toLinearMap))
    (SymmetricAlgebra.algHom_ext (by ext x; simp))
    (SymmetricAlgebra.algHom_ext (by ext x; simp))

private noncomputable def symCoordinates {A : Type*} [CommRing A] [IsDomain A]
    {m : ℕ} (f : Fin m → A) :
    SymmetricAlgebra (Base A) (Module.Dual (Base A) (originalModule f)) ≃ₐ[Base A]
      (MvPolynomial (Fiber m) (Base A) ⧸ chartRelations f) :=
  (symCongr (blocksDual f).symm).trans
    ((presentation (blocksBasis (Base A) m) (LinearMap.range (Mo261719.columns (blocks f)))).trans
      (Ideal.quotientEquivAlgOfEq (Base A) (blocks_presentation_ideal f)))

open AlgebraicGeometry CategoryTheory Opposite

private theorem chartProjectionSmooth (B : Type) [CommRing B] (m : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (openParameter B m))))) := by
  let P := MvPolynomial (Fiber m) B
  let T := Localization.Away (openParameter B m)
  letI : Algebra.Smooth P T := Algebra.Smooth.of_isLocalization_Away (openParameter B m)
  letI : Algebra.Smooth B P := ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth B T := Algebra.Smooth.comp B P T
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact RingHom.smooth_algebraMap.mpr (inferInstance : Algebra.Smooth B T)

private theorem chartSection_Spec (B : Type) [CommRing B] (m : ℕ) :
    Spec.map (CommRingCat.ofHom (chartSection B m)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (openParameter B m)))) =
        𝟙 (Spec (.of B)) := by
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap B (Localization.Away (openParameter B m))) ≫
      CommRingCat.ofHom (chartSection B m) = 𝟙 (CommRingCat.of B) := by
    ext r
    exact RingHom.congr_fun (chartSection_split B m) r
  rw [h, Spec.map_id]

private theorem splitThroughDomainIso {X Y Z : Scheme} (e : X ≅ Y)
    {p : Y ⟶ Z} {s : Z ⟶ Y} (split : s ≫ p = 𝟙 Z) :
    (s ≫ e.inv) ≫ (e.hom ≫ p) = 𝟙 Z := by
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using split

private theorem splitThroughTargetIso {X Y Z : Scheme} (e : Y ≅ Z)
    {p : X ⟶ Y} {s : Y ⟶ X} (split : s ≫ p = 𝟙 Y) :
    (e.inv ≫ s) ≫ (p ≫ e.hom) = 𝟙 Z := by
  rw [Category.assoc, ← Category.assoc s p e.hom, split, Category.id_comp, Iso.inv_hom_id]

private theorem geometricChartOfCoordinates {S Q T B : CommRingCat.{0}}
    (coordinates : S ≃+* Q) (d : Q) (target : Localization.Away d ≃+* T)
    (p : Spec T ⟶ Spec B) (s : Spec B ⟶ Spec T)
    (smoothProjection : Smooth p) (split : s ≫ p = 𝟙 _) :
    ∃ (W : Scheme) (openInTotal : W ⟶ Spec S) (projection : W ⟶ Spec B)
      (sectionMap : Spec B ⟶ W),
      IsOpenImmersion openInTotal ∧ Smooth projection ∧ sectionMap ≫ projection = 𝟙 _ := by
  let L := CommRingCat.of (Localization.Away d)
  let sourceIso : Spec Q ≅ Spec S := Scheme.Spec.mapIso coordinates.toCommRingCatIso.op
  let targetIso : Spec L ≅ Spec T := Scheme.Spec.mapIso target.symm.toCommRingCatIso.op
  let includeOpen : Spec L ⟶ Spec Q :=
    Spec.map (CommRingCat.ofHom (algebraMap Q (Localization.Away d)))
  haveI : Smooth p := smoothProjection
  haveI : IsOpenImmersion includeOpen := Scheme.isOpenImmersion_SpecMap_localizationAway d
  exact ⟨Spec L, includeOpen ≫ sourceIso.hom, targetIso.hom ≫ p, s ≫ targetIso.inv,
    inferInstance, inferInstance, splitThroughDomainIso targetIso split⟩

set_option maxHeartbeats 500000 in
private theorem geometricChart {A : Type} [CommRing A] [IsDomain A] {m : ℕ} (f : Fin m → A) :
    ∃ (W : Scheme)
      (openInTotal : W ⟶ Spec (CommRingCat.of
        (SymmetricAlgebra (Base A) (Module.Dual (Base A) (originalModule f)))))
      (projection : W ⟶ Spec (CommRingCat.of (A ⧸ baseIdeal f)))
      (sectionMap : Spec (CommRingCat.of (A ⧸ baseIdeal f)) ⟶ W),
      IsOpenImmersion openInTotal ∧ Smooth projection ∧ sectionMap ≫ projection = 𝟙 _ := by
  let B := A ⧸ baseIdeal f
  let T := Localization.Away (openParameter B m)
  let S := CommRingCat.of (SymmetricAlgebra (Base A) (Module.Dual (Base A) (originalModule f)))
  let Q := CommRingCat.of (MvPolynomial (Fiber m) (Base A) ⧸ chartRelations f)
  let p := Spec.map (CommRingCat.ofHom (algebraMap B T))
  let s := Spec.map (CommRingCat.ofHom (chartSection B m))
  exact geometricChartOfCoordinates (S := S) (Q := Q) (T := .of T) (B := .of B)
    (symCoordinates f).toRingEquiv (chartParameter f) (chartEquiv f) p s
    (chartProjectionSmooth B m) (chartSection_Spec B m)

/-- Every finite type complex affine scheme occurs in the total space up to smooth equivalence. -/
def RealizedSingularityTypes (B : Type) [CommRing B] : Prop :=
  ∃ (R : CommRingCat) (complexAlgebra : Algebra ℂ R),
    letI := complexAlgebra
    IsDomain R ∧ Algebra.Smooth ℂ R ∧
      ∃ E : ModuleCat R,
        Module.FinitePresentation R E ∧ Module.IsTorsionFree R E ∧
        ∃ (W : Scheme)
          (openInTotal : W ⟶ Spec (CommRingCat.of (SymmetricAlgebra R (Module.Dual R E))))
          (projection : W ⟶ Spec (CommRingCat.of B))
          (sectionMap : Spec (CommRingCat.of B) ⟶ W),
          IsOpenImmersion openInTotal ∧ Smooth projection ∧ sectionMap ≫ projection = 𝟙 _

private theorem smoothUnivariate (R : Type) [CommRing R] : Algebra.Smooth R (Polynomial R) :=
  ⟨inferInstance, inferInstance⟩

private theorem smoothIteratedBase (n : ℕ) :
    Algebra.Smooth ℂ (Base (MvPolynomial (Fin n) ℂ)) := by
  let A := MvPolynomial (Fin n) ℂ
  let P := Polynomial A
  let Q := Polynomial P
  haveI : Algebra.Smooth ℂ A := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth A P := smoothUnivariate A
  haveI : Algebra.Smooth P Q := smoothUnivariate P
  haveI : Algebra.Smooth Q (Polynomial Q) := smoothUnivariate Q
  haveI : Algebra.Smooth ℂ P := Algebra.Smooth.comp ℂ A P
  haveI : Algebra.Smooth ℂ Q := Algebra.Smooth.comp ℂ P Q
  exact Algebra.Smooth.comp ℂ Q (Polynomial Q)

set_option maxHeartbeats 1500000 in
theorem main (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] :
    RealizedSingularityTypes B := by
  classical
  obtain ⟨n, q, qSurj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ B)
  let A := MvPolynomial (Fin n) ℂ
  let R := Base A
  let K : Ideal A := RingHom.ker q.toRingHom
  obtain ⟨generators, generates⟩ := IsNoetherian.noetherian K
  let f : Fin generators.card → A := fun i => (generators.equivFin.symm i : A)
  have range_f : Set.range f = (generators : Set A) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact (generators.equivFin.symm i).property
    · intro ha
      exact ⟨generators.equivFin ⟨a, ha⟩, by simp [f]⟩
  have ideal_f : baseIdeal f = K := by
    unfold baseIdeal
    rw [range_f]
    exact generates
  let toB : (A ⧸ baseIdeal f) ≃+* B :=
    (Ideal.quotEquivOfEq ideal_f).trans (RingHom.quotientKerEquivOfSurjective qSurj)
  let e := Scheme.Spec.mapIso toB.symm.toCommRingCatIso.op
  obtain ⟨W, j, p, s, open_j, smooth_p, hs⟩ := geometricChart f
  let E : ModuleCat R := ModuleCat.of R (originalModule f)
  letI : Module.Finite R (originalModule f) := IsNoetherian.finite R _
  haveI : Smooth p := smooth_p
  have smoothComp : Smooth (p ≫ e.hom) := inferInstance
  refine ⟨CommRingCat.of R, inferInstance, inferInstance, smoothIteratedBase n, E,
    Module.finitePresentation_of_finite R _, inferInstance, W, j, p ≫ e.hom, e.inv ≫ s,
    open_j, smoothComp, splitThroughTargetIso e hs⟩

end Chart

end

end MO261719
end

theorem OMA.solution : type_of% @OMA.S_mo_261719.main :=
  @MO261719.main
