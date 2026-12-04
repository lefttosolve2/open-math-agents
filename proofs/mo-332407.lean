import OMAStatements.S_mo_332407

noncomputable section

namespace OMA.S_mo_332407

open Polynomial BigOperators

theorem meetingPlanesNoetherian (k : Type*) [Field k] :
    IsNoetherianRing (meetingPlanes k) := by
  let diagonal : Subalgebra (Plane k) (Plane k × Plane k) :=
    { meetingPlanes k with
      algebraMap_mem' := fun _ => rfl }
  let : Algebra (Plane k) (meetingPlanes k) := diagonal.algebra
  have : IsNoetherian (Plane k) diagonal.toSubmodule := inferInstance
  let : Module.Finite (Plane k) diagonal.toSubmodule := inferInstance
  let : Module.Finite (Plane k) (meetingPlanes k) :=
    inferInstanceAs (Module.Finite (Plane k) diagonal.toSubmodule)
  exact IsNoetherianRing.of_finite (Plane k) (meetingPlanes k)

def firstPlane (k : Type*) [Field k] : meetingPlanes k →+* Plane k :=
  (RingHom.fst _ _).comp (meetingPlanes k).subtype

theorem differentComponentsDisjoint (k : Type*) [Field k] (p q : Plane k)
    (hp : origin k p = 0) (hq : origin k q = 0) :
    PrimeSpectrum.basicOpen (firstCoordinate k p hp) ⊓
      PrimeSpectrum.basicOpen (secondCoordinate k q hq) = ⊥ := by
  have hz : firstCoordinate k p hp * secondCoordinate k q hq = 0 := by
    apply Subtype.ext
    change (p * 0, 0 * q) = (0, 0)
    simp
  rw [← PrimeSpectrum.basicOpen_mul, hz, PrimeSpectrum.basicOpen_zero]


open Polynomial

/-- The two coordinate localizations of the affine plane intersect in its
coordinate ring, inside the fraction field. -/
theorem coordinateDenominators (k : Type*) [Field k] (K : Type*) [Field K]
    [Algebra (Polynomial (Polynomial k)) K]
    [IsFractionRing (Polynomial (Polynomial k)) K] (f : K)
    (hx : ∃ a : Polynomial (Polynomial k), ∃ m : ℕ,
      f * algebraMap (Polynomial (Polynomial k)) K (X ^ m) =
        algebraMap (Polynomial (Polynomial k)) K a)
    (hy : ∃ b : Polynomial (Polynomial k), ∃ n : ℕ,
      f * algebraMap (Polynomial (Polynomial k)) K (C X ^ n) =
        algebraMap (Polynomial (Polynomial k)) K b) :
    ∃ c, f = algebraMap (Polynomial (Polynomial k)) K c := by
  obtain ⟨a, m, ha⟩ := hx
  obtain ⟨b, n, hb⟩ := hy
  let ι := algebraMap (Polynomial (Polynomial k)) K
  change f * ι (X ^ m) = ι a at ha
  change f * ι (C X ^ n) = ι b at hb
  have he : a * C X ^ n = X ^ m * b := by
    apply IsFractionRing.injective _ K
    change ι (a * C X ^ n) = ι (X ^ m * b)
    rw [map_mul, map_mul, ← ha, ← hb]
    ring
  have hnd : ¬ (X : Polynomial (Polynomial k)) ∣ C X ^ n := by
    intro h
    obtain ⟨u, hu⟩ := Polynomial.prime_X.dvd_of_dvd_pow h
    have h0 : (X : Polynomial k) = 0 := by
      simpa using congrArg (Polynomial.eval (0 : Polynomial k)) hu
    exact X_ne_zero h0
  have hd : (X : Polynomial (Polynomial k)) ^ m ∣ a :=
    Polynomial.prime_X.pow_dvd_of_dvd_mul_right m hnd ⟨b, he⟩
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, mul_right_cancel₀ (fun h => pow_ne_zero m X_ne_zero
    (IsFractionRing.injective _ K (h.trans (map_zero ι).symm))) ?_⟩
  rw [ha, hc, map_mul, mul_comm]

open scoped nonZeroDivisors

/-- The overlap condition for the two principal opens on a punctured
affine plane, expressed in the common fraction field. -/
def puncturedPlaneSections (k : Type*) [Field k] :
    Subalgebra (Plane k) (FractionRing (Plane k)) :=
  Localization.subalgebra.ofField _ (Submonoid.powers (X : Plane k))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr X_ne_zero)) ⊓
  Localization.subalgebra.ofField _ (Submonoid.powers (C X : Plane k))
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr (C_ne_zero.mpr X_ne_zero)))

theorem puncturedPlaneSections_eq_bot (k : Type*) [Field k] :
    puncturedPlaneSections k = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro f hf
  obtain ⟨hx, hy⟩ := hf
  change ∃ (a b : Plane k) (_ : b ∈ Submonoid.powers (X : Plane k)),
    f = algebraMap (Plane k) (FractionRing (Plane k)) a *
      (algebraMap (Plane k) (FractionRing (Plane k)) b)⁻¹ at hx
  change ∃ (a b : Plane k) (_ : b ∈ Submonoid.powers (C X : Plane k)),
    f = algebraMap (Plane k) (FractionRing (Plane k)) a *
      (algebraMap (Plane k) (FractionRing (Plane k)) b)⁻¹ at hy
  obtain ⟨a, _, ⟨m, rfl⟩, ha⟩ := hx
  obtain ⟨b, _, ⟨n, rfl⟩, hb⟩ := hy
  let ι := algebraMap (Plane k) (FractionRing (Plane k))
  have hmaps (z : Plane k) (hz : z ≠ 0) : ι z ≠ 0 := fun h =>
    hz (IsFractionRing.injective _ (FractionRing (Plane k)) (h.trans (map_zero ι).symm))
  have H := coordinateDenominators k (FractionRing (Plane k)) f
    ⟨a, m, by rw [ha, mul_assoc, inv_mul_cancel₀ (hmaps _ (pow_ne_zero _ X_ne_zero)), mul_one]⟩
    ⟨b, n, by rw [hb, mul_assoc, inv_mul_cancel₀ (hmaps _ (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))), mul_one]⟩
  change f ∈ Set.range ι
  exact H.imp (fun c hc => hc.symm)

def intoPuncturedPlane (k : Type*) [Field k] : Plane k →+* puncturedPlaneSections k :=
  algebraMap _ _

theorem intoPuncturedPlaneBijective (k : Type*) [Field k] :
    Function.Bijective (intoPuncturedPlane k) := by
  constructor
  · intro a b hab
    exact IsFractionRing.injective _ (FractionRing (Plane k))
      (congrArg Subtype.val hab)
  · intro u
    have hu : u.val ∈ (⊥ : Subalgebra (Plane k) (FractionRing (Plane k))) :=
      le_of_eq (puncturedPlaneSections_eq_bot k) u.property
    change u.val ∈ Set.range (algebraMap (Plane k) (FractionRing (Plane k))) at hu
    obtain ⟨z, hz⟩ := hu
    exact ⟨z, Subtype.ext hz⟩

open AlgebraicGeometry AlgebraicGeometry.StructureSheaf CategoryTheory Opposite

def restrictSections {R : Type*} [CommRing R] {U V : TopologicalSpace.Opens (PrimeSpectrum R)}
    (h : V ≤ U) : ActualSections R U →+* ActualSections R V :=
  ((Spec.structureSheaf R).obj.map (homOfLE h).op).hom

theorem restrictSections_algebraMap {R : Type*} [CommRing R]
    {U V : TopologicalSpace.Opens (PrimeSpectrum R)} (h : V ≤ U) (r : R) :
    restrictSections h (algebraMap R (ActualSections R U) r) =
      algebraMap R (ActualSections R V) r := by
  rfl

section ChartValues

variable {R K : Type*} [CommRing R] [Field K]

def chartValue (g : R →+* K) (r : R) (hr : g r ≠ 0) :
    ActualSections R (PrimeSpectrum.basicOpen r) →+* K :=
  IsLocalization.Away.lift r (isUnit_iff_ne_zero.mpr hr)

theorem chartValue_coeff (g : R →+* K) (r : R) (hr : g r ≠ 0) (a : R) :
    chartValue g r hr (algebraMap R _ a) = g a :=
  IsLocalization.Away.lift_eq r _ a

theorem chartValue_compat (g : R →+* K) (r u : R)
    (hr : g r ≠ 0) (hu : g u ≠ 0)
    (h : PrimeSpectrum.basicOpen u ≤ PrimeSpectrum.basicOpen r) :
    (chartValue g u hu).comp (restrictSections h) = chartValue g r hr := by
  apply IsLocalization.ringHom_ext (Submonoid.powers r)
  ext a
  simp only [RingHom.comp_apply, restrictSections_algebraMap, chartValue_coeff]

theorem agreesOnOverlap (g : R →+* K) (r u : R) (hr : g r ≠ 0) (hu : g u ≠ 0)
    {V : TopologicalSpace.Opens (PrimeSpectrum R)}
    (hrV : PrimeSpectrum.basicOpen r ≤ V) (huV : PrimeSpectrum.basicOpen u ≤ V)
    (s : ActualSections R V) :
    chartValue g r hr (restrictSections hrV s) =
      chartValue g u hu (restrictSections huV s) := by
  have hp : g (r * u) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hr hu
  rw [← RingHom.comp_apply, ← RingHom.comp_apply,
    ← chartValue_compat g r (r * u) hr hp (PrimeSpectrum.basicOpen_mul_le_left r u),
    ← chartValue_compat g u (r * u) hu hp (PrimeSpectrum.basicOpen_mul_le_right r u)]
  congr 1

end ChartValues

def componentFractionMap (k : Type*) [Field k] (projection : meetingPlanes k →+* Plane k) :
    meetingPlanes k →+* FractionRing (Plane k) :=
  (algebraMap _ _).comp projection

theorem fractionMap_nonzero (k : Type*) [Field k] {p : Plane k} (hp : p ≠ 0) :
    algebraMap (Plane k) (FractionRing (Plane k)) p ≠ 0 := by
  intro hz
  exact hp (IsFractionRing.injective _ (FractionRing (Plane k)) (by simpa using hz))

theorem chartValue_denominator (k : Type*) [Field k] (projection : meetingPlanes k →+* Plane k)
    (r : meetingPlanes k) (hr : componentFractionMap k projection r ≠ 0)
    (s : ActualSections (meetingPlanes k) (PrimeSpectrum.basicOpen r)) :
    ∃ a : Plane k, ∃ n : ℕ,
      chartValue (componentFractionMap k projection) r hr s *
        algebraMap (Plane k) (FractionRing (Plane k)) ((projection r) ^ n) =
        algebraMap (Plane k) (FractionRing (Plane k)) a := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r s
  refine ⟨projection a, n, ?_⟩
  have e := congrArg (chartValue (componentFractionMap k projection) r hr) ha
  rw [map_mul, map_pow, chartValue_coeff, chartValue_coeff] at e
  simpa [componentFractionMap, map_pow] using e

section Component

variable (k : Type*) [Field k] (projection : meetingPlanes k →+* Plane k)
  (r u : meetingPlanes k)

def componentValue (hr : componentFractionMap k projection r ≠ 0) :
    ActualSections (meetingPlanes k) (PrimeSpectrum.basicOpen r ⊔ PrimeSpectrum.basicOpen u)
      →+* FractionRing (Plane k) :=
  (chartValue (componentFractionMap k projection) r hr).comp (restrictSections le_sup_left)

theorem componentValue_mem (hrp : projection r = X) (hup : projection u = C X)
    (hr : componentFractionMap k projection r ≠ 0)
    (hu : componentFractionMap k projection u ≠ 0)
    (s : ActualSections (meetingPlanes k) (PrimeSpectrum.basicOpen r ⊔ PrimeSpectrum.basicOpen u)) :
    componentValue k projection r u hr s ∈ puncturedPlaneSections k := by
  have h₁ := chartValue_denominator k projection r hr (restrictSections le_sup_left s)
  have h₂ := chartValue_denominator k projection u hu (restrictSections le_sup_right s)
  rw [hrp] at h₁
  rw [hup] at h₂
  rw [← agreesOnOverlap (componentFractionMap k projection) r u hr hu le_sup_left le_sup_right s]
    at h₂
  have H := coordinateDenominators k (FractionRing (Plane k)) _ h₁ h₂
  rw [puncturedPlaneSections_eq_bot]
  change componentValue k projection r u hr s ∈ Set.range (algebraMap _ _)
  exact H.imp (fun a ha => ha.symm)

end Component

theorem patchesDisjoint (k : Type*) [Field k] : firstPatch k ⊓ secondPatch k = ⊥ := by
  simp [firstPatch, secondPatch, inf_sup_left, inf_sup_right, differentComponentsDisjoint]

theorem emptySectionsSubsingleton (R : Type*) [CommRing R] :
    Subsingleton (ActualSections R ⊥) := by
  constructor
  intro a b
  exact Subtype.ext (funext fun x => False.elim x.property)

def firstPatchEval (k : Type*) [Field k] : ActualSections (meetingPlanes k) (firstPatch k) →+* k := by
  let r := firstCoordinate k X (by simp [origin])
  let u := firstCoordinate k (C X) (by simp [origin])
  have hr : componentFractionMap k (firstPlane k) r ≠ 0 := fractionMap_nonzero k X_ne_zero
  have hu : componentFractionMap k (firstPlane k) u ≠ 0 :=
    fractionMap_nonzero k (C_ne_zero.mpr X_ne_zero)
  let f := componentValue k (firstPlane k) r u hr
  let g : ActualSections (meetingPlanes k) (firstPatch k) →+* puncturedPlaneSections k :=
    { toFun := fun s => ⟨f s, componentValue_mem k (firstPlane k) r u rfl rfl hr hu s⟩
      map_zero' := Subtype.ext (map_zero f)
      map_one' := Subtype.ext (map_one f)
      map_add' := fun a b => Subtype.ext (map_add f a b)
      map_mul' := fun a b => Subtype.ext (map_mul f a b) }
  exact (origin k).comp ((RingEquiv.ofBijective _ (intoPuncturedPlaneBijective k)).symm.toRingHom.comp g)

theorem firstPatchEval_coeff (k : Type*) [Field k] (a : meetingPlanes k) :
    firstPatchEval k (algebraMap (meetingPlanes k) _ a) = origin k a.val.1 := by
  unfold firstPatchEval
  simp only [RingHom.comp_apply]
  congr 1
  apply (intoPuncturedPlaneBijective k).1
  have cancel (z : puncturedPlaneSections k) :
      intoPuncturedPlane k ((RingEquiv.ofBijective _
        (intoPuncturedPlaneBijective k)).symm.toRingHom z) = z :=
    (RingEquiv.ofBijective _ (intoPuncturedPlaneBijective k)).apply_symm_apply z
  rw [cancel]
  apply Subtype.ext
  have hr : componentFractionMap k (firstPlane k) (firstCoordinate k X (by simp [origin])) ≠ 0 :=
    fractionMap_nonzero k X_ne_zero
  change chartValue (componentFractionMap k (firstPlane k)) (firstCoordinate k X _) hr
    (restrictSections le_sup_left (algebraMap (meetingPlanes k)
      (ActualSections (meetingPlanes k) (firstPatch k)) a)) = _
  rw [restrictSections_algebraMap, chartValue_coeff] <;> rfl

theorem chartMapZero {R : Type*} [CommRing R] (r a : R) (hz : r * a = 0) :
    algebraMap R (ActualSections R (PrimeSpectrum.basicOpen r)) a = 0 := by
  rw [← (algebraMap R (ActualSections R (PrimeSpectrum.basicOpen r))).map_zero]
  apply (IsLocalization.eq_iff_exists (Submonoid.powers r)
    (ActualSections R (PrimeSpectrum.basicOpen r))).mpr
  exact ⟨⟨r, 1, pow_one r⟩, hz.trans (mul_zero r).symm⟩

set_option maxHeartbeats 1000000 in
theorem actualRestrictionNonflat (k : Type*) [Field k] :
    ¬ Module.Flat (meetingPlanes k) (ActualSections (meetingPlanes k) (fourChartOpen k)) := by
  let R := meetingPlanes k
  let P := firstPatch k
  let Q := secondPatch k
  let F := Spec.structureSheaf R
  let S := ActualSections R (fourChartOpen k)
  let E := TopCat.Sheaf.objSupIsoProdEqLocus F P Q
  let hSub : Subsingleton (ActualSections R (P ⊓ Q)) := by
    rw [show P ⊓ Q = ⊥ from patchesDisjoint k]
    exact emptySectionsSubsingleton R
  let e : S := E.inv ⟨(1, 0), by exact hSub.elim _ _⟩
  have he₁ : restrictSections (le_sup_left : P ≤ P ⊔ Q) e = 1 :=
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst F P Q _
  have he₂ : restrictSections (le_sup_right : Q ≤ P ⊔ Q) e = 0 :=
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_snd F P Q _
  let a : R := secondCoordinate k X (by simp [origin])
  have ha₁ : algebraMap R (ActualSections R P) a = 0 := by
    apply TopCat.Sheaf.eq_of_locally_eq₂ F
      (homOfLE le_sup_left) (homOfLE le_sup_right) le_rfl
    · change restrictSections le_sup_left (algebraMap R (ActualSections R P) a) = restrictSections le_sup_left 0
      rw [restrictSections_algebraMap, map_zero]
      apply chartMapZero
      apply Subtype.ext
      simp [a, firstCoordinate, secondCoordinate]
    · change restrictSections le_sup_right (algebraMap R (ActualSections R P) a) = restrictSections le_sup_right 0
      rw [restrictSections_algebraMap, map_zero]
      apply chartMapZero
      apply Subtype.ext
      simp [a, firstCoordinate, secondCoordinate]
  intro hflat
  have hz : ∑ _ : Fin 1, a • e = 0 := by
    rw [Fin.sum_univ_one, Algebra.smul_def]
    apply TopCat.Sheaf.eq_of_locally_eq₂ F (homOfLE le_sup_left) (homOfLE le_sup_right) le_rfl
    · change restrictSections (le_sup_left : P ≤ P ⊔ Q) (_ * _) = restrictSections (le_sup_left : P ≤ P ⊔ Q) 0
      rw [map_mul, restrictSections_algebraMap, he₁, ha₁, zero_mul, map_zero]
    · change restrictSections (le_sup_right : Q ≤ P ⊔ Q) (_ * _) = restrictSections (le_sup_right : Q ≤ P ⊔ Q) 0
      rw [map_mul, he₂, mul_zero, map_zero]
  obtain ⟨n, c, b, hb, hc⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 => a) (x := fun _ : Fin 1 => e) hz
  have hcoeff (j : Fin n) : origin k (c 0 j).val.1 = 0 := by
    have z : a * c 0 j = 0 := by simpa only [Fin.sum_univ_one] using hc j
    have hx : (X : Plane k) * (c 0 j).val.2 = 0 := congrArg (fun z : R => z.val.2) z
    have hright := (mul_eq_zero.mp hx).resolve_left X_ne_zero
    have hmeet : origin k (c 0 j).val.1 = origin k (c 0 j).val.2 := (c 0 j).property
    rw [hmeet, hright, map_zero]
  let ev : S →+* k := (firstPatchEval k).comp (restrictSections (le_sup_left : P ≤ P ⊔ Q))
  have he : ev e = 1 := by
    change firstPatchEval k (restrictSections (le_sup_left : P ≤ P ⊔ Q) e) = 1
    rw [he₁, map_one]
  have hs := congrArg ev (hb 0)
  change ev e = ev (∑ j, c 0 j • b j) at hs
  rw [he, map_sum] at hs
  have hterm (j : Fin n) : ev (c 0 j • b j) = 0 := by
    rw [Algebra.smul_def, map_mul]
    change firstPatchEval k (restrictSections (le_sup_left : P ≤ P ⊔ Q)
      (algebraMap R S (c 0 j))) * ev (b j) = 0
    rw [restrictSections_algebraMap, firstPatchEval_coeff, hcoeff, zero_mul]
  simp_rw [hterm, Finset.sum_const_zero] at hs
  exact one_ne_zero hs

end OMA.S_mo_332407

theorem OMA.solution : type_of% @OMA.S_mo_332407.main := by
  intro k hk
  exact ⟨OMA.S_mo_332407.meetingPlanesNoetherian k, OMA.S_mo_332407.actualRestrictionNonflat k⟩
