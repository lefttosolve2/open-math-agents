import OMAStatements.S_mo_107273

/-
Crux. For every universe u and every field F : Type u of characteristic two,
let A = F[T] × (F[ε]/(ε²)) with the diagonal F-algebra structure.
Then the F-derivation A → A that sends (p, a + bε) to (p', b) induces an
A-linear equivalence Ω[A/F] ≃ₗ[A] A sending d(T, ε) to 1.
-/

open AlgebraicGeometry CategoryTheory Polynomial PrimeSpectrum Set Topology TrivSqZeroExt

universe u

private abbrev DualNumbers (F : Type u) := TrivSqZeroExt F F
private abbrev ExampleRing (F : Type u) [Semiring F] := Polynomial F × DualNumbers F

section

variable {F : Type u} [Field F]

private noncomputable def idempotent : ExampleRing F := (1, 0)
private noncomputable def coordinate : ExampleRing F := (X, inr 1)

private lemma adjoin_idempotent_coordinate : Algebra.adjoin F ({idempotent, coordinate} : Set (ExampleRing F)) = ⊤ := by
  let S := Algebra.adjoin F ({idempotent, coordinate} : Set (ExampleRing F))
  have he : idempotent ∈ S := Algebra.subset_adjoin (by simp)
  have ht : coordinate ∈ S := Algebra.subset_adjoin (by simp)
  have hleft (p : Polynomial F) : (p, 0) ∈ S := by
    induction p using Polynomial.induction_on with
    | C a =>
      simpa [idempotent, Prod.mk_mul_mk, zero_mul] using S.mul_mem he (S.algebraMap_mem a)
    | add p q hp hq =>
      simpa using S.add_mem hp hq
    | monomial n a hp =>
      simpa [coordinate, pow_succ, mul_assoc] using S.mul_mem hp ht
  have hright (z : DualNumbers F) : ((0 : Polynomial F), z) ∈ S := by
    have hr : ((0 : Polynomial F), (1 : DualNumbers F)) ∈ S := by
      have h : (1 : ExampleRing F) - idempotent = (0, 1) := by
        apply Prod.ext
        · exact sub_self (1 : Polynomial F)
        · exact sub_zero (1 : DualNumbers F)
      exact h ▸ S.sub_mem S.one_mem he
    convert S.mul_mem hr (S.add_mem (S.algebraMap_mem z.fst)
      (S.mul_mem (S.algebraMap_mem z.snd) ht)) using 1
    apply Prod.ext
    · simp
    · apply TrivSqZeroExt.ext <;> simp [coordinate, TrivSqZeroExt.algebraMap_eq_inl]
  apply top_unique
  intro x _
  change x ∈ S
  simpa using S.add_mem (hleft x.1) (hright x.2)

private noncomputable def derivativePair (x : ExampleRing F) : ExampleRing F :=
  (derivative x.1, inl x.2.snd)

variable [CharP F 2]

private noncomputable def exampleDerivation : Derivation F (ExampleRing F) (ExampleRing F) :=
  Derivation.mk' {
    toFun := derivativePair
    map_add' x y := by simp [derivativePair]
    map_smul' a x := by
      apply Prod.ext
      · simp only [derivativePair, RingHom.id_apply, Prod.smul_fst, Polynomial.smul_eq_C_mul,
          derivative_C_mul]
      · change inl (a • x.2.snd) = a • (inl x.2.snd : DualNumbers F)
        exact TrivSqZeroExt.inl_smul (R := F) (M := F) a x.2.snd
  } (fun x y => by
    change derivativePair (x * y) = x • derivativePair y + y • derivativePair x
    apply Prod.ext
    · simp [derivativePair, derivative_mul, smul_eq_mul, mul_comm, add_comm]
    · apply TrivSqZeroExt.ext
      · simp [derivativePair, smul_eq_mul, mul_comm]
      · simp only [derivativePair, smul_eq_mul, Prod.snd_mul, Prod.snd_add, snd_mul, snd_add, snd_inl,
          fst_inl, zero_add, op_smul_eq_smul, mul_zero]
        rw [mul_comm y.2.snd, ← two_mul]
        simp [show (2 : F) = 0 from CharP.cast_eq_zero F 2])

private lemma derivation_coordinate : exampleDerivation (F := F) coordinate = 1 := by
  change derivativePair coordinate = 1
  simp [derivativePair, coordinate]

-- The inverse sends a scalar to its multiple of the universal differential of the coordinate.
private noncomputable def exampleDifferentials : KaehlerDifferential F (ExampleRing F) ≃ₗ[ExampleRing F] ExampleRing F := by
  let D := KaehlerDifferential.D F (ExampleRing F)
  let l := (exampleDerivation (F := F)).liftKaehlerDifferential
  let m : ExampleRing F →ₗ[ExampleRing F] KaehlerDifferential F (ExampleRing F) :=
    LinearMap.smulRight LinearMap.id (D coordinate)
  have hm (a : ExampleRing F) : m a = a • D coordinate := rfl
  have ht : l (D coordinate) = 1 :=
    ((exampleDerivation (F := F)).liftKaehlerDifferential_comp_D coordinate).trans
      derivation_coordinate
  have hD : D idempotent = 0 := by
    have he : (idempotent : ExampleRing F) * idempotent = idempotent := by
      simp [idempotent]
    have h := D.leibniz (a := idempotent) (b := idempotent)
    rw [he, ← add_smul, ← two_mul] at h
    have htwo : (2 : ExampleRing F) = 0 := by
      simpa only [map_ofNat, map_zero] using (algebraMap F (ExampleRing F)).congr_arg
        (show (2 : F) = 0 from CharP.cast_eq_zero F 2)
    rw [htwo, zero_mul] at h
    exact h.trans (zero_smul (ExampleRing F) (D idempotent))
  refine LinearEquiv.ofLinearMap l m ?_ ?_
  · apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply, hm, map_smul, ht, smul_eq_mul, mul_one]
    rfl
  · apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext_of_adjoin_eq_top {idempotent, coordinate} adjoin_idempotent_coordinate
    intro x hx
    have hx' : x = idempotent ∨ x = coordinate := by simpa using hx
    rcases hx' with rfl | rfl
    · change m (l (D idempotent)) = D idempotent
      rw [hD, map_zero, map_zero]
    · change m (l (D coordinate)) = D coordinate
      rw [ht, hm]
      exact one_smul (ExampleRing F) (D coordinate)

end

private noncomputable def differentialMap {R S R' S' : CommRingCat.{u}}
    {f : R ⟶ S} {g : R' ⟶ S'} {r : R ⟶ R'} {s : S ⟶ S'}
    (h : r ≫ g = f ≫ s) : CommRingCat.KaehlerDifferential f →ₛₗ[s.hom] CommRingCat.KaehlerDifferential g where
  toFun := CommRingCat.KaehlerDifferential.map h
  map_add' := (CommRingCat.KaehlerDifferential.map h).hom.map_add
  map_smul' := (CommRingCat.KaehlerDifferential.map h).hom.map_smul

private lemma differentialMap_d {R S R' S' : CommRingCat.{u}}
    {f : R ⟶ S} {g : R' ⟶ S'} {r : R ⟶ R'} {s : S ⟶ S'}
    (h : r ≫ g = f ≫ s) (x : S) :
    differentialMap h (CommRingCat.KaehlerDifferential.d x) = CommRingCat.KaehlerDifferential.d (s x) :=
  CommRingCat.KaehlerDifferential.map_d h x

private lemma differentialMap_leftInverse {R S R' S' : CommRingCat.{u}}
    {f : R ⟶ S} {g : R' ⟶ S'} (r : R ≅ R') (s : S ≅ S')
    (h : r.hom ≫ g = f ≫ s.hom) (h' : r.inv ≫ f = g ≫ s.inv) :
    Function.LeftInverse (differentialMap h') (differentialMap h) := by
  let m : CommRingCat.KaehlerDifferential f →ₗ[S] CommRingCat.KaehlerDifferential f :=
    { toFun := fun x => differentialMap h' (differentialMap h x)
      map_add' := by simp
      map_smul' := by
        intro a x
        simp only [map_smulₛₗ, RingHom.id_apply]
        change s.inv (s.hom a) • _ = _
        rw [← CommRingCat.comp_apply, s.hom_inv_id, CommRingCat.id_apply] }
  have hm : ModuleCat.ofHom m = 𝟙 (CommRingCat.KaehlerDifferential f) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    change differentialMap h' (differentialMap h (CommRingCat.KaehlerDifferential.d b)) =
      CommRingCat.KaehlerDifferential.d b
    rw [differentialMap_d, differentialMap_d, ← CommRingCat.comp_apply, s.hom_inv_id,
      CommRingCat.id_apply]
  intro x
  exact congrArg (fun v : CommRingCat.KaehlerDifferential f ⟶ CommRingCat.KaehlerDifferential f => v x) hm

private noncomputable def transportRankOne {R S R' S' : CommRingCat.{u}}
    {f : R ⟶ S} {g : R' ⟶ S'} (r : R ≅ R') (s : S ≅ S')
    (h : r.hom ≫ g = f ≫ s.hom) (H : CommRingCat.KaehlerDifferential g ≃ₗ[S'] S') :
    CommRingCat.KaehlerDifferential f ≃ₗ[S] S := by
  have h' : r.inv ≫ f = g ≫ s.inv := by
    calc
      r.inv ≫ f = r.inv ≫ (f ≫ s.hom) ≫ s.inv := by simp
      _ = g ≫ s.inv := by rw [← h]; simp
  let l : CommRingCat.KaehlerDifferential f →ₗ[S] S :=
    { toFun := fun x => s.inv (H (differentialMap h x))
      map_add' := by simp
      map_smul' := by
        intro a x
        simp only [map_smulₛₗ, RingHom.id_apply, smul_eq_mul, map_mul]
        rw [← CommRingCat.comp_apply, s.hom_inv_id, CommRingCat.id_apply] }
  apply LinearEquiv.ofBijective l
  have hi := differentialMap_leftInverse r s h h'
  have hj := differentialMap_leftInverse r.symm s.symm h' h
  exact s.commRingCatIsoToRingEquiv.symm.bijective.comp (H.bijective.comp ⟨hi.injective, hj.surjective⟩)

section

variable {F : Type u} [Field F]

private lemma mem_prime_dualNumbers (q : PrimeSpectrum (DualNumbers F)) (b : DualNumbers F) :
    b ∈ q.asIdeal ↔ b.fst = 0 := by
  constructor
  · intro hb
    by_contra h
    exact q.asIdeal.notMem_of_isUnit (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h)) hb
  · intro hb
    have h : b = inr b.snd := TrivSqZeroExt.ext (by simpa using hb) (by simp)
    rw [h]
    exact q.isPrime.mem_of_pow_mem 2 (by rw [pow_two, inr_mul_inr]; exact q.asIdeal.zero_mem)

private noncomputable instance : Unique (PrimeSpectrum (DualNumbers F)) where
  default := ⟨IsLocalRing.maximalIdeal (DualNumbers F), inferInstance⟩
  uniq q := PrimeSpectrum.ext (Ideal.ext fun b => (mem_prime_dualNumbers q b).trans (mem_prime_dualNumbers _ b).symm)

private noncomputable def leftPrime (p : PrimeSpectrum (Polynomial F)) : PrimeSpectrum (ExampleRing F) :=
  (primeSpectrumProd _ _).symm (Sum.inl p)

private noncomputable def rightPrime (q : PrimeSpectrum (DualNumbers F)) : PrimeSpectrum (ExampleRing F) :=
  (primeSpectrumProd _ _).symm (Sum.inr q)

private lemma leftPrime_le_leftPrime (p q : PrimeSpectrum (Polynomial F)) : leftPrime p ≤ leftPrime q ↔ p ≤ q := by
  change (leftPrime p).asIdeal ≤ (leftPrime q).asIdeal ↔ p.asIdeal ≤ q.asIdeal
  simp only [leftPrime, primeSpectrumProd_symm_inl_asIdeal]
  refine ⟨fun h z hz => ?_, Ideal.prod_mono_left⟩
  exact ((Ideal.mem_prod _ _).mp (h (x := (z, 0)) ((Ideal.mem_prod _ _).mpr ⟨hz, trivial⟩))).1

private lemma leftPrime_not_le_rightPrime (p : PrimeSpectrum (Polynomial F)) (q : PrimeSpectrum (DualNumbers F)) :
    ¬ leftPrime p ≤ rightPrime q := by
  change ¬ (leftPrime p).asIdeal ≤ (rightPrime q).asIdeal
  simp only [leftPrime, rightPrime, primeSpectrumProd_symm_inl_asIdeal, primeSpectrumProd_symm_inr_asIdeal]
  intro h
  exact q.asIdeal.one_notMem
    (((Ideal.mem_prod _ _).mp (h (x := (0, 1)) ((Ideal.mem_prod _ _).mpr ⟨p.asIdeal.zero_mem, trivial⟩))).2)

private lemma rightPrime_not_le_leftPrime (p : PrimeSpectrum (Polynomial F)) (q : PrimeSpectrum (DualNumbers F)) :
    ¬ rightPrime q ≤ leftPrime p := by
  change ¬ (rightPrime q).asIdeal ≤ (leftPrime p).asIdeal
  simp only [leftPrime, rightPrime, primeSpectrumProd_symm_inl_asIdeal, primeSpectrumProd_symm_inr_asIdeal]
  intro h
  exact p.asIdeal.one_notMem
    (((Ideal.mem_prod _ _).mp (h (x := (1, 0)) ((Ideal.mem_prod _ _).mpr ⟨trivial, q.asIdeal.zero_mem⟩))).1)

-- Strict chains of primes lie on one side of the product. The right side is a singleton.
private lemma exampleDimension : topologicalKrullDim (PrimeSpectrum (ExampleRing F)) = 1 := by
  have h₁ : Order.krullDim (PrimeSpectrum (Polynomial F)) = 1 := by
    change ringKrullDim (Polynomial F) = 1
    simp
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← h₁]
  change Order.krullDim (PrimeSpectrum (ExampleRing F)) = _
  apply le_antisymm
  · let pr : PrimeSpectrum (ExampleRing F) → PrimeSpectrum (Polynomial F) :=
      fun x => (primeSpectrumProd _ _ x).elim id (fun _ => ⟨⊥, inferInstance⟩)
    apply Order.krullDim_le_of_strictMono pr
    intro x y h
    obtain ⟨x, rfl⟩ := (primeSpectrumProd (Polynomial F) (DualNumbers F)).symm.surjective x
    obtain ⟨y, rfl⟩ := (primeSpectrumProd (Polynomial F) (DualNumbers F)).symm.surjective y
    rcases x with p | p <;> rcases y with q | q
    · change leftPrime p < leftPrime q at h
      have hpq : p < q := (lt_iff_le_not_ge).mpr
        ⟨(leftPrime_le_leftPrime _ _).mp h.le, fun hqp => h.not_ge ((leftPrime_le_leftPrime _ _).mpr hqp)⟩
      simpa [pr] using hpq
    · exact (leftPrime_not_le_rightPrime p q h.le).elim
    · exact (rightPrime_not_le_leftPrime q p h.le).elim
    · have hqp : q = p := Subsingleton.elim _ _
      subst q
      exact (lt_irrefl _ h).elim
  · apply Order.krullDim_le_of_strictMono leftPrime
    intro p q h
    simpa [lt_iff_le_not_ge, leftPrime_le_leftPrime] using h

private noncomputable def badPoint : PrimeSpectrum (ExampleRing F) := rightPrime default

private lemma badPoint_mem_components :
    ({badPoint (F := F)} : Set (PrimeSpectrum (ExampleRing F))) ∈ irreducibleComponents (PrimeSpectrum (ExampleRing F)) := by
  let E : PrimeSpectrum (ExampleRing F) ≃ₜ PrimeSpectrum (Polynomial F) ⊕ PrimeSpectrum (DualNumbers F) :=
    primeSpectrumProdHomeo
  have hsingleton : E ⁻¹' (range Sum.inr) = {badPoint} := by
    ext x
    constructor
    · rintro ⟨y, hy⟩
      apply Set.mem_singleton_iff.mpr
      apply E.injective
      rw [← hy]
      rw [Unique.eq_default y]
      exact (E.apply_symm_apply _).symm
    · rintro (rfl : x = badPoint)
      exact ⟨default, (E.apply_symm_apply _).symm⟩
  have ho : IsOpen ({badPoint} : Set (PrimeSpectrum (ExampleRing F))) :=
    hsingleton ▸ isOpen_range_inr.preimage E.continuous
  have hc : IsClosed ({badPoint} : Set (PrimeSpectrum (ExampleRing F))) :=
    hsingleton ▸ isClosed_range_inr.preimage E.continuous
  refine ⟨isIrreducible_singleton, ?_⟩
  intro S hS hsub
  have hh := isPreirreducible_iff_isClosed_union_isClosed.mp hS.isPreirreducible
    {badPoint} {badPoint}ᶜ hc ho.isClosed_compl (by simp)
  rcases hh with h | h
  · exact h
  · exact ((h (hsub (mem_singleton badPoint))) (mem_singleton badPoint)).elim

private lemma dim_of_unique (T : Type*) [TopologicalSpace T] [Unique T] :
    topologicalKrullDim T = 0 := by
  let E : T ≃ₜ PrimeSpectrum (ZMod 2) := Homeomorph.homeomorphOfUnique _ _
  rw [E.isHomeomorph.topologicalKrullDim_eq,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

private lemma badPoint_dimension : topologicalKrullDim ({badPoint (F := F)} : Set (PrimeSpectrum (ExampleRing F))) = 0 := by
  let : Unique ({badPoint} : Set (PrimeSpectrum (ExampleRing F))) :=
    ⟨⟨⟨badPoint, mem_singleton _⟩⟩, fun x => Subtype.ext (mem_singleton_iff.mp x.property)⟩
  exact dim_of_unique _

private lemma base_dimension :
    topologicalKrullDim (univ : Set (PrimeSpectrum F)) = 0 := by
  let : Unique (univ : Set (PrimeSpectrum F)) :=
    ⟨⟨⟨default, mem_univ _⟩⟩, fun x => Subtype.ext (Unique.eq_default x.val)⟩
  exact dim_of_unique _

end

section

private noncomputable def structureMap (F : Type u) [Field F] : CommRingCat.of F ⟶ CommRingCat.of (ExampleRing F) :=
  CommRingCat.ofHom (algebraMap F (ExampleRing F))

variable {F : Type u} [Field F]

private lemma rankOne [CharP F 2] :
    OMA.S_mo_107273.RelativeDifferentialsLocallyFreeOfRank (Spec.map (structureMap F)) 1 := by
  let X := Spec (CommRingCat.of (ExampleRing F))
  let Y := Spec (CommRingCat.of F)
  intro x
  let e : (⊤ : X.Opens) ≤ (Spec.map (structureMap F)) ⁻¹ᵁ (⊤ : Y.Opens) := by simp
  refine ⟨⊤, isAffineOpen_top Y, ⊤, isAffineOpen_top X, by simp, e, ⟨?_⟩⟩
  -- The affine global-section isomorphisms identify the restriction map with the algebra map.
  let g := (Spec.map (structureMap F)).appLE ⊤ ⊤ e
  have hg : g = (Spec.map (structureMap F)).appTop := (Scheme.Hom.app_eq_appLE (Spec.map (structureMap F)) (U := ⊤)).symm
  let i := Scheme.ΓSpecIso (CommRingCat.of F)
  let j := Scheme.ΓSpecIso (CommRingCat.of (ExampleRing F))
  have hc : i.hom ≫ (structureMap F) = g ≫ j.hom := by
    rw [hg]
    exact (Scheme.ΓSpecIso_naturality (structureMap F)).symm
  have hH : CommRingCat.KaehlerDifferential (structureMap F)
      ≃ₗ[CommRingCat.of (ExampleRing F)] (CommRingCat.of (ExampleRing F) : CommRingCat) := by
    unfold CommRingCat.KaehlerDifferential
    change (letI := (algebraMap F (ExampleRing F)).toAlgebra
      _root_.KaehlerDifferential F (ExampleRing F) ≃ₗ[ExampleRing F] ExampleRing F)
    rw [toAlgebra_algebraMap]
    exact exampleDifferentials
  exact (transportRankOne i j hc hH).trans (LinearEquiv.funUnique (Fin 1) _ _).symm

private lemma fiberDimension (y : Spec (CommRingCat.of F)) :
    topologicalKrullDim ((Spec.map (structureMap F)).fiber y) = (1 : WithBot ℕ∞) := by
  let f := Spec.map (structureMap F)
  have h : f ⁻¹' {y} = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  rw [(f.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq, h]
  let e : (Set.univ : Set (Spec (CommRingCat.of (ExampleRing F)))) ≃ₜ Spec (CommRingCat.of (ExampleRing F)) :=
    Homeomorph.Set.univ _
  rw [e.isHomeomorph.topologicalKrullDim_eq]
  exact exampleDimension

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107273.main) := by
  intro h
  -- Lift the two-element field to the universe of the asserted statement.
  let F := ULift (ZMod 2)
  let X := Spec (CommRingCat.of (ExampleRing F))
  let Y := Spec (CommRingCat.of F)
  let f : X ⟶ Y := Spec.map (structureMap F)
  let : Algebra.FiniteType F (ExampleRing F) := by
    classical
    refine ⟨⟨{idempotent, coordinate}, ?_⟩⟩
    simpa using (adjoin_idempotent_coordinate (F := F))
  let : LocallyOfFiniteType f :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  let : QuasiCompact f := inferInstanceAs (QuasiCompact (Spec.map (structureMap F)))
  let : Module.Free F (ExampleRing F) := Module.Free.of_divisionRing F (ExampleRing F)
  let : Flat f := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (Module.Flat.of_free : Module.Flat F (ExampleRing F)))
  have hC : ({badPoint (F := F)} : Set X) ∈ irreducibleComponents X :=
    badPoint_mem_components
  have hD : (Set.univ : Set Y) ∈ irreducibleComponents Y := by
    change (Set.univ : Set (PrimeSpectrum F)) ∈ irreducibleComponents (PrimeSpectrum F)
    rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  have hEq := h F f (𝟙 Y) f (Category.comp_id f) 1 rankOne fiberDimension hC hD
    (Set.subset_univ _)
  have hBad : topologicalKrullDim ({badPoint (F := F)} : Set X) = 0 :=
    badPoint_dimension (F := F)
  have hBase : topologicalKrullDim (Set.univ : Set Y) = 0 :=
    base_dimension (F := F)
  rw [hBad, hBase] at hEq
  simp at hEq
