import OMAStatements.S_mo_279597
import Mathlib

-- Problem: mo-279597
-- Upstream: https://mathoverflow.net/questions/279597
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_279597

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_279597
open scoped nonZeroDivisors

universe u

private noncomputable def padicRing (p : ℕ) [Fact p.Prime] :
    ValuationSubring (ULift.{u} ℚ_[p]) where
  toSubring := (PadicInt.subring p).comap ULift.ringEquiv.toRingHom
  mem_or_inv_mem' x := by
    change ‖x.down‖ ≤ 1 ∨ ‖(x⁻¹).down‖ ≤ 1
    by_cases h : ‖x.down‖ ≤ 1
    · exact Or.inl h
    · exact Or.inr (by simpa [norm_inv] using inv_le_one_of_one_le₀ (le_of_not_ge h))

private def padicRingEquiv (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* padicRing.{u} p where
  toFun x := ⟨ULift.up x.val, x.property⟩
  invFun x := ⟨x.val.down, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

private theorem genericOpen {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom A.subtype)) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let : IsLocalization.Away π K := by
    constructor
    constructor
    · rintro ⟨x, ⟨n, rfl⟩⟩
      exact isUnit_iff_ne_zero.mpr
        (fun h => (pow_ne_zero n hπ.ne_zero) (A.subtype_injective (by simpa using h)))
    · intro z
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj A⁰ z
      obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (mem_nonZeroDivisors_iff_ne_zero.mp b.property) hπ
      refine ⟨⟨a * (v⁻¹ : Aˣ), ⟨π ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
      change z * algebraMap A K (π ^ n) = algebraMap A K (a * (v⁻¹ : Aˣ))
      change z * algebraMap A K b.val = algebraMap A K a at hab
      rw [hv, map_mul, mul_left_comm] at hab
      have hvK : IsUnit (algebraMap A K (v : A)) := v.isUnit.map _
      apply (mul_right_inj' hvK.ne_zero).mp
      rw [hab, map_mul, ← mul_assoc, ← map_mul]
      simp [mul_comm (v : A)]
    · intro x y h
      exact ⟨1, by simp [IsFractionRing.injective A K h]⟩
  exact IsOpenImmersion.of_isLocalization π

private theorem specialEmpty {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] :
    IsEmpty ↑(pullback (Spec.map (CommRingCat.ofHom A.subtype))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  apply Scheme.isEmpty_pullback
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hp : π ∈ (IsLocalRing.maximalIdeal A) := mem_nonunits_iff.mpr hπ.not_isUnit
  have hyπ : π ∈ ((Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) y).asIdeal := by
    change IsLocalRing.residue A π ∈ y.asIdeal
    rw [(IsLocalRing.residue_eq_zero_iff π).mpr hp]
    exact y.asIdeal.zero_mem
  rw [hy] at hyπ
  change A.subtype π ∈ x.asIdeal at hyπ
  exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hyπ
    (isUnit_iff_ne_zero.mpr (fun h => hπ.ne_zero (A.subtype_injective (by simpa using h)))))

end OMA.Aux_mo_279597

namespace OMA.Aux_mo_279597

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_279597

universe u

private theorem coversPoint {X : Scheme.{u}} {W : X.Etale} {S : Sieve W}
    (hS : S ∈ X.smallEtaleTopology W) (x : W.left) :
    ∃ (V : X.Etale) (f : V ⟶ W) (_y : V.left), S f := by
  obtain ⟨J, V, f, rfl⟩ := S.exists_eq_ofArrows
  have hall := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mp hS
  have hx : x ∈ ⋃ i, Set.range (f i).left := by rw [hall]; trivial
  obtain ⟨i, y, _⟩ := Set.mem_iUnion.mp hx
  exact ⟨V i, f i, y, Sieve.ofArrows_mk _ _ i⟩

private theorem emptySheaf {Z : Scheme.{u}} [IsEmpty Z] (F : EtaleSheaves Z) :
    IsZero F := by
  refine (Sheaf.isTerminalOfEqTop ?_ F).isZero
  rw [GrothendieckTopology.eq_top_iff]
  intro W
  let V : PEmpty.{1} → Z.Etale := PEmpty.elim
  let f : ∀ i, V i ⟶ W := fun i => nomatch i
  have h := (Scheme.ofArrows_mem_smallEtaleTopology_iff (Z := V) f).mpr
  have hEmpty : IsEmpty W.left := Function.isEmpty (show W.left → Z from W.hom)
  have hs : Sieve.ofArrows V f = ⊥ := by
    ext T g
    constructor
    · rintro ⟨_, _, _, ⟨i⟩, _⟩
      exact i.elim
    · exact False.elim
  rw [hs] at h
  exact h (Set.eq_univ_of_forall (fun x => (hEmpty.false x).elim))

private theorem constUnitInj {X : Scheme.{u}} {W : X.Etale} (x : W.left)
    (G : AddCommGrpCat.{u + 1}) :
    Function.Injective ((toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj G)).app (Opposite.op W)) := by
  intro a b hab
  have h := Presheaf.equalizerSieve_mem X.smallEtaleTopology _ a b hab
  obtain ⟨_, f, _, hf⟩ := coversPoint h x
  simpa [Presheaf.equalizerSieve] using hf

private abbrev Integral : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} ℤ)
private abbrev Coeff : AddCommGrpCat.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} (ZMod 2))

private def reduceTwo : Integral.{u} ⟶ Coeff.{u} :=
  AddCommGrpCat.ofHom
    { toFun := fun x => ULift.up (x.down : ZMod 2)
      map_zero' := by change ULift.up ((0 : ℤ) : ZMod 2) = 0; rfl
      map_add' := fun x y => by
        change ULift.up ((x.down + y.down : ℤ) : ZMod 2) =
          ULift.up (x.down : ZMod 2) + ULift.up (y.down : ZMod 2)
        exact congrArg ULift.up (Int.cast_add _ _) }

private noncomputable def directPresheafSection {U X : Scheme.{u}} (j : U ⟶ X)
    {G : EtaleSheaves U} (m : constantEtaleSheaf U Coeff.{u} ⟶ G) :
    (Functor.const X.Etaleᵒᵖ).obj Integral.{u} ⟶ (etaleBaseChange j).op ⋙ G.obj :=
  (Functor.const X.Etaleᵒᵖ).map reduceTwo.{u} ≫
    Functor.whiskerLeft (etaleBaseChange j).op (toSheafify U.smallEtaleTopology
      ((Functor.const U.Etaleᵒᵖ).obj Coeff.{u}) ≫ m.hom)

private noncomputable def directSection {U X : Scheme.{u}} (j : U ⟶ X)
    {G : EtaleSheaves U} (m : constantEtaleSheaf U Coeff.{u} ⟶ G) :
    constantEtaleSheaf X Integral.{u} ⟶ (etaleDirectImage j).obj G :=
  (presheafToSheaf X.smallEtaleTopology _).map (directPresheafSection j m)

private theorem directSection_comp {U X : Scheme.{u}} (j : U ⟶ X)
    {G H : EtaleSheaves U} (m : constantEtaleSheaf U Coeff.{u} ⟶ G) (f : G ⟶ H) :
    directSection j m ≫ (etaleDirectImage j).map f = directSection j (m ≫ f) := by
  let L := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u+1}
  change L.map (directPresheafSection j m) ≫ L.map
    (Functor.whiskerLeft (etaleBaseChange j).op f.hom) = L.map (directPresheafSection j (m ≫ f))
  rw [← L.map_comp]
  rfl

private theorem directSection_zero {U X : Scheme.{u}} (j : U ⟶ X) (G : EtaleSheaves U) :
    directSection j (0 : constantEtaleSheaf U Coeff.{u} ⟶ G) = 0 := by
  have h : directPresheafSection j (0 : constantEtaleSheaf U Coeff.{u} ⟶ G) = 0 := by
    ext W x
    simp only [directPresheafSection, show (0 : constantEtaleSheaf U Coeff.{u} ⟶ G).hom =
      (0 : (constantEtaleSheaf U Coeff.{u}).obj ⟶ G.obj) from rfl]
    rfl
  exact (congrArg (fun f => (presheafToSheaf X.smallEtaleTopology _).map f) h).trans
    (Functor.map_zero _ _ _)

private theorem directSection_ne_zero {U X : Scheme.{u}} (j : U ⟶ X) [IsIso j]
    [Nonempty X] {G : EtaleSheaves U} (m : constantEtaleSheaf U Coeff.{u} ⟶ G)
    [Mono m] : directSection j m ≠ 0 := by
  let P := (Functor.const X.Etaleᵒᵖ).obj Integral.{u}
  let Q := (etaleBaseChange j).op ⋙ G.obj
  let τ : P ⟶ Q := directPresheafSection j m
  intro hz
  change (presheafToSheaf X.smallEtaleTopology _).map τ = 0 at hz
  have hzero : τ ≫ toSheafify X.smallEtaleTopology Q = 0 := by
    rw [toSheafify_naturality]
    change _ ≫ (sheafToPresheaf X.smallEtaleTopology _).map
      ((presheafToSheaf X.smallEtaleTopology _).map τ) = 0
    rw [hz, Functor.map_zero, comp_zero]
  let W : X.Etale := (MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X)))
  let a : ToType (P.obj (Opposite.op W)) := ULift.up 1
  let b : ToType (P.obj (Opposite.op W)) := 0
  have h : (τ ≫ toSheafify X.smallEtaleTopology Q).app (Opposite.op W) a =
      (τ ≫ toSheafify X.smallEtaleTopology Q).app (Opposite.op W) b := by simp [hzero]
  have hS := Presheaf.equalizerSieve_mem X.smallEtaleTopology
    (toSheafify X.smallEtaleTopology Q) (τ.app (Opposite.op W) a) (τ.app (Opposite.op W) b) h
  obtain ⟨V, f, y, hf⟩ := coversPoint hS (show W.left from Classical.choice ‹Nonempty X›)
  have hnat (c : ToType (P.obj (Opposite.op W))) :
      Q.map f.op (τ.app (Opposite.op W) c) = τ.app (Opposite.op V) c := by
    have hn : P.map f.op ≫ τ.app (Opposite.op V) =
        τ.app (Opposite.op W) ≫ Q.map f.op := τ.naturality f.op
    exact (congrArg (fun g : P.obj (Opposite.op W) ⟶ Q.obj (Opposite.op V) => g c) hn).symm
  have heq : τ.app (Opposite.op V) a = τ.app (Opposite.op V) b :=
    (hnat a).symm.trans (hf.trans (hnat b))
  let T := (etaleBaseChange j).obj V
  have t : T.left := by
    change ↑(pullback V.hom j)
    exact pullback.lift (𝟙 _) (V.hom ≫ inv j) (by simp) y
  have hm : Function.Injective (m.hom.app (Opposite.op T)) :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hne : (1 : ULift.{u + 1} (ZMod 2)) ≠ 0 := one_ne_zero
  apply hne
  apply constUnitInj t Coeff.{u}
  apply hm
  change (m.hom.app (Opposite.op T))
    ((toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj Coeff.{u})).app
      (Opposite.op T) (1 : ULift.{u+1} (ZMod 2))) = (m.hom.app (Opposite.op T))
    ((toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj Coeff.{u})).app
      (Opposite.op T) 0)
  have ha : reduceTwo.{u} a = (1 : ULift.{u+1} (ZMod 2)) := by
    change ULift.up ((1 : ℤ) : ZMod 2) = 1
    exact congrArg ULift.up Int.cast_one
  let φ := fun c : ULift.{u+1} (ZMod 2) => (m.hom.app (Opposite.op T))
    ((toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj Coeff.{u})).app
      (Opposite.op T) c)
  change φ 1 = φ 0
  have hφ : φ (reduceTwo.{u} a) = φ 0 := heq
  exact (congrArg φ ha.symm).trans hφ

end OMA.Aux_mo_279597

namespace OMA.Aux_mo_279597

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_279597
open HomologicalComplex

universe u

private theorem emptyDerived {Z : Scheme.{u}} [IsEmpty Z] [HasDerivedCategory (EtaleSheaves Z)]
    (K : CochainComplex (EtaleSheaves Z) ℤ) :
    IsZero (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ _).obj K)) := by
  apply Functor.map_isZero
  apply Functor.map_isZero
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro i
  exact (emptySheaf (K.X i)).eq_of_src _ _

private theorem noRestrictionBijection {X U Z : Scheme.{u}} [Nonempty X] [IsEmpty Z]
    (j : U ⟶ X) [IsIso j] (s : Z ⟶ X) : ¬ nearbyCycleRestrictionBijective j s 0 2 := by
  let := HasDerivedCategory.standard (EtaleSheaves Z)
  intro h
  obtain ⟨I, hI⟩ := h
  let c := ComplexShape.up ℤ
  let e := ComplexShape.embeddingUpNat
  let F := constantEtaleSheaf U Coeff.{u}
  let G := etaleDirectImage j
  let L := I.cocomplex.extend e
  let K := (G.mapHomologicalComplex c).obj L
  let A := constantEtaleSheaf X Integral.{u}
  let Q := HomotopyCategory.quotient (EtaleSheaves X) c
  let R := (etaleInverseImage s).mapHomotopyCategory c ⋙ DerivedCategory.Qh
  let m : F ⟶ I.cocomplex.X 0 :=
    (singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0
  have hι : Mono (I.ι.f 0) := mono_of_isLimit_fork I.isLimitKernelFork
  have : Mono m := by
    change Mono ((singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0)
    infer_instance
  let E₀ : K.X 0 ≅ G.obj (I.cocomplex.X 0) :=
    G.mapIso (I.cocomplex.extendXIso e (show e.f 0 = 0 from rfl))
  let E₁ : K.X 1 ≅ G.obj (I.cocomplex.X 1) :=
    G.mapIso (I.cocomplex.extendXIso e (show e.f 1 = 1 from rfl))
  let α : A ⟶ K.X 0 := directSection j m ≫ E₀.inv
  have hα : α ≠ 0 := by
    intro hz
    apply directSection_ne_zero j m
    apply (cancel_mono E₀.inv).mp
    exact hz.trans (by simp)
  have hcycle (i : ℤ) (hi : c.Rel 0 i) : α ≫ K.d 0 i = (0 : A ⟶ K.X i) := by
    have hi' : i = 1 := by change (0 : ℤ) + 1 = i at hi; omega
    subst i
    have hdiff : E₀.inv ≫ K.d 0 1 = G.map (I.cocomplex.d 0 1) ≫ E₁.inv := by
      have hh := I.cocomplex.extend_d_eq e (show e.f 0 = 0 from rfl)
        (show e.f 1 = 1 from rfl)
      change G.map _ ≫ G.map ((I.cocomplex.extend e).d 0 1) = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp, hh, Iso.inv_hom_id_assoc]
    have hm : m ≫ I.cocomplex.d 0 1 = 0 := by
      change ((singleObjXSelf (ComplexShape.up ℕ) 0 F).inv ≫ I.ι.f 0) ≫ I.cocomplex.d 0 1 = 0
      rw [Category.assoc, I.ι_f_zero_comp_complex_d, comp_zero]
    change (directSection j m ≫ E₀.inv) ≫ K.d 0 1 = 0
    rw [Category.assoc, hdiff, ← Category.assoc, directSection_comp, hm, directSection_zero, zero_comp]
  let g : (single (EtaleSheaves X) c 0).obj A ⟶ K := mkHomFromSingle α hcycle
  have hg : Q.map g ≠ 0 := by
    intro hz
    obtain ⟨ht⟩ := (HomotopyCategory.quotient_map_eq_zero_iff g).mp hz
    have hneg : IsZero (K.X (-1)) := G.map_isZero
      (I.cocomplex.isZero_extend_X e (-1) (fun n hn => by
        change (n : ℤ) = -1 at hn
        omega))
    have hcomm := ht.comm 0
    rw [dNext_eq _ (show c.Rel 0 1 from rfl), prevD_eq _ (show c.Rel (-1) 0 from rfl),
      single_obj_d, zero_comp, hneg.eq_of_src (K.d (-1) 0) 0, comp_zero] at hcomm
    have hgf : g.f 0 = 0 := by simpa using hcomm
    have hgf' : (singleObjXSelf c 0 A).hom ≫ α = 0 := by
      simpa only [g, mkHomFromSingle_f] using hgf
    exact hα ((cancel_epi (singleObjXSelf c 0 A).hom).mp (by simpa using hgf'))
  let σ : (shiftFunctor (HomotopyCategory (EtaleSheaves X) c) (0 : ℤ)).obj (Q.obj K) ≅
      Q.obj K := (shiftFunctorZero _ ℤ).app _
  have hz : IsZero (R.obj ((HomotopyCategory.singleFunctor (EtaleSheaves X) 0).obj A)) :=
    emptyDerived ((etaleInverseImage s).mapHomologicalComplex c |>.obj
      ((single (EtaleSheaves X) c 0).obj A))
  have hi := hI.injective
  change Function.Injective (fun f :
    (HomotopyCategory.singleFunctor (EtaleSheaves X) 0).obj A ⟶
      (shiftFunctor _ (0 : ℤ)).obj (Q.obj K) => R.map f) at hi
  have hzero : Q.map g ≫ σ.inv = 0 :=
    hi (a₁ := Q.map g ≫ σ.inv) (a₂ := 0) (hz.eq_of_src _ _)
  apply hg
  exact (cancel_mono σ.inv).mp (by simpa using hzero)

private theorem padicCounterexample : ¬ (type_of% @OMA.S_mo_279597.main.{u}) := by
  intro h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := ULift.{u} ℚ_[2]
  let d : K ≃+* ℚ_[2] := ULift.ringEquiv
  let nK : NormedField K := NormedField.induced K ℚ_[2] d d.injective
  have hd : Isometry d := fun _ _ => rfl
  have cK : CompleteSpace K :=
    (hd.isUniformInducing.completeSpace_congr d.surjective).mpr inferInstance
  have uK : IsUltrametricDist K := ⟨fun x y z => by
    change dist (d x) (d z) ≤ max (dist (d x) (d y)) (dist (d y) (d z))
    exact IsUltrametricDist.dist_triangle_max _ _ _⟩
  let B := padicRing.{u} 2
  let : IsDiscreteValuationRing B := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (padicRingEquiv.{u} 2)
  let f := Spec.map (CommRingCat.ofHom B.subtype)
  have : IsOpenImmersion f := genericOpen B
  have : Smooth f := inferInstance
  have : IsEmpty ↑(pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B)))) :=
    specialEmpty B
  have : Nonempty ↑(Spec (CommRingCat.of K)) := inferInstance
  have : IsIso (pullback.fst f f) := inferInstance
  have he : Isometry (d.symm.toRingHom : ℚ_[2] → K) := fun _ _ => rfl
  have hB (x : K) : x ∈ B ↔ ‖x‖ ≤ 1 := Iff.rfl
  apply noRestrictionBijection (pullback.fst f f)
    (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue B))))
  exact @h 2 ‹Fact (Nat.Prime 2)› K nK uK cK d.symm.toRingHom he B _ hB _ f _ 0 2 (by decide)

end OMA.Aux_mo_279597

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279597.main) := by
  exact OMA.Aux_mo_279597.padicCounterexample
