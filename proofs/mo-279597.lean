import OMAStatements.S_mo_279597

/- Crux. For every universe u, every X, U, Z : Scheme.{u}, and all
   j : U ⟶ X and s : Z ⟶ X, assume j is an isomorphism, X has a point,
   and Z is empty. For every injective resolution I of the constant étale
   sheaf with value ULift.{u + 1} (ZMod 2) on U, let C be the image of
   I.cocomplex.extend ComplexShape.embeddingUpNat under etaleDirectImage j
   in the homotopy category. Let L be the constant étale sheaf with value
   ULift.{u + 1} ℤ on X, placed in degree zero. There exist distinct
   morphisms L ⟶ C in the homotopy category whose images under
   (etaleInverseImage s).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
   DerivedCategory.Qh coincide. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open OMA.S_mo_279597
universe u
noncomputable section

private theorem coveringPoint {X : Scheme.{u}} {W : X.Etale}
    {R : Sieve W} (hR : R ∈ X.smallEtaleTopology W) (w : W.left) :
    ∃ (V : X.Etale) (f : V ⟶ W), R f ∧ Nonempty V.left := by
  let ι := Σ V : X.Etale, {f : V ⟶ W // R f}
  let V : ι → X.Etale := fun i => i.1
  let f : ∀ i, V i ⟶ W := fun i => i.2.1
  have hr : Sieve.ofArrows V f = R := by
    apply le_antisymm
    · rintro Y g ⟨Z, a, b, ⟨i⟩, rfl⟩
      exact R.downward_closed i.2.2 a
    · intro Y g hg
      exact Sieve.ofArrows_mk V f ⟨Y, g, hg⟩
  have hcov := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mp (hr.symm ▸ hR)
  have hw : w ∈ ⋃ i, Set.range (f i).left := hcov.symm ▸ Set.mem_univ w
  obtain ⟨i, v, hv⟩ := Set.mem_iUnion.mp hw
  exact ⟨i.1, i.2.1, i.2.2, ⟨v⟩⟩

private theorem emptyTopology (Z : Scheme.{u}) [IsEmpty Z] :
    Z.smallEtaleTopology = ⊤ := by
  rw [GrothendieckTopology.eq_top_iff]
  intro W
  let _ : IsEmpty W.left := ⟨fun w => isEmptyElim (show Z from W.hom w)⟩
  let E : PEmpty.{1} → Z.Etale := PEmpty.elim
  let fs : ∀ a, E a ⟶ W := fun a => PEmpty.elim a
  have h : Sieve.ofArrows _ fs ∈ Z.smallEtaleTopology W :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff fs).mpr
      (Set.eq_univ_of_forall fun w => isEmptyElim w)
  have hs : Sieve.ofArrows _ fs = ⊥ := by
    ext V f
    exact ⟨fun ⟨_, _, _, ⟨a⟩, _⟩ => PEmpty.elim a, False.elim⟩
  rwa [hs] at h

private theorem homotopySubsingleton (Z : Scheme.{u}) [IsEmpty Z]
    (P Q : HomotopyCategory (EtaleSheaves Z) (ComplexShape.up ℤ)) :
    Subsingleton (P ⟶ Q) := by
  constructor
  intro f g
  rw [← HomotopyCategory.quotient_map_out f, ← HomotopyCategory.quotient_map_out g]
  apply congrArg ((HomotopyCategory.quotient (EtaleSheaves Z) (ComplexShape.up ℤ)).map)
  apply HomologicalComplex.Hom.ext
  funext i
  exact (Sheaf.isTerminalOfEqTop (emptyTopology Z) (Q.as.X i)).hom_ext _ _

private theorem constUnit_injective {X : Scheme.{u}} (W : X.Etale) [Nonempty W.left]
    (M : AddCommGrpCat.{u + 1}) :
    Function.Injective ((toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj M)).app (op W)) := by
  intro a b hab
  have hc := Presheaf.equalizerSieve_mem X.smallEtaleTopology _ a b hab
  obtain ⟨V, f, hf, _⟩ := coveringPoint hc (Classical.choice (inferInstance : Nonempty W.left))
  exact hf

private theorem sheafify_nonzero {X : Scheme.{u}} (W : X.Etale) [Nonempty W.left]
    {M : AddCommGrpCat.{u + 1}} {P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    (α : (Functor.const X.Etaleᵒᵖ).obj M ⟶ P) (a : M)
    (ha : ∀ (V : X.Etale), Nonempty V.left → α.app (op V) a ≠ 0) :
    (presheafToSheaf X.smallEtaleTopology _).map α ≠ 0 := by
  intro h
  let η := toSheafify X.smallEtaleTopology P
  have hn : α ≫ η = 0 := by
    have hh := congrArg (fun k => k.hom) h
    change sheafifyMap X.smallEtaleTopology α = 0 at hh
    rw [toSheafify_naturality, hh, comp_zero]
  have hz : η.app (op W) (α.app (op W) a) = η.app (op W) 0 := by
    have he := congrArg (fun k => k.app (op W) a) hn
    simpa only [NatTrans.comp_app, AddCommGrpCat.comp_apply, zero_app, AddCommGrpCat.zero_apply,
      map_zero] using he
  have hc := Presheaf.equalizerSieve_mem X.smallEtaleTopology η _ _ hz
  obtain ⟨V, f, hf, hV⟩ := coveringPoint hc (Classical.choice (inferInstance : Nonempty W.left))
  apply ha V hV
  change P.map f.op (α.app (op W) a) = P.map f.op 0 at hf
  have he := congrArg (fun k : M ⟶ P.obj (op V) => k a) (α.naturality f.op)
  simpa using he.trans hf

private theorem nonzeroConstantMap {X U : Scheme.{u}} [Nonempty X] (j : U ⟶ X) [IsIso j] :
    ∃ α : constantEtaleSheaf X (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶
      (etaleDirectImage j).obj (constantEtaleSheaf U (AddCommGrpCat.of (ULift.{u + 1} (ZMod 2)))),
      α ≠ 0 := by
  let L := AddCommGrpCat.of (ULift.{u + 1} ℤ)
  let M := AddCommGrpCat.of (ULift.{u + 1} (ZMod 2))
  let m : L ⟶ M := AddCommGrpCat.ofHom
    { toFun := fun x : ULift.{u + 1} ℤ => ULift.up (x.down : ZMod 2)
      map_zero' := by change ULift.up ((0 : ℤ) : ZMod 2) = 0; rw [Int.cast_zero]; rfl
      map_add' := by
        intro x y
        change ULift.up ((x.down + y.down : ℤ) : ZMod 2) =
          ULift.up (x.down : ZMod 2) + ULift.up (y.down : ZMod 2)
        rw [Int.cast_add]
        rfl }
  let η := toSheafify U.smallEtaleTopology ((Functor.const U.Etaleᵒᵖ).obj M)
  let α := (Functor.const X.Etaleᵒᵖ).map m ≫ Functor.whiskerLeft (etaleBaseChange j).op η
  refine ⟨(presheafToSheaf X.smallEtaleTopology _).map α, ?_⟩
  let W := Scheme.Etale.mk (𝟙 X)
  let _ : Nonempty W.left := ‹Nonempty X›
  apply sheafify_nonzero W α (ULift.up 1)
  intro V hV hz
  let V' := (etaleBaseChange j).obj V
  let _ : Nonempty V'.left := ⟨(inv (pullback.fst V.hom j)) (Classical.choice hV)⟩
  change η.app (op V') (m (ULift.up 1)) = 0 at hz
  have h0 : η.app (op V') (m (ULift.up 1)) = η.app (op V') 0 := by simpa using hz
  have hh := constUnit_injective V' M h0
  have h1 : (1 : ZMod 2) = 0 := by
    have he : ((1 : ℤ) : ZMod 2) = 0 :=
      congrArg (fun z : ULift.{u + 1} (ZMod 2) => z.down) hh
    rwa [Int.cast_one] at he
  exact one_ne_zero h1

private theorem valuationAway {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] (r : A) (hr : Irreducible r) : IsLocalization.Away r K := by
  apply IsLocalization.Away.mk r (isUnit_iff_ne_zero.mpr (A.subtype_injective.ne hr.ne_zero))
  · intro z
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) z
    obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property) hr
    refine ⟨n, a * v, ?_⟩
    rw [← map_pow, ← hv, map_mul, ← mul_assoc, h, map_mul]
  · intro a b h
    exact ⟨0, congrArg (fun z => r ^ 0 * z) (A.subtype_injective h)⟩

private theorem specialEmpty {K : Type u} [Field K] (A : ValuationSubring K)
    [IsDiscreteValuationRing A] (r : A) (hr : Irreducible r) :
    IsEmpty ↑(pullback (Spec.map (CommRingCat.ofHom A.subtype))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))) : Scheme.{u}) := by
  apply Scheme.isEmpty_pullback
  rw [Set.disjoint_left]
  rintro x ⟨y, rfl⟩ ⟨z, hz⟩
  have hrz : r ∈ (PrimeSpectrum.comap (IsLocalRing.residue A) z).asIdeal := by
    change IsLocalRing.residue A r ∈ z.asIdeal
    rw [(IsLocalRing.residue_eq_zero_iff r).mpr
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer r).mp hr ▸ Ideal.subset_span (by simp))]
    exact z.asIdeal.zero_mem
  change PrimeSpectrum.comap (IsLocalRing.residue A) z = PrimeSpectrum.comap A.subtype y at hz
  rw [hz] at hrz
  change A.subtype r ∈ y.asIdeal at hrz
  exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem hrz
    (isUnit_iff_ne_zero.mpr (A.subtype_injective.ne hr.ne_zero)))

private theorem restrictionFails {X U Z : Scheme.{u}} (j : U ⟶ X) (s : Z ⟶ X)
    [IsIso j] [Nonempty X] [IsEmpty Z] :
    ¬ nearbyCycleRestrictionBijective j s 0 2 := by
  intro H
  obtain ⟨I, hI⟩ := H
  obtain ⟨α, hα⟩ := nonzeroConstantMap j
  let _ := HasDerivedCategory.standard (EtaleSheaves Z)
  let D := etaleDirectImage j
  let K := I.cochainComplex
  let C := (D.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let J := constantEtaleSheaf X (AddCommGrpCat.of (ULift.{u + 1} ℤ))
  let Q := HomotopyCategory.quotient (EtaleSheaves X) (ComplexShape.up ℤ)
  let t : constantEtaleSheaf U (AddCommGrpCat.of (ULift.{u + 1} (ZMod 2))) ⟶ K.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 _).inv ≫
      I.ι.f 0 ≫ (I.cochainComplexXIso 0 0 rfl).inv
  let β : J ⟶ C.X 0 := α ≫ D.map t
  have hβ : β ≠ 0 := by
    intro h
    apply hα
    let _ : Mono (I.ι.f 0) := inferInstance
    let _ : Mono t := by dsimp only [t]; infer_instance
    let _ : D.PreservesMonomorphisms := by dsimp only [D, etaleDirectImage]; infer_instance
    let _ : Mono (D.map t) := D.map_mono t
    apply (cancel_mono (D.map t)).mp
    rw [zero_comp]
    exact h
  have hd : ∀ k, (ComplexShape.up ℤ).Rel 0 k → β ≫ C.d 0 k = 0 := by
    intro k hk
    have hk' : k = 1 := by simpa [ComplexShape.up] using hk.symm
    subst k
    change (α ≫ D.map t) ≫ D.map (K.d 0 1) = 0
    have ht : t ≫ K.d 0 1 = 0 := by
      dsimp only [t, K]
      rw [I.cochainComplex_d 0 1 0 1 rfl rfl]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, I.ι_f_zero_comp_complex_d_assoc,
        comp_zero, zero_comp]
    rw [Category.assoc, ← D.map_comp, ht, Functor.map_zero, comp_zero]
  let g := HomologicalComplex.mkHomFromSingle β hd
  have hg : Q.map g ≠ 0 := by
    intro hg
    obtain ⟨ht⟩ := (HomotopyCategory.quotient_map_eq_zero_iff g).mp hg
    have hz : IsZero (C.X (-1 : ℤ)) := D.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 (-1))
    have hc := ht.comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 by decide),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)] at hc
    have hv := hz.eq_of_tgt (ht.hom 0 (-1)) 0
    have hm : g.f 0 = 0 := by
      simpa [HomologicalComplex.single_obj_d, hv] using hc
    apply hβ
    simpa [g] using hm
  let targetIso := (shiftFunctorZero (HomotopyCategory (EtaleSheaves X) (ComplexShape.up ℤ)) ℤ).app
    (Q.obj C)
  let g' := Q.map g ≫ targetIso.inv
  have heq : g' = 0 := hI.1 (congrArg DerivedCategory.Qh.map
    ((homotopySubsingleton Z _ _).elim
      (((etaleInverseImage s).mapHomotopyCategory (ComplexShape.up ℤ)).map g')
      (((etaleInverseImage s).mapHomotopyCategory (ComplexShape.up ℤ)).map 0)))
  apply hg
  apply (cancel_mono targetIso.inv).mp
  simpa [g'] using heq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279597.main) := by
  intro h
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := ULift ℚ_[2]
  let eK : K ≃+* ℚ_[2] := ULift.ringEquiv
  let normK : NormedField K := NormedField.induced K ℚ_[2] eK eK.injective
  letI := normK
  have heK : Isometry eK := Isometry.of_dist_eq fun _ _ => rfl
  let eIso : K ≃ᵢ ℚ_[2] := ⟨eK.toEquiv, heK⟩
  let ultra : IsUltrametricDist K := ⟨fun x y z => by
    simpa only [← heK.dist_eq] using
      (IsUltrametricDist.dist_triangle_max (eK x) (eK y) (eK z))⟩
  let complete : CompleteSpace K := (heK.isUniformInducing.completeSpace_congr eK.surjective).2 inferInstance
  let A : ValuationSubring K :=
    { toSubring := (PadicInt.subring 2).comap eK.toRingHom
      mem_or_inv_mem' := fun x => by
        change ‖eK x‖ ≤ 1 ∨ ‖eK x⁻¹‖ ≤ 1
        by_cases hx : ‖eK x‖ ≤ 1
        · exact Or.inl hx
        · exact Or.inr (by rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hx)) }
  let eA : ℤ_[2] ≃+* A :=
    { toFun := fun x => ⟨eK.symm x, by
        change ‖eK (eK.symm (x : ℚ_[2]))‖ ≤ 1
        simpa only [eK.apply_symm_apply] using x.property⟩
      invFun := fun x => ⟨eK x, x.property⟩
      left_inv := fun x => Subtype.ext (eK.apply_symm_apply x)
      right_inv := fun x => Subtype.ext (eK.symm_apply_apply x)
      map_mul' := fun x y => Subtype.ext (eK.symm.map_mul (x : ℚ_[2]) (y : ℚ_[2]))
      map_add' := fun x y => Subtype.ext (eK.symm.map_add (x : ℚ_[2]) (y : ℚ_[2])) }
  let _ : IsDiscreteValuationRing A := IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eA
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible (R := A)
  let _ := valuationAway A r hr
  let X := Spec (CommRingCat.of K)
  let f : X ⟶ Spec (CommRingCat.of A) := Spec.map (CommRingCat.ofHom A.subtype)
  let _ : IsOpenImmersion f := IsOpenImmersion.of_isLocalization r
  let _ : Smooth f := inferInstance
  let _ : Nonempty X := ⟨⟨⊥, Ideal.isPrime_bot⟩⟩
  let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  let _ : IsEmpty ↑(pullback f s) := specialEmpty A r hr
  apply restrictionFails (pullback.fst f f) (pullback.fst f s)
  exact @h 2 ‹Fact (Nat.Prime 2)› K normK ultra complete
    eK.symm.toRingHom eIso.symm.isometry A ‹IsDiscreteValuationRing A› (fun _ => Iff.rfl)
    X f ‹Smooth f› 0 2 (by decide)
