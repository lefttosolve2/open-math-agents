import OMAStatements.S_mo_474508

namespace OMA.S_mo_474508.Proof

open CategoryTheory Limits Pretriangulated

universe u

private abbrev k : Type u := ULift.{u} ℚ
private abbrev A : Type u := Polynomial k.{u}

private noncomputable abbrev I_X : Ideal A.{u} := Ideal.span {Polynomial.X}
private abbrev M_type : Type u := A.{u} ⧸ I_X.{u}

private lemma I_X_ne_top : I_X.{u} ≠ ⊤ := by
  intro h
  have h1 : (1 : A.{u}) ∈ I_X.{u} := by rw [h]; trivial
  rw [Ideal.mem_span_singleton] at h1
  rcases h1 with ⟨q, hq⟩
  have h0 := congrArg (Polynomial.eval 0) hq
  simp at h0

private noncomputable def M_fg : FGModuleCat.{u} A.{u} :=
  FGModuleCat.of A.{u} M_type.{u}

private lemma stableRel_congruence (R : Type u) [Ring R] : Congruence (stableRel R) where
  equivalence :=
    { refl := fun f => ⟨FGModuleCat.of R R, inferInstance, 0, 0, by simp⟩
      symm := fun {f g} ⟨P, hP, a, b, hab⟩ =>
        ⟨P, hP, -a, b, by rw [Preadditive.neg_comp, ← hab, neg_sub]⟩
      trans := fun {f g h} ⟨P₁, hP₁, a₁, b₁, hab₁⟩ ⟨P₂, hP₂, a₂, b₂, hab₂⟩ => by
        let P : FGModuleCat.{u} R := FGModuleCat.of R (P₁ × P₂)
        have hP : Module.Projective R P := inferInstance
        let a : _ ⟶ P := ObjectProperty.homMk
          (ModuleCat.ofHom (LinearMap.prod a₁.hom.hom a₂.hom.hom))
        let b : P ⟶ _ := ObjectProperty.homMk
          (ModuleCat.ofHom (b₁.hom.hom.comp (LinearMap.fst R P₁ P₂) +
            b₂.hom.hom.comp (LinearMap.snd R P₁ P₂)))
        refine ⟨P, hP, a, b, ?_⟩
        have hcomp : a ≫ b = a₁ ≫ b₁ + a₂ ≫ b₂ := by
          ext x
          rfl
        rw [hcomp, ← hab₁, ← hab₂]
        abel }
  comp_left := fun u _ _ ⟨P, hP, a, b, hab⟩ =>
    ⟨P, hP, u ≫ a, b, by rw [← Preadditive.comp_sub, hab, Category.assoc]⟩
  comp_right := fun v ⟨P, hP, a, b, hab⟩ =>
    ⟨P, hP, a, b ≫ v, by rw [← Preadditive.sub_comp, hab, Category.assoc]⟩

private lemma not_stableRel_id_zero : ¬ stableRel A.{u} (𝟙 M_fg.{u}) 0 := by
  rintro ⟨P, hP, a, b, hab⟩
  have h1_ne : (1 : M_type.{u}) ≠ 0 := by
    intro h0
    have : (1 : A.{u}) ∈ I_X.{u} := Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact I_X_ne_top (Ideal.eq_top_of_isUnit_mem I_X.{u} this isUnit_one)
  let fa : M_type.{u} →ₗ[A.{u}] P := a.hom.hom
  let fb : P →ₗ[A.{u}] M_type.{u} := b.hom.hom
  have hba : fb (fa (1 : M_type.{u})) = (1 : M_type.{u}) := by
    have h0 := congrArg (fun f : M_fg.{u} ⟶ M_fg.{u} => f.hom.hom (1 : M_type.{u})) hab
    change (1 : M_type.{u}) - 0 = fb (fa (1 : M_type.{u})) at h0
    rw [sub_zero] at h0
    exact h0.symm
  have hX_one : (Polynomial.X : A.{u}) • (1 : M_type.{u}) = 0 := by
    change Ideal.Quotient.mk I_X.{u} (Polynomial.X * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hX_a : (Polynomial.X : A.{u}) • fa (1 : M_type.{u}) = 0 := by
    rw [← map_smul, hX_one, map_zero]
  let π : (P →₀ A.{u}) →ₗ[A.{u}] P := Finsupp.linearCombination A.{u} id
  have hπ_surj : Function.Surjective π := by
    intro p
    exact ⟨Finsupp.single p 1, by simp [π]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hX_s : (Polynomial.X : A.{u}) • s (fa (1 : M_type.{u})) = 0 := by
    rw [← map_smul, hX_a, map_zero]
  have hs_zero : s (fa (1 : M_type.{u})) = 0 := by
    apply Finsupp.ext
    intro p
    have hp := congrArg (fun f : P →₀ A.{u} => f p) hX_s
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hp
    exact (mul_eq_zero.mp hp).resolve_left Polynomial.X_ne_zero
  have ha_zero : fa (1 : M_type.{u}) = 0 := by
    have h := congrArg (fun f : P →ₗ[A.{u}] P => f (fa (1 : M_type.{u}))) hs
    simpa [hs_zero] using h.symm
  rw [ha_zero, map_zero] at hba
  exact h1_ne hba.symm

private noncomputable def mulX_hom : ModuleCat.of A.{u} A.{u} ⟶ ModuleCat.of A.{u} A.{u} :=
  ModuleCat.ofHom (LinearMap.mulLeft A.{u} (Polynomial.X : A.{u}))

private noncomputable def quot_hom : ModuleCat.of A.{u} A.{u} ⟶ ModuleCat.of A.{u} M_type.{u} :=
  ModuleCat.ofHom (Submodule.mkQ I_X.{u})

private noncomputable def ses_mod : ShortComplex (ModuleCat.{u} A.{u}) :=
  ShortComplex.mk mulX_hom.{u} quot_hom.{u} (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change Ideal.Quotient.mk I_X.{u} (Polynomial.X * p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right p I_X.{u} (Ideal.subset_span (Set.mem_singleton _)))

private lemma ses_mod_shortExact : ses_mod.{u}.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    dsimp [ses_mod, mulX_hom, quot_hom] at p hp ⊢
    change Ideal.Quotient.mk I_X.{u} p = 0 at hp
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    exact ⟨q, rfl⟩
  mono_f := by
    dsimp [ses_mod, mulX_hom]
    rw [ModuleCat.mono_iff_injective]
    intro p q hpq
    change (Polynomial.X : A.{u}) * p = (Polynomial.X : A.{u}) * q at hpq
    exact mul_left_cancel₀ Polynomial.X_ne_zero hpq
  epi_g := by
    dsimp [ses_mod, quot_hom]
    rw [ModuleCat.epi_iff_surjective]
    exact Ideal.Quotient.mk_surjective

private noncomputable abbrev s0 : ModuleCat.{u} A.{u} ⥤ CochainComplex (ModuleCat.{u} A.{u}) ℤ :=
  HomologicalComplex.single (ModuleCat.{u} A.{u}) (ComplexShape.up ℤ) 0

private noncomputable abbrev qH :
    CochainComplex (ModuleCat.{u} A.{u}) ℤ ⥤ ModuleHomotopy A.{u} :=
  HomotopyCategory.quotient (ModuleCat.{u} A.{u}) (ComplexShape.up ℤ)

private noncomputable def ses_cx : ShortComplex (CochainComplex (ModuleCat.{u} A.{u}) ℤ) :=
  ses_mod.{u}.map s0.{u}

private lemma ses_cx_shortExact : ses_cx.{u}.ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]
  intro i
  by_cases hi : i = 0
  · subst hi
    let e : ses_cx.{u}.map (HomologicalComplex.eval (ModuleCat.{u} A.{u}) (ComplexShape.up ℤ) 0) ≅
        ses_mod.{u} :=
      ShortComplex.isoMk
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ses_mod.{u}.X₁)
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ses_mod.{u}.X₂)
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ses_mod.{u}.X₃)
        (by
          change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ses_mod.{u}.X₁).hom ≫
              ses_mod.{u}.f =
            ((HomologicalComplex.single (ModuleCat.{u} A.{u}) (ComplexShape.up ℤ) 0).map
              ses_mod.{u}.f).f 0 ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ses_mod.{u}.X₂).hom
          rw [HomologicalComplex.single_map_f_self]
          simp)
        (by
          change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ses_mod.{u}.X₂).hom ≫
              ses_mod.{u}.g =
            ((HomologicalComplex.single (ModuleCat.{u} A.{u}) (ComplexShape.up ℤ) 0).map
              ses_mod.{u}.g).f 0 ≫
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 ses_mod.{u}.X₃).hom
          rw [HomologicalComplex.single_map_f_self]
          simp)
    exact (ShortComplex.shortExact_iff_of_iso e).mpr ses_mod_shortExact.{u}
  · have h1 : IsZero ((ses_cx.{u}.map (HomologicalComplex.eval _ _ i)).X₁) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A.{u} A.{u}) i hi
    have h2 : IsZero ((ses_cx.{u}.map (HomologicalComplex.eval _ _ i)).X₂) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A.{u} A.{u}) i hi
    have h3 : IsZero ((ses_cx.{u}.map (HomologicalComplex.eval _ _ i)).X₃) :=
      HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A.{u} M_type.{u}) i hi
    exact
      { exact := ShortComplex.exact_of_isZero_X₂ _ h2
        mono_f := by
          constructor
          intro Z g₁ g₂ _
          exact h1.eq_of_tgt g₁ g₂
        epi_g := by
          constructor
          intro Z g₁ g₂ _
          exact h3.eq_of_src g₁ g₂ }

private lemma isZero_of_mappingCone_X {X Y : CochainComplex (ModuleCat.{u} A.{u}) ℤ}
    (f : X ⟶ Y) (n : ℤ) (hX : IsZero (X.X (n + 1))) (hY : IsZero (Y.X n)) :
    IsZero ((CochainComplex.mappingCone f).X n) :=
  (CochainComplex.mappingCone.isZero_X_iff f n).mpr ⟨hX, hY⟩

private lemma finite_of_mappingCone_X {X Y : CochainComplex (ModuleCat.{u} A.{u}) ℤ}
    (f : X ⟶ Y) (n : ℤ)
    (hX : Module.Finite A.{u} (X.X (n + 1) : Type u))
    (hY : Module.Finite A.{u} (Y.X n : Type u)) :
    Module.Finite A.{u} (((CochainComplex.mappingCone f).X n) : Type u) := by
  have := hX
  have := hY
  have e1 := (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).toLinearEquiv
  have e2 := (ModuleCat.biprodIsoProd (X.X (n + 1)) (Y.X n)).toLinearEquiv
  exact (Module.Finite.equiv_iff (e1.trans e2)).2 inferInstance

private lemma projective_of_mappingCone_X {X Y : CochainComplex (ModuleCat.{u} A.{u}) ℤ}
    (f : X ⟶ Y) (n : ℤ)
    (hX : Module.Projective A.{u} (X.X (n + 1) : Type u))
    (hY : Module.Projective A.{u} (Y.X n : Type u)) :
    Module.Projective A.{u} (((CochainComplex.mappingCone f).X n) : Type u) := by
  have := hX
  have := hY
  have e1 := (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).toLinearEquiv
  have e2 := (ModuleCat.biprodIsoProd (X.X (n + 1)) (Y.X n)).toLinearEquiv
  exact Module.Projective.of_equiv (e1.trans e2).symm

private lemma single_bounded_finite (N : ModuleCat.{u} A.{u}) [Module.Finite A.{u} (N : Type u)]
    (i : ℤ) : Module.Finite A.{u} (((s0.{u}.obj N).X i) : Type u) := by
  by_cases h : i = 0
  · subst i
    exact (Module.Finite.equiv_iff
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).toLinearEquiv).2 inferInstance
  · have : Subsingleton (((s0.{u}.obj N).X i) : Type u) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N i h)
    infer_instance

private lemma single_projective (N : ModuleCat.{u} A.{u}) [Module.Projective A.{u} (N : Type u)]
    (i : ℤ) : Module.Projective A.{u} (((s0.{u}.obj N).X i) : Type u) := by
  by_cases h : i = 0
  · subst i
    exact Module.Projective.of_equiv
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).toLinearEquiv.symm
  · have hsub : Subsingleton (((s0.{u}.obj N).X i) : Type u) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N i h)
    have e : (((s0.{u}.obj N).X i) : Type u) ≃ₗ[A.{u}] PUnit :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Projective.of_equiv e.symm

private lemma stalk_map_id_eq_zero :
    (stalkToSingularity A.{u}).map (𝟙 M_fg.{u}) =
      (stalkToSingularity A.{u}).map (0 : M_fg.{u} ⟶ M_fg.{u}) := by
  let K : CochainComplex (ModuleCat.{u} A.{u}) ℤ := CochainComplex.mappingCone ses_cx.{u}.f
  have hK_zero : ∀ i : ℤ, i < -1 ∨ 0 < i → IsZero (K.X i) := fun i hi =>
    isZero_of_mappingCone_X ses_cx.{u}.f i
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A.{u} A.{u})
        (i + 1) (by omega))
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of A.{u} A.{u})
        i (by omega))
  have hK_bd : bounded A.{u} (qH.{u}.obj K) :=
    ⟨fun i => finite_of_mappingCone_X ses_cx.{u}.f i
      (single_bounded_finite (ModuleCat.of A.{u} A.{u}) (i + 1))
      (single_bounded_finite (ModuleCat.of A.{u} A.{u}) i),
      -1, 0, hK_zero⟩
  have hK_proj : termwiseProjective A.{u} (qH.{u}.obj K) := fun i =>
    projective_of_mappingCone_X ses_cx.{u}.f i
      (single_projective (ModuleCat.of A.{u} A.{u}) (i + 1))
      (single_projective (ModuleCat.of A.{u} A.{u}) i)
  let Z : CochainComplex (ModuleCat.{u} A.{u}) ℤ := s0.{u}.obj (ModuleCat.of A.{u} PUnit.{u + 1})
  have hZ_zero : ∀ i : ℤ, IsZero (Z.X i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      exact IsZero.of_iso (ModuleCat.isZero_iff_subsingleton.mpr inferInstance)
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (ModuleCat.of A.{u} PUnit.{u + 1}))
    · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (ModuleCat.of A.{u} PUnit.{u + 1}) i hi
  have hZ_bd : bounded A.{u} (qH.{u}.obj Z) := by
    refine ⟨fun i => ?_, 0, 0, fun i _ => hZ_zero i⟩
    have : Subsingleton ((Z.X i) : Type u) := ModuleCat.isZero_iff_subsingleton.mp (hZ_zero i)
    change Module.Finite A.{u} ((Z.X i) : Type u)
    infer_instance
  let φ : K ⟶ ses_cx.{u}.X₃ := CochainComplex.mappingCone.descShortComplex ses_cx.{u}
  have hφ_qi : QuasiIso φ :=
    CochainComplex.mappingCone.quasiIso_descShortComplex ses_cx_shortExact.{u}
  let M_b : BoundedHomotopy A.{u} :=
    ((bounded A.{u}).lift ((ModuleCat.isFG.{u} A.{u}).ι ⋙ s0.{u} ⋙ qH.{u}) (fun N => by
      change bounded A.{u} (qH.{u}.obj (s0.{u}.obj N.obj))
      refine ⟨fun i => ?_, 0, 0, fun i hi =>
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N.obj i (by omega)⟩
      have : Module.Finite A.{u} (N.obj : Type u) := (ModuleCat.isFG_iff N.obj).mp N.property
      exact single_bounded_finite N.obj i)).obj M_fg.{u}
  let K_b : BoundedHomotopy A.{u} := ⟨qH.{u}.obj K, hK_bd⟩
  let Z_b : BoundedHomotopy A.{u} := ⟨qH.{u}.obj Z, hZ_bd⟩
  let φ_b : K_b ⟶ M_b := ObjectProperty.homMk (qH.{u}.map φ)
  let z_b : Z_b ⟶ K_b := ObjectProperty.homMk (qH.{u}.map (0 : Z ⟶ K))
  have hφ_inv : inverted A.{u} φ_b := by
    change (killed A.{u}).trW (qH.{u}.map φ)
    rw [(killed A.{u}).trW_iff]
    refine ⟨_, _, _, HomotopyCategory.mappingCone_triangleh_distinguished φ, ?_⟩
    intro P _ _ hP
    apply hP
    refine ⟨?_, Or.inl ?_⟩
    · refine ⟨fun i => finite_of_mappingCone_X φ i (hK_bd.1 (i + 1))
        (single_bounded_finite (ModuleCat.of A.{u} M_type.{u}) i),
        -2, 0, fun i hi => isZero_of_mappingCone_X φ i
          (hK_zero (i + 1) (by omega))
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
            (ModuleCat.of A.{u} M_type.{u}) i (by omega))⟩
    · have htr : (acyclic A.{u}).trW (qH.{u}.map φ) := by
        rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
        exact (HomotopyCategory.quotient_map_mem_quasiIso_iff φ).mpr hφ_qi
      exact ((acyclic A.{u}).trW_iff_of_distinguished _
        (HomotopyCategory.mappingCone_triangleh_distinguished φ)).mp htr
  have hz_inv : inverted A.{u} z_b := by
    change (killed A.{u}).trW (qH.{u}.map (0 : Z ⟶ K))
    rw [(killed A.{u}).trW_iff]
    refine ⟨_, _, _, HomotopyCategory.mappingCone_triangleh_distinguished (0 : Z ⟶ K), ?_⟩
    intro P _ _ hP
    apply hP
    refine ⟨?_, Or.inr ?_⟩
    · refine ⟨fun i => finite_of_mappingCone_X (0 : Z ⟶ K) i (hZ_bd.1 (i + 1)) (hK_bd.1 i),
        -1, 0, fun i hi => isZero_of_mappingCone_X (0 : Z ⟶ K) i
          (hZ_zero (i + 1)) (hK_zero i hi)⟩
    · intro i
      have hZ_proj : Module.Projective A.{u} ((Z.X (i + 1)) : Type u) := by
        have hsub : Subsingleton ((Z.X (i + 1)) : Type u) :=
          ModuleCat.isZero_iff_subsingleton.mp (hZ_zero (i + 1))
        have e : ((Z.X (i + 1)) : Type u) ≃ₗ[A.{u}] PUnit :=
          { toFun := fun _ => PUnit.unit
            invFun := fun _ => 0
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        exact Module.Projective.of_equiv e.symm
      exact projective_of_mappingCone_X (0 : Z ⟶ K) i hZ_proj (hK_proj i)
  have : IsIso ((inverted A.{u}).Q.map φ_b) :=
    Localization.inverts (inverted A.{u}).Q (inverted A.{u}) φ_b hφ_inv
  have : IsIso ((inverted A.{u}).Q.map z_b) :=
    Localization.inverts (inverted A.{u}).Q (inverted A.{u}) z_b hz_inv
  have : IsIso ((inverted A.{u}).Q.map (z_b ≫ φ_b)) := by
    rw [Functor.map_comp]
    infer_instance
  have hcomp_zero : (z_b ≫ φ_b) ≫ (𝟙 M_b) = (z_b ≫ φ_b) ≫ (0 : M_b ⟶ M_b) := by
    ext
    change (qH.{u}.map (0 : Z ⟶ K) ≫ qH.{u}.map φ) ≫
      𝟙 (qH.{u}.obj (s0.{u}.obj (ModuleCat.of A.{u} M_type.{u}))) =
      (qH.{u}.map (0 : Z ⟶ K) ≫ qH.{u}.map φ) ≫ 0
    simp only [CategoryTheory.Functor.map_zero, Limits.zero_comp]
    exact Category.comp_id _
  have hQ_eq : (inverted A.{u}).Q.map (z_b ≫ φ_b) ≫ (inverted A.{u}).Q.map (𝟙 M_b) =
      (inverted A.{u}).Q.map (z_b ≫ φ_b) ≫ (inverted A.{u}).Q.map (0 : M_b ⟶ M_b) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hcomp_zero]
  have hQ_id : (inverted A.{u}).Q.map (𝟙 M_b) = (inverted A.{u}).Q.map (0 : M_b ⟶ M_b) :=
    (cancel_epi ((inverted A.{u}).Q.map (z_b ≫ φ_b))).mp hQ_eq
  have hmap_id : (stalkToSingularity A.{u}).map (𝟙 M_fg.{u}) = (inverted A.{u}).Q.map (𝟙 M_b) := by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  have hmap_zero : (stalkToSingularity A.{u}).map (0 : M_fg.{u} ⟶ M_fg.{u}) =
      (inverted A.{u}).Q.map (0 : M_b ⟶ M_b) := by
    change (inverted A.{u}).Q.map
      (((bounded A.{u}).lift ((ModuleCat.isFG.{u} A.{u}).ι ⋙ s0.{u} ⋙ qH.{u}) _).map
        (0 : M_fg.{u} ⟶ M_fg.{u})) = (inverted A.{u}).Q.map (0 : M_b ⟶ M_b)
    congr 1
    ext
    simp [s0, qH]
  rw [hmap_id, hmap_zero, hQ_id]

end OMA.S_mo_474508.Proof

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474508.main) := by
  intro hmain
  obtain ⟨e, ⟨α⟩⟩ := hmain OMA.S_mo_474508.Proof.k OMA.S_mo_474508.Proof.A
  let M := OMA.S_mo_474508.Proof.M_fg
  let Q := CategoryTheory.Quotient.functor (OMA.S_mo_474508.stableRel OMA.S_mo_474508.Proof.A)
  have hnat1 := α.hom.naturality (𝟙 M)
  have hnat0 := α.hom.naturality (0 : M ⟶ M)
  have hstalk := OMA.S_mo_474508.Proof.stalk_map_id_eq_zero
  have he_eq : e.functor.map (Q.map (𝟙 M)) = e.functor.map (Q.map (0 : M ⟶ M)) := by
    apply (CategoryTheory.cancel_mono (α.hom.app M)).mp
    calc e.functor.map (Q.map (𝟙 M)) ≫ α.hom.app M
        = α.hom.app M ≫ (OMA.S_mo_474508.stalkToSingularity OMA.S_mo_474508.Proof.A).map (𝟙 M) :=
          hnat1
      _ = α.hom.app M ≫
          (OMA.S_mo_474508.stalkToSingularity OMA.S_mo_474508.Proof.A).map (0 : M ⟶ M) := by
          rw [hstalk]
      _ = e.functor.map (Q.map (0 : M ⟶ M)) ≫ α.hom.app M := hnat0.symm
  have hQ_eq : Q.map (𝟙 M) = Q.map (0 : M ⟶ M) := e.fullyFaithfulFunctor.map_injective he_eq
  have : Congruence (OMA.S_mo_474508.stableRel OMA.S_mo_474508.Proof.A) :=
    OMA.S_mo_474508.Proof.stableRel_congruence OMA.S_mo_474508.Proof.A
  have hrel : OMA.S_mo_474508.stableRel OMA.S_mo_474508.Proof.A (𝟙 M) 0 :=
    (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).mp hQ_eq
  exact OMA.S_mo_474508.Proof.not_stableRel_id_zero hrel
