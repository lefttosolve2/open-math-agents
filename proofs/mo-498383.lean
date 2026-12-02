import OMAStatements.S_mo_498383
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Data.ZMod.Basic

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

section ExtAdj

private noncomputable def extAdjHom {R S : Type} [Ring R] [Ring S]
    {F : ModuleCat.{0} R ⥤ ModuleCat.{0} S} {G : ModuleCat.{0} S ⥤ ModuleCat.{0} R}
    (adj : F ⊣ G) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (d : ModuleCat.{0} R) (c : ModuleCat.{0} S) (n : ℕ) :
    Ext.{0} d (G.obj c) n →+ Ext.{0} (F.obj d) c n :=
  ((Ext.mk₀ (adj.counit.app c)).postcomp (F.obj d) (add_zero n)).comp
    (F.mapExtAddHom d (G.obj c) n)

private lemma extAdjHom_apply {R S : Type} [Ring R] [Ring S]
    {F : ModuleCat.{0} R ⥤ ModuleCat.{0} S} {G : ModuleCat.{0} S ⥤ ModuleCat.{0} R}
    (adj : F ⊣ G) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {d : ModuleCat.{0} R} {c : ModuleCat.{0} S} {n : ℕ} (e : Ext.{0} d (G.obj c) n) :
    extAdjHom adj d c n e = (e.mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app c)) (add_zero n) :=
  rfl

private lemma extAdjHom_bijective {R S : Type} [Ring R] [Ring S]
    {F : ModuleCat.{0} R ⥤ ModuleCat.{0} S} {G : ModuleCat.{0} S ⥤ ModuleCat.{0} R}
    (adj : F ⊣ G) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] (d : ModuleCat.{0} R) (c : ModuleCat.{0} S) (n : ℕ) :
    Function.Bijective (extAdjHom adj d c n) := by
  induction n generalizing d with
  | zero =>
    have hfun : (extAdjHom adj d c 0 : Ext.{0} d (G.obj c) 0 → Ext.{0} (F.obj d) c 0) =
        Ext.homEquiv₀.symm ∘ (adj.homEquiv d c).symm ∘ Ext.homEquiv₀ := by
      ext e
      rcases (Ext.mk₀_bijective d (G.obj c)).2 e with ⟨f, rfl⟩
      simp [extAdjHom_apply, Ext.homEquiv₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀,
        Adjunction.homEquiv_counit]
    rw [hfun]
    exact Ext.homEquiv₀.symm.bijective.comp ((adj.homEquiv d c).symm.bijective.comp Ext.homEquiv₀.bijective)
  | succ n hn =>
    let P : ProjectivePresentation d := Classical.arbitrary _
    let S_sc := ShortComplex.mk (kernel.ι P.f) P.f (kernel.condition P.f)
    have hS : S_sc.ShortExact := { exact := ShortComplex.exact_kernel P.f }
    have : F.PreservesProjectiveObjects :=
      Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms adj
    have : Projective (S_sc.map F).X₂ := Functor.projective_obj_of_projective F P.projective
    exact AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _
      (extAdjHom adj S_sc.X₂ c n) (extAdjHom adj S_sc.X₁ c n) (extAdjHom adj S_sc.X₃ c (n + 1))
      (by
        ext e
        dsimp only [AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom]
        change (Ext.mk₀ (F.map S_sc.f)).comp (extAdjHom adj S_sc.X₂ c n e) (zero_add n) =
          extAdjHom adj S_sc.X₁ c n ((Ext.mk₀ S_sc.f).comp e (zero_add n))
        rw [extAdjHom_apply, extAdjHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
        exact (Ext.comp_assoc (Ext.mk₀ (F.map S_sc.f)) (e.mapExactFunctor F)
          (Ext.mk₀ (adj.counit.app c)) (zero_add n) (add_zero n) (zero_add n)).symm)
      (by
        ext e
        dsimp only [AddMonoidHom.comp_apply, AddCommGrpCat.hom_ofHom]
        change (hS.map F).extClass.comp (extAdjHom adj S_sc.X₁ c n e) (add_comm 1 n) =
          extAdjHom adj S_sc.X₃ c (n + 1) (hS.extClass.comp e (add_comm 1 n))
        rw [extAdjHom_apply, extAdjHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
        exact (Ext.comp_assoc (hS.map F).extClass (e.mapExactFunctor F)
          (Ext.mk₀ (adj.counit.app c)) (add_comm 1 n) (add_zero n) (add_comm 1 n)).symm)
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' hS (G.obj c) n (n + 1) (add_comm 1 n)))
      ((ShortComplex.ab_exact_iff_function_exact _).1
        (Ext.contravariant_sequence_exact₁' (hS.map F) c n (n + 1) (add_comm 1 n)))
      (hn _).surjective (hn _)
      (fun x₃ => Ext.contravariant_sequence_exact₃ hS _ x₃
        (Ext.eq_zero_of_projective _) (add_comm 1 n))
      (fun y₃ => Ext.contravariant_sequence_exact₃ (hS.map F) _ y₃
        (Ext.eq_zero_of_projective _) (add_comm 1 n))

private lemma exact_of_ext_iso {R S : Type} [Ring R] [Ring S]
    {F : ModuleCat.{0} R ⥤ ModuleCat.{0} S} {G : ModuleCat.{0} S ⥤ ModuleCat.{0} R}
    (adj : F ⊣ G)
    (hIso : ∀ (d : ModuleCat.{0} R) (c : ModuleCat.{0} S) (i : ℕ),
      Nonempty (Ext.{0} (F.obj d) c i ≃+ Ext.{0} d (G.obj c) i)) :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits G := by
  have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
  have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
  have : PreservesFiniteColimits F := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesFiniteLimits G := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBinaryProducts G
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have : G.Additive := Functor.additive_of_preservesBinaryBiproducts G
  have hFP : F.PreservesProjectiveObjects := ⟨fun {P} hP => by
    refine ⟨fun {A B} f e he => ?_⟩
    let S_sc := ShortComplex.mk (kernel.ι e) e (kernel.condition e)
    have hS : S_sc.ShortExact := { exact := ShortComplex.exact_kernel e }
    obtain ⟨φ⟩ := hIso P S_sc.X₁ 1
    have : Subsingleton (Ext.{0} P (G.obj S_sc.X₁) 1) :=
      @Ext.subsingleton_of_projective _ _ _ _ P (G.obj S_sc.X₁) hP 0
    have hsub : Subsingleton (Ext.{0} (F.obj P) S_sc.X₁ 1) := φ.toEquiv.subsingleton
    have hex := (ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.covariant_sequence_exact₃' (F.obj P) hS 0 1 rfl)
    obtain ⟨g0, hg0⟩ := (hex (Ext.mk₀ f)).mp (Subsingleton.elim _ _)
    obtain ⟨g0', rfl⟩ := (Ext.mk₀_bijective (F.obj P) A).2 g0
    refine ⟨g0', (Ext.mk₀_bijective (F.obj P) B).1 ?_⟩
    simpa [Ext.mk₀_comp_mk₀] using hg0⟩
  have hGI : G.PreservesInjectiveObjects := ⟨fun {I} hI => by
    refine ⟨fun {A B} f m hm => ?_⟩
    let S_sc := ShortComplex.mk m (cokernel.π m) (cokernel.condition m)
    have hS : S_sc.ShortExact := { exact := ShortComplex.exact_cokernel m }
    obtain ⟨φ⟩ := hIso S_sc.X₃ I 1
    have : Subsingleton (Ext.{0} (F.obj S_sc.X₃) I 1) :=
      @Ext.subsingleton_of_injective _ _ _ _ (F.obj S_sc.X₃) I hI 0
    have hsub : Subsingleton (Ext.{0} S_sc.X₃ (G.obj I) 1) := φ.symm.toEquiv.subsingleton
    have hex := (ShortComplex.ab_exact_iff_function_exact _).1
      (Ext.contravariant_sequence_exact₁' hS (G.obj I) 0 1 (add_comm 1 0))
    obtain ⟨g0, hg0⟩ := (hex (Ext.mk₀ f)).mp (Subsingleton.elim _ _)
    obtain ⟨g0', rfl⟩ := (Ext.mk₀_bijective B (G.obj I)).2 g0
    refine ⟨g0', (Ext.mk₀_bijective A (G.obj I)).1 ?_⟩
    simpa [Ext.mk₀_comp_mk₀] using hg0⟩
  have : G.PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects adj
  have : F.PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects adj
  have : F.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels F
  have : G.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels G
  exact ⟨Functor.preservesFiniteLimits_of_preservesHomology F,
    Functor.preservesFiniteColimits_of_preservesHomology G⟩

end ExtAdj

theorem OMA.solution : type_of% @OMA.S_mo_498383.main := by
  have hPart2 : ∀ (R S : Type) [Ring R] [Ring S]
      (F : ModuleCat.{0} R ⥤ ModuleCat.{0} S) (G : ModuleCat.{0} S ⥤ ModuleCat.{0} R),
      Nonempty (F ⊣ G) →
        ((∀ (d : ModuleCat.{0} R) (c : ModuleCat.{0} S) (i : ℕ),
            Nonempty (Ext.{0} (F.obj d) c i ≃+ Ext.{0} d (G.obj c) i)) ↔
          (PreservesFiniteLimits F ∧ PreservesFiniteColimits G)) := by
    intro R S _ _ F G ⟨adj⟩
    refine ⟨exact_of_ext_iso adj, fun ⟨_, _⟩ d c i => ?_⟩
    have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
    have : PreservesFiniteColimits F := ⟨fun _ _ _ => inferInstance⟩
    have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
    have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
    exact ⟨(AddEquiv.ofBijective (extAdjHom adj d c i) (extAdjHom_bijective adj d c i)).symm⟩
  refine ⟨fun h => ?_, hPart2⟩
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let F := ModuleCat.extendScalars.{0} φ
  let G := ModuleCat.restrictScalars.{0} φ
  let adj := ModuleCat.extendRestrictScalarsAdj φ
  have hEx := (hPart2 ℤ (ZMod 2) F G ⟨adj⟩).1 (h ℤ (ZMod 2) F G ⟨adj⟩)
  have : PreservesFiniteLimits F := hEx.1
  have : PreservesColimitsOfSize.{0, 0} F := adj.leftAdjoint_preservesColimits
  have : PreservesFiniteColimits F := ⟨fun _ _ _ => inferInstance⟩
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  let m : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := 2 • 𝟙 (ModuleCat.of ℤ ℤ)
  have hm : Mono m := (ModuleCat.mono_iff_injective m).2 fun x y hxy => by
    have hxy' : (2 : ℤ) * x = (2 : ℤ) * y := by simpa [m, two_smul, two_mul] using hxy
    exact mul_left_cancel₀ (by norm_num) hxy'
  have hFm_mono : Mono (F.map m) := F.map_mono m
  have hFm_zero : F.map m = 0 := by
    change F.map (2 • 𝟙 (ModuleCat.of ℤ ℤ)) = 0
    rw [F.map_nsmul, F.map_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro y
    change 2 • y = 0
    have h2z : (1 + 1 : ZMod 2) = 0 := rfl
    calc 2 • y = y + y := two_smul ℕ y
      _ = (1 : ZMod 2) • y + (1 : ZMod 2) • y := by rw [one_smul]
      _ = (1 + 1 : ZMod 2) • y := (add_smul _ _ _).symm
      _ = (0 : ZMod 2) • y := by rw [h2z]
      _ = 0 := zero_smul _ _
  have hid_zero : 𝟙 (F.obj (ModuleCat.of ℤ ℤ)) = 0 := by
    rw [← cancel_mono (F.map m), hFm_zero, comp_zero, comp_zero]
  let c := ModuleCat.of (ZMod 2) (ZMod 2)
  let g : ModuleCat.of ℤ ℤ ⟶ G.obj c := ModuleCat.ofHom (X := ModuleCat.of ℤ ℤ) (Y := G.obj c)
    { toFun := fun n => (n : ZMod 2)
      map_add' := fun a b => by change ((a + b : ℤ) : ZMod 2) = (a : ZMod 2) + (b : ZMod 2); push_cast; rfl
      map_smul' := fun r a => by
        change ((r * a : ℤ) : ZMod 2) = φ r * (a : ZMod 2)
        simp [φ] }
  let g' : F.obj (ModuleCat.of ℤ ℤ) ⟶ c := (adj.homEquiv _ _).symm g
  have hg' : g' = 0 := by rw [← Category.id_comp g', hid_zero, zero_comp]
  have hg : g = 0 := by
    have := congrArg (adj.homEquiv _ _) hg'
    simpa [g', Adjunction.homEquiv_unit] using this
  have h1 : g (1 : ℤ) = 0 := by rw [hg]; rfl
  have h2 : g (1 : ℤ) = ((1 : ZMod 2) : ↑(G.obj c)) := by
    change ((1 : ℤ) : ZMod 2) = 1
    simp
  have hne : ((1 : ZMod 2) : ↑(G.obj c)) ≠ 0 := one_ne_zero
  exact hne (h2.symm.trans h1)
