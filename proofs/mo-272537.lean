import OMAStatements.S_mo_272537
open OMA.S_mo_272537
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe v u

namespace Counterexample

abbrev lineModule := ModuleCat.of ℚ ℚ
abbrev zeroModule := ModuleCat.of ℚ (Fin 0 → ℚ)

def model (b : ULift.{u} Bool) : ModuleCat.{0} ℚ :=
  if b.down then lineModule else zeroModule

abbrev C := ULiftHom.{v} (InducedCategory (ModuleCat.{0} ℚ) (model.{u}))

abbrev inclusion : C.{v,u} ⥤ ModuleCat.{0} ℚ :=
  ULiftHom.down ⋙ inducedFunctor model

def fullyFaithful : (inclusion : C.{v,u} ⥤ _).FullyFaithful where
  preimage f := ⟨⟨f⟩⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (inclusion : C.{v,u} ⥤ _).Full := fullyFaithful.full
instance : (inclusion : C.{v,u} ⥤ _).Faithful := fullyFaithful.faithful

noncomputable instance : Preadditive C.{v,u} :=
  Preadditive.ofFullyFaithful fullyFaithful

instance : (inclusion : C.{v,u} ⥤ _).PreservesZeroMorphisms where
  map_zero _ _ := by
    rfl

abbrev line : C.{v,u} := ULift.up true
abbrev origin : C.{v,u} := ULift.up false

lemma modelProperty (X : C.{v,u}) :
    FiniteDimensional ℚ (inclusion.obj X) ∧ Module.finrank ℚ (inclusion.obj X) ≤ 1 := by
  obtain ⟨b⟩ := X
  cases b
  · change FiniteDimensional ℚ (Fin 0 → ℚ) ∧ Module.finrank ℚ (Fin 0 → ℚ) ≤ 1
    exact ⟨inferInstance, by rw [Module.finrank_zero_of_subsingleton]; omega⟩
  · change FiniteDimensional ℚ ℚ ∧ Module.finrank ℚ ℚ ≤ 1
    exact ⟨inferInstance, (Module.finrank_self ℚ).le⟩

lemma existsModel (V : ModuleCat ℚ) [FiniteDimensional ℚ V]
    (h : Module.finrank ℚ V ≤ 1) : ∃ X : C.{v,u}, Nonempty (inclusion.obj X ≅ V) := by
  by_cases hz : Module.finrank ℚ V = 0
  · refine ⟨origin, ⟨?_⟩⟩
    exact (LinearEquiv.ofFinrankEq (R := ℚ) (Fin 0 → ℚ) V
      (Module.finrank_zero_of_subsingleton.trans hz.symm)).toModuleIso
  · refine ⟨line, ⟨?_⟩⟩
    exact (LinearEquiv.ofFinrankEq (R := ℚ) ℚ V (by rw [Module.finrank_self]; omega)).toModuleIso

lemma ofMono {V : ModuleCat ℚ} {W : C.{v,u}} (f : V ⟶ inclusion.obj W) [Mono f] :
    ∃ X : C.{v,u}, Nonempty (inclusion.obj X ≅ V) := by
  have : FiniteDimensional ℚ (inclusion.obj W) := (modelProperty W).1
  have hf := (ModuleCat.mono_iff_injective f).mp inferInstance
  have : FiniteDimensional ℚ V := FiniteDimensional.of_injective f.hom hf
  exact existsModel V
    ((LinearMap.finrank_le_finrank_of_injective hf).trans (modelProperty W).2)

lemma ofEpi {V : C.{v,u}} {W : ModuleCat ℚ} (f : inclusion.obj V ⟶ W) [Epi f] :
    ∃ X : C.{v,u}, Nonempty (inclusion.obj X ≅ W) := by
  have : FiniteDimensional ℚ (inclusion.obj V) := (modelProperty V).1
  have hf := (ModuleCat.epi_iff_surjective f).mp inferInstance
  have : FiniteDimensional ℚ W := FiniteDimensional.of_surjective f.hom hf
  exact existsModel W
    ((LinearMap.finrank_le_finrank_of_surjective hf).trans (modelProperty V).2)

noncomputable def pairIso {X Y : C.{v,u}} (f : X ⟶ Y) :
    parallelPair f 0 ⋙ inclusion ≅ parallelPair (inclusion.map f) 0 :=
  parallelPair.ext (Iso.refl _) (Iso.refl _)

noncomputable instance createsKernel {X Y : C.{v,u}} (f : X ⟶ Y) :
    CreatesLimit (parallelPair f 0) inclusion := by
  classical
  let h := ofMono (W := X) (kernel.ι (inclusion.map f))
  exact createsLimitOfFullyFaithfulOfIso h.choose
    (h.choose_spec.some ≪≫ HasLimit.isoOfNatIso (pairIso f).symm)

noncomputable instance createsCokernel {X Y : C.{v,u}} (f : X ⟶ Y) :
    CreatesColimit (parallelPair f 0) inclusion := by
  classical
  let h := ofEpi (V := Y) (cokernel.π (inclusion.map f))
  exact createsColimitOfFullyFaithfulOfIso h.choose
    (h.choose_spec.some ≪≫ HasColimit.isoOfNatIso (pairIso f).symm)

instance : HasKernels C.{v,u} :=
  ⟨fun f => hasLimit_of_created (parallelPair f 0) inclusion⟩

instance : HasCokernels C.{v,u} :=
  ⟨fun f => hasColimit_of_created (parallelPair f 0) inclusion⟩

instance {X Y : C.{v,u}} (f : X ⟶ Y) : PreservesLimit (parallelPair f 0) inclusion :=
  preservesLimit_of_createsLimit_and_hasLimit _ _

instance {X Y : C.{v,u}} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) inclusion :=
  preservesColimit_of_createsColimit_and_hasColimit _ _

lemma comparisonComp {D : Type*} [Category D] [Preadditive D] [HasKernels D]
    [HasCokernels D] {X Y : D} (f : X ⟶ Y) :
    Abelian.coimage.π f ≫ coimageImageComparison f ≫ Abelian.image.ι f = f := by
  simp

lemma semiAbelian : IsPalamodovSemiAbelian C.{v,u} := by
  intro X Y f
  let e := Abelian.PreservesCoimage.iso inclusion f
  let d := Abelian.PreservesImage.iso inclusion f
  have he : inclusion.map (Abelian.coimage.π f) ≫ e.hom = _ :=
    Abelian.PreservesCoimage.iso_hom_π inclusion f
  have hd : d.hom ≫ Abelian.image.ι (inclusion.map f) = _ :=
    Abelian.PreservesImage.iso_hom_ι inclusion f
  have h : inclusion.map (coimageImageComparison f) =
      e.hom ≫ coimageImageComparison (inclusion.map f) ≫ d.inv := by
    apply (cancel_epi (inclusion.map (Abelian.coimage.π f))).mp
    apply (cancel_mono (d.hom ≫ Abelian.image.ι (inclusion.map f))).mp
    rw [Category.assoc, Category.assoc, hd]
    calc
      inclusion.map (Abelian.coimage.π f) ≫ inclusion.map (coimageImageComparison f) ≫
          inclusion.map (Abelian.image.ι f) = inclusion.map f := by
        simp only [← Functor.map_comp, comparisonComp]
      _ = _ := by
        rw [← hd]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← Category.assoc, he, comparisonComp]
  have : IsIso (inclusion.map (coimageImageComparison f)) := by
    rw [h]
    infer_instance
  exact ⟨inclusion.mono_of_mono_map inferInstance, inclusion.epi_of_epi_map inferInstance⟩

lemma zeroStrong : StrongEpi (0 : line.{v,u} ⟶ origin) := by
  have : IsSplitEpi (0 : line.{v,u} ⟶ origin) := by
    refine ⟨⟨⟨0, ?_⟩⟩⟩
    apply inclusion.map_injective
    exact (ModuleCat.isZero_of_subsingleton zeroModule).eq_of_tgt _ _
  infer_instance

lemma noPullback :
    ¬ HasPullback (0 : line.{v,u} ⟶ origin) (0 : line.{v,u} ⟶ origin) := by
  intro hp
  let f : line.{v,u} ⟶ origin := 0
  let P := pullback f f
  let p : P ⟶ line := pullback.fst f f
  let q : P ⟶ line := pullback.snd f f
  let i : line ⟶ P := pullback.lift (𝟙 line) 0 (by simp [f])
  let j : line ⟶ P := pullback.lift 0 (𝟙 line) (by simp [f])
  have hip : i ≫ p = 𝟙 line := pullback.lift_fst _ _ _
  have hiq : i ≫ q = 0 := pullback.lift_snd _ _ _
  have hjp : j ≫ p = 0 := pullback.lift_fst _ _ _
  have hjq : j ≫ q = 𝟙 line := pullback.lift_snd _ _ _
  let F : (inclusion.obj P) →ₗ[ℚ] ℚ × ℚ :=
    (inclusion.map p).hom.prod (inclusion.map q).hom
  have hs : Function.Surjective F := by
    rintro ⟨a, b⟩
    refine ⟨(inclusion.map i).hom a + (inclusion.map j).hom b, ?_⟩
    have evalComp (s : line ⟶ P) (t : P ⟶ line) (r : line ⟶ line)
        (e : s ≫ t = r) (x : ℚ) :
        (inclusion.map t).hom ((inclusion.map s).hom x) = (inclusion.map r).hom x := by
      have h := congrArg (fun k : line ⟶ line => inclusion.map k) e
      change inclusion.map (s ≫ t) = inclusion.map r at h
      rw [Functor.map_comp] at h
      exact congrArg (fun k : inclusion.obj line ⟶ inclusion.obj line => k.hom x) h
    ext
    · change (inclusion.map p).hom ((inclusion.map i).hom a + (inclusion.map j).hom b) = a
      rw [map_add, evalComp i p _ hip, evalComp j p _ hjp]
      exact add_zero a
    · change (inclusion.map q).hom ((inclusion.map i).hom a + (inclusion.map j).hom b) = b
      rw [map_add, evalComp i q _ hiq, evalComp j q _ hjq]
      exact zero_add b
  have : FiniteDimensional ℚ (inclusion.obj P) := (modelProperty P).1
  have h := (LinearMap.finrank_le_finrank_of_surjective hs).trans (modelProperty P).2
  rw [Module.finrank_prod, Module.finrank_self] at h
  omega

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272537.main) := by
  intro h
  exact Counterexample.noPullback (h Counterexample.C Counterexample.semiAbelian
    (0 : Counterexample.line ⟶ Counterexample.origin)
    (0 : Counterexample.line ⟶ Counterexample.origin) Counterexample.zeroStrong)
