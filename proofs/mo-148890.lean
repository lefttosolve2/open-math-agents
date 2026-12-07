import OMAStatements.S_mo_148890
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA_Helpers

universe u

abbrev G := AddCommGrpCat.{u}
abbrev C := CochainComplex G.{u} ℤ

abbrev envelope (X : G.{u}) : G.{u} :=
  AddCommGrpCat.of (CharacterModule (↥X) → ULift.{u} (AddCircle (1 : ℚ)))

def intoEnvelope (X : G.{u}) : X ⟶ envelope X :=
  AddCommGrpCat.ofHom ⟨⟨fun a i ↦ ULift.up (i a), by aesop⟩, by aesop⟩

instance (X : G.{u}) : Mono (intoEnvelope X) :=
  (AddCommGrpCat.mono_iff_injective _).mpr <| (injective_iff_map_eq_zero _).mpr
    fun _ h ↦ CharacterModule.eq_zero_of_character_apply
      (congr_arg ULift.down <| congr_fun h ·)

theorem injectiveCokernel {X Y : G.{u}} (f : X ⟶ Y) [DivisibleBy (↥Y) ℤ] :
    Injective (cokernel f) := by
  let p := cokernel.π f
  have hp : Function.Surjective p := (AddCommGrpCat.epi_iff_surjective p).mp inferInstance
  let Z : G.{u} := cokernel f
  let hd : DivisibleBy (↥Z) ℤ :=
    { div := fun x n => p (DivisibleBy.div (Classical.choose (hp x)) n)
      div_zero := by
        intro x
        change p.hom _ = 0
        rw [DivisibleBy.div_zero, map_zero]
      div_cancel := by
        intro n x hn
        change n • p.hom _ = x
        rw [← map_zsmul p.hom, DivisibleBy.div_cancel _ hn]
        exact Classical.choose_spec (hp x)
    }
  exact @AddCommGrpCat.injective_of_divisible (↥Z) inferInstance hd

theorem singletonLimit (M A₀ : C.{u}) (hA : A₀.d (-1) 0 = 0)
    (hM : Nonempty ((HomologicalComplex.quasiIso G.{u} (ComplexShape.up ℤ)).Q.obj M ≅
      (HomologicalComplex.quasiIso G.{u} (ComplexShape.up ℤ)).Q.obj A₀)) :
    ∃ (J : Type u) (cat : CategoryTheory.Category.{u} J),
      letI : CategoryTheory.Category.{u} J := cat
      let W := HomologicalComplex.quasiIso G.{u} (ComplexShape.up ℤ)
      let WJ := W.functorCategory J
      let L := Limits.lim (J := J) (C := C.{u})
      ∃ (A : J ⥤ C.{u}), (∀ j, (A.obj j).d (-1) 0 = 0) ∧
        ∃ (R : WJ.Localization ⥤ W.Localization) (α : L ⋙ W.Q ⟶ WJ.Q ⋙ R),
          R.IsRightDerivedFunctor α WJ ∧ Nonempty (W.Q.obj M ≅ R.obj (WJ.Q.obj A)) := by
  classical
  let J := Discrete (PUnit.{u+1})
  let j : J := ⟨PUnit.unit⟩
  let W := HomologicalComplex.quasiIso G.{u} (ComplexShape.up ℤ)
  let WJ := W.functorCategory J
  let L := Limits.lim (J := J) (C := C.{u})
  let A : J ⥤ C.{u} := (Functor.const J).obj A₀
  have hj : IsInitial j := IsInitial.ofUniqueHom
    (fun x => Discrete.eqToHom (Subsingleton.elim j.as x.as))
    (fun _ _ => Subsingleton.elim _ _)
  let π := Limits.lim.π (C := C.{u}) j
  have hπ (F : J ⥤ C.{u}) : IsIso (π.app F) := isIso_π_of_isInitial hj F
  have hL : WJ.IsInvertedBy (L ⋙ W.Q) := by
    intro F F' f hf
    have : IsIso (W.Q.map (f.app j)) := Localization.inverts W.Q W _ (hf j)
    have h := π.naturality f
    change L.map f ≫ π.app F' = π.app F ≫ f.app j at h
    have h' := congrArg (fun k => W.Q.map k) h
    simp only [Functor.map_comp] at h'
    have := hπ F
    have := hπ F'
    have : IsIso (W.Q.map (L.map f) ≫ W.Q.map (π.app F')) := by
      rw [h']
      infer_instance
    change IsIso (W.Q.map (L.map f))
    exact IsIso.of_isIso_comp_right _ (W.Q.map (π.app F'))
  let R := Localization.lift (L ⋙ W.Q) hL WJ.Q
  let e := Localization.fac (L ⋙ W.Q) hL WJ.Q
  obtain ⟨i⟩ := hM
  refine ⟨J, inferInstance, A, fun _ => hA, R, e.inv, ?_, ?_⟩
  · exact Functor.isRightDerivedFunctor_of_inverts WJ R e
  · have := hπ A
    exact ⟨i ≪≫ (W.Q.mapIso (asIso (π.app A))).symm ≪≫ (e.app A).symm⟩


noncomputable def pairData {F H I D P T : G.{u}}
    (e : H ⟶ I) [Mono e] (p : I ⟶ P) (t : P ⟶ T) [Mono t]
    (ep : e ≫ p = 0) (he : IsLimit (KernelFork.ofι e ep))
    (b : F ⟶ D) [Epi b]
    (f : F ⟶ I ⊞ D) (g : I ⊞ D ⟶ T) (fg : f ≫ g = 0)
    (hf : f = b ≫ biprod.inr) (hg : g = biprod.fst ≫ p ≫ t) :
    (ShortComplex.mk f g fg).LeftHomologyData := by
  let i : H ⊞ D ⟶ I ⊞ D := biprod.map e (𝟙 D)
  have wi : i ≫ g = 0 := by
    rw [hg]
    simp [i, reassoc_of% ep]
  have hi : IsLimit (KernelFork.ofι i wi) := by
    apply Fork.IsLimit.mk'
    intro s
    have hs : (s.ι ≫ biprod.fst) ≫ p = 0 := by
      rw [← cancel_mono t, zero_comp, Category.assoc, Category.assoc, ← hg]
      exact KernelFork.condition s
    let l := KernelFork.IsLimit.lift' he (s.ι ≫ biprod.fst) hs
    have hl : l.val ≫ e = s.ι ≫ biprod.fst := l.property
    refine ⟨biprod.lift l.val (s.ι ≫ biprod.snd), ?_, ?_⟩
    · apply biprod.hom_ext <;> simp [i, hl]
    · intro m hm
      apply biprod.hom_ext
      · rw [← cancel_mono e]
        have h := congrArg (fun k => k ≫ (biprod.fst : I ⊞ D ⟶ I)) hm
        simpa [i, hl] using h
      · have h := congrArg (fun k => k ≫ (biprod.snd : I ⊞ D ⟶ D)) hm
        simpa [i] using h
  have hfac : hi.lift (KernelFork.ofι f fg) = b ≫ biprod.inr := by
    have hm : Mono i := by
      change Mono (KernelFork.ofι i wi).ι
      exact mono_of_isLimit_fork hi
    rw [← cancel_mono i]
    exact (by simpa [i, hf] using hi.fac (KernelFork.ofι f fg) WalkingParallelPair.zero)
  have wπ : hi.lift (KernelFork.ofι f fg) ≫ (biprod.fst : H ⊞ D ⟶ H) = 0 := by
    simp [hfac]
  refine ⟨H ⊞ D, H, i, biprod.fst, wi, hi, wπ, ?_⟩
  apply Cofork.IsColimit.mk'
  intro s
  have hs : (biprod.inr : D ⟶ H ⊞ D) ≫ s.π = 0 := by
    rw [← cancel_epi b, comp_zero, ← Category.assoc, ← hfac]
    exact CokernelCofork.condition s
  refine ⟨biprod.inl ≫ s.π, ?_, ?_⟩
  · apply biprod.hom_ext' <;> simp [hs]
  · intro m hm
    have h := congrArg (fun k => (biprod.inl : H ⟶ H ⊞ D) ≫ k) hm
    simpa using h

theorem quasiOfData {S T : ShortComplex G.{u}} (φ : S ⟶ T)
    (hS : S.LeftHomologyData) (hT : T.LeftHomologyData)
    (k : hS.K ⟶ hT.K) (h : hS.H ≅ hT.H)
    (hk : k ≫ hT.i = hS.i ≫ φ.τ₂) (hh : hS.π ≫ h.hom = k ≫ hT.π) :
    ShortComplex.QuasiIso φ := by
  let data : ShortComplex.LeftHomologyMapData φ hS hT :=
    { φK := k
      φH := h.hom
      commi := hk
      commf' := by
        rw [← cancel_mono hT.i]
        simp only [Category.assoc, hk, ShortComplex.LeftHomologyData.f'_i,
          ShortComplex.LeftHomologyData.f'_i_assoc]
        exact φ.comm₁₂.symm
      commπ := hh }
  exact data.quasiIso_iff.mpr (show IsIso h.hom from inferInstance)

noncomputable abbrev leftH (M : C.{u}) (i : ℤ) := (M.sc i).leftHomology

noncomputable abbrev E (M : C.{u}) (i : ℤ) := envelope (leftH M i)

noncomputable abbrev emb (M : C.{u}) (i : ℤ) := intoEnvelope (leftH M i)

noncomputable abbrev Q (M : C.{u}) (i : ℤ) := cokernel (emb M (i - 1))

noncomputable def qmap (M : C.{u}) (i : ℤ) : E M i ⟶ Q M (i + 1) :=
  cokernel.π (emb M i) ≫
    eqToHom (congrArg (fun j => cokernel (emb M j)) (show i = (i+1)-1 by omega))

theorem emb_qmap (M : C.{u}) (i : ℤ) : emb M i ≫ qmap M i = 0 := by
  simp [qmap, ← Category.assoc]

instance (M : C.{u}) (i : ℤ) : Epi (qmap M i) := by
  unfold qmap
  infer_instance

noncomputable def embKernel (M : C.{u}) (i : ℤ) :
    IsLimit (KernelFork.ofι (emb M i) (emb_qmap M i)) := by
  exact isKernelCompMono
    (Abelian.monoIsKernelOfCokernel _ (cokernelIsCokernel (emb M i)))
    (eqToHom _) rfl

theorem nextD (i : ℤ) : (ComplexShape.up ℤ).next i = i + 1 :=
  (ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl)

theorem prevD (i : ℤ) : (ComplexShape.up ℤ).prev i = i - 1 := by
  apply ComplexShape.prev_eq'
  change (i - 1) + 1 = i
  omega

theorem extendAlongD (M : C.{u}) (i : ℤ) {Y : G.{u}} [Injective Y]
    (a : M.X i ⟶ Y) (ha : M.iCycles i ≫ a = 0) :
    ∃ b : M.X (i + 1) ⟶ Y, M.d i (i + 1) ≫ b = a := by
  let d := M.d i (i + 1)
  let k := KernelFork.IsLimit.lift' (M.cyclesIsKernel i (i+1) (nextD i))
    (kernel.ι d) (kernel.condition d)
  have hk : k.val ≫ M.iCycles i = kernel.ι d := k.property
  have haz : kernel.ι d ≫ a = 0 := by rw [← hk, Category.assoc, ha, comp_zero]
  let a' := cokernel.desc (kernel.ι d) a haz
  let m := Abelian.factorThruCoimage d
  let b := Injective.factorThru a' m
  refine ⟨b, ?_⟩
  calc
    d ≫ b = (Abelian.coimage.π d ≫ m) ≫ b :=
      congrArg (fun k : M.X i ⟶ M.X (i+1) => k ≫ b) (Abelian.coimage.fac d).symm
    _ = a := by
      rw [Category.assoc]
      change Abelian.coimage.π d ≫ (m ≫ Injective.factorThru a' m) = a
      rw [Injective.comp_factorThru]
      exact cokernel.π_desc _ _ _

noncomputable def leftπ (M : C.{u}) (i : ℤ) : M.cycles i ⟶ leftH M i :=
  (M.sc i).leftHomologyπ

noncomputable def firstMap (M : C.{u}) (i : ℤ) : M.X i ⟶ E M i :=
  by
  have : Injective (E M i) := AddCommGrpCat.injective_of_divisible _
  have : Mono (M.iCycles i) := by
    change Mono (M.sc i).iCycles
    infer_instance
  exact Injective.factorThru (leftπ M i ≫ emb M i) (M.iCycles i)

theorem cycles_firstMap (M : C.{u}) (i : ℤ) :
    M.iCycles i ≫ firstMap M i = leftπ M i ≫ emb M i := by
  unfold firstMap
  exact Injective.comp_factorThru _ _

theorem differential_firstMap (M : C.{u}) (i : ℤ) :
    M.d i (i + 1) ≫ firstMap M (i + 1) = 0 := by
  have hz : M.toCycles i (i+1) ≫ leftπ M (i+1) = 0 := by
    have h := M.toCycles_comp_homologyπ i (i+1)
    let iso : M.homology (i+1) ≅ leftH M (i+1) := (M.sc (i+1)).leftHomologyIso.symm
    have hπ : M.homologyπ (i+1) ≫ iso.hom = leftπ M (i+1) :=
      (M.sc (i+1)).homologyπ_comp_leftHomologyIso_inv
    rw [← hπ, ← Category.assoc, h, zero_comp]
  rw [← M.toCycles_i i (i+1), Category.assoc, cycles_firstMap,
    ← Category.assoc, hz, zero_comp]

theorem existsSecondMap (M : C.{u}) (i : ℤ) :
    ∃ b : M.X (i + 1) ⟶ Q M (i + 1),
      M.d i (i + 1) ≫ b = firstMap M i ≫ qmap M i := by
  have : Injective (Q M (i+1)) := injectiveCokernel (emb M (i+1-1))
  apply extendAlongD
  rw [← Category.assoc, cycles_firstMap, Category.assoc, emb_qmap, comp_zero]

noncomputable def secondAt (M : C.{u}) (j i : ℤ) (h : i+1 = j) :
    M.X j ⟶ Q M j := by
  subst j
  exact Classical.choose (existsSecondMap M i)

noncomputable def secondMap (M : C.{u}) (i : ℤ) : M.X i ⟶ Q M i :=
  secondAt M i (i-1) (by omega)

theorem differential_secondMap (M : C.{u}) (i : ℤ) :
    M.d i (i + 1) ≫ secondMap M (i + 1) = firstMap M i ≫ qmap M i := by
  have h (j k : ℤ) (hj : j+1 = i+1) (hk : k+1 = i+1) :
      secondAt M (i+1) j hj = secondAt M (i+1) k hk := by
    have : j = k := by omega
    subst k
    rfl
  unfold secondMap
  rw [h _ i _ rfl]
  exact Classical.choose_spec (existsSecondMap M i)

noncomputable abbrev model (M : C.{u}) : C.{u} :=
  CochainComplex.of (fun i => E M i ⊞ Q M i)
    (fun i => biprod.fst ≫ qmap M i ≫ biprod.inr)
    (by intro i; simp)

theorem model_d (M : C.{u}) (i : ℤ) :
    (model M).d i (i + 1) = biprod.fst ≫ qmap M i ≫ biprod.inr :=
  CochainComplex.of_d (fun j => E M j ⊞ Q M j)
    (fun j => biprod.fst ≫ qmap M j ≫ biprod.inr) i

noncomputable def toModel (M : C.{u}) : M ⟶ model M :=
  CochainComplex.ofHom (fun i => biprod.lift (firstMap M i) (secondMap M i))
    (by
      intro i
      rw [model_d]
      apply biprod.hom_ext <;>
        simp only [Category.assoc, biprod.lift_fst_assoc, biprod.lift_fst, biprod.lift_snd, biprod.inr_fst,
          biprod.inr_snd, comp_zero, Category.comp_id, differential_firstMap, differential_secondMap])

noncomputable abbrev zeroModel (M : C.{u}) : C.{u} :=
  CochainComplex.of (leftH M) (fun _ => 0) (by simp)

theorem zeroModel_d (M : C.{u}) (i : ℤ) : (zeroModel M).d i (i+1) = 0 :=
  CochainComplex.of_d (leftH M) (fun _ => 0) i

noncomputable def zeroToModel (M : C.{u}) : zeroModel M ⟶ model M :=
  CochainComplex.ofHom (fun i => emb M i ≫ biprod.inl) (by
    intro i
    rw [model_d, zeroModel_d]
    simp only [Category.assoc, biprod.inl_fst_assoc, reassoc_of% emb_qmap M i, zero_comp])


theorem epiIn (M : C.{u}) (j i : ℤ) (h : j + 1 = i) :
    Epi ((model M).d j i ≫ (biprod.snd : (model M).X i ⟶ Q M i)) := by
  subst i
  rw [model_d]
  simp only [Category.assoc, biprod.inr_snd, Category.comp_id]
  infer_instance

theorem inFactor (M : C.{u}) (j i : ℤ) (h : j + 1 = i) :
    (model M).d j i =
      ((model M).d j i ≫ (biprod.snd : (model M).X i ⟶ Q M i)) ≫ biprod.inr := by
  subst i
  rw [model_d]
  simp

noncomputable def modelData (M : C.{u}) (i : ℤ) :
    ((model M).sc i).LeftHomologyData := by
  let j := (ComplexShape.up ℤ).prev i
  have hj : j+1=i := by dsimp [j]; rw [prevD]; omega
  let f := (model M).d j i
  let g := (model M).d i ((ComplexShape.up ℤ).next i)
  let b := f ≫ (biprod.snd : (model M).X i ⟶ Q M i)
  have : Epi b := epiIn M j i hj
  let t : Q M (i+1) ⟶ (model M).X (i+1) := biprod.inr
  have hg : (model M).d i (i+1) = biprod.fst ≫ qmap M i ≫ t := model_d M i
  have h : (ComplexShape.up ℤ).next i = i+1 := nextD i
  change (ShortComplex.mk f g _).LeftHomologyData
  refine pairData (emb M i) (qmap M i)
    (t ≫ eqToHom (congrArg (model M).X h.symm))
    (emb_qmap M i) (embKernel M i) b f g _ (inFactor M j i hj) ?_
  have htransport (k : ℤ) (hk : k = i+1) :
      (model M).d i k = biprod.fst ≫ qmap M i ≫
        t ≫ eqToHom (congrArg (model M).X hk.symm) := by
    subst k
    simpa using hg
  exact htransport _ h

theorem quasiToModel (M : C.{u}) : QuasiIso (toModel M) := by
  constructor
  intro i
  constructor
  let S := M.sc i
  let T := (model M).sc i
  let φ : S ⟶ T := (HomologicalComplex.shortComplexFunctor G.{u} (ComplexShape.up ℤ) i).map (toModel M)
  let hS := S.leftHomologyData
  let hT := modelData M i
  let k : M.cycles i ⟶ leftH M i ⊞ Q M i :=
    biprod.lift (leftπ M i) (M.iCycles i ≫ secondMap M i)
  refine quasiOfData φ hS hT k (Iso.refl (leftH M i)) ?_ ?_
  · change k ≫ biprod.map (emb M i) (𝟙 (Q M i)) =
      M.iCycles i ≫ biprod.lift (firstMap M i) (secondMap M i)
    apply biprod.hom_ext
    · simp only [k, Category.assoc, biprod.map_fst, biprod.lift_fst_assoc,
        biprod.lift_fst, cycles_firstMap]
    · simp only [k, Category.assoc, biprod.map_snd, Category.comp_id, biprod.lift_snd]
  · change leftπ M i ≫ 𝟙 _ = k ≫ biprod.fst
    rw [Category.comp_id]
    exact (biprod.lift_fst _ _).symm

noncomputable def zeroData (M : C.{u}) (i : ℤ) :
    ((zeroModel M).sc i).LeftHomologyData := by
  let S := (zeroModel M).sc i
  have hf : S.f = 0 := by
    change (zeroModel M).d ((ComplexShape.up ℤ).prev i) i = 0
    have hh : ∀ j : ℤ, j+1=i → (zeroModel M).d j i = 0 := by
      intro j hj
      subst i
      exact zeroModel_d M j
    apply hh
    rw [prevD]
    omega
  have hg : S.g = 0 := by
    change (zeroModel M).d i ((ComplexShape.up ℤ).next i) = 0
    rw [nextD]
    exact zeroModel_d M i
  exact ShortComplex.LeftHomologyData.ofZeros S hf hg

theorem quasiZeroToModel (M : C.{u}) : QuasiIso (zeroToModel M) := by
  constructor
  intro i
  constructor
  let φ := (HomologicalComplex.shortComplexFunctor G.{u} (ComplexShape.up ℤ) i).map (zeroToModel M)
  refine quasiOfData φ (zeroData M i) (modelData M i) biprod.inl (Iso.refl (leftH M i)) ?_ ?_
  · change biprod.inl ≫ biprod.map (emb M i) (𝟙 (Q M i)) =
      𝟙 _ ≫ (emb M i ≫ biprod.inl)
    simp
  · change 𝟙 (leftH M i) ≫ 𝟙 _ = biprod.inl ≫ biprod.fst
    simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_148890.main := by
  intro M
  open OMA_Helpers in
  let W := HomologicalComplex.quasiIso AddCommGrpCat (ComplexShape.up ℤ)
  have h₁ : IsIso (W.Q.map (toModel M)) :=
    Localization.inverts W.Q W _ ((HomologicalComplex.mem_quasiIso_iff _).mpr (quasiToModel M))
  have h₂ : IsIso (W.Q.map (zeroToModel M)) :=
    Localization.inverts W.Q W _ ((HomologicalComplex.mem_quasiIso_iff _).mpr (quasiZeroToModel M))
  exact singletonLimit M (zeroModel M) (zeroModel_d M (-1))
    ⟨asIso (W.Q.map (toModel M)) ≪≫ (asIso (W.Q.map (zeroToModel M))).symm⟩
