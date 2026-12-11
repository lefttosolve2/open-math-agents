import OMAStatements.S_mo_403013

open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopCat.Presheaf TopologicalSpace
open scoped Topology Classical
open OMA.S_mo_403013

namespace M
noncomputable section

abbrev Q1 := ModuleCat.of ℚ ℚ
abbrev st {X : TopCat} (x : X) := TopCat.Sheaf.forget (ModuleCat ℚ) X ⋙ stalkFunctor (ModuleCat ℚ) x
abbrev sc {X : TopCat} (U : Opens X) :=
  sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) ⋙
    (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op U)

def sky {X : TopCat} (x : X) : Sheaves X := skyscraperSheaf x Q1

variable {X : TopCat}

lemma away0 [T1Space X] {x y : X} (h : x ≠ y) : IsZero ((st y).obj (sky x)) :=
  (skyscraperPresheafStalkOfNotSpecializesIsTerminal x Q1 fun s => h (specializes_iff_eq.mp s)).isZero

lemma map0 {F G : Sheaves X} (f : F ⟶ G) (h : ∀ x : X, (st x).map f = 0) : f = 0 := by
  refine CategoryTheory.Sheaf.hom_ext ?_
  ext U s
  apply section_ext G U.unop
  intro x hx
  have h0 : (stalkFunctor (ModuleCat ℚ) x).map f.hom = 0 := h x
  change G.presheaf.germ U.unop x hx (f.hom.app U s) = G.presheaf.germ U.unop x hx 0
  rw [← stalkFunctor_map_germ_apply U.unop x hx f.hom s, h0]
  change ((0 : F.presheaf.stalk x ⟶ G.presheaf.stalk x).hom) _ = _
  simp

lemma skySimple [T1Space X] (x : X) : Simple (sky x) := by
  refine ⟨fun {F} f _ => ⟨fun _ hz => ?_, fun hn => ?_⟩⟩
  · exact not_subsingleton ℚ <| ModuleCat.isZero_iff_subsingleton.1 <|
      ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).1 (IsZero.of_epi_eq_zero f hz) x).of_iso
        (skyscraperPresheafStalkOfSpecializes x Q1 specializes_rfl).symm
  · have ht : (st x).map f ≠ 0 := fun hz => hn <| map0 f fun y => by
      by_cases hy : x = y
      · subst y; exact hz
      · exact (away0 hy).eq_of_tgt _ 0
    refine (isIso_iff_stalkFunctor_map_iso f).2 fun y => ?_
    change IsIso ((st y).map f)
    by_cases hy : x = y
    · subst y
      have : Simple Q1 := (simple_iff_isSimpleModule' Q1).2 inferInstance
      have : Simple ((st x).obj (sky x)) :=
        Simple.of_iso (skyscraperPresheafStalkOfSpecializes x Q1 specializes_rfl)
      exact isIso_of_mono_of_nonzero ht
    · exact isIso_of_source_target_iso_zero _
        (IsZero.of_mono ((st y).map f) (away0 hy)).isoZero (away0 hy).isoZero

lemma simpleSubq (X : TopCat) [T1Space X] : HasSimpleSubquotients X := by
  intro F hF
  obtain ⟨x, hx⟩ : ∃ x : X, ¬ IsZero ((st x).obj F) := by
    by_contra! h; exact hF ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).2 h)
  have : Nontrivial ((st x).obj F) :=
    not_subsingleton_iff_nontrivial.1 fun h => hx (ModuleCat.isZero_iff_subsingleton.2 h)
  obtain ⟨v, hv⟩ := exists_ne (0 : (st x).obj F)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ hv
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x
  let f : F ⟶ sky x := adj.homEquiv F Q1 (ModuleCat.ofHom l)
  have hf : f ≠ 0 := fun hf => one_ne_zero <| by
    have he := congrArg (fun u : (st x).obj F ⟶ Q1 => u v)
      ((adj.homEquiv F Q1).injective (hf.trans (adj.homAddEquiv_zero F Q1).symm))
    change l v = 0 at he; exact hl.symm.trans he
  have : Simple (sky x) := skySimple x
  have : Epi f := epi_of_nonzero_to_simple hf
  exact ⟨⊤, sky x, (⊤ : Subobject F).arrow ≫ f, inferInstance, epi_comp _ _⟩

def ch (F : TopCat.Presheaf (ModuleCat ℚ) X) (U : Opens X) (s : F.obj (op U)) (x : U) :
    F.EtaleSpace := ⟨x.1, F.germ U x.1 x.2 s⟩

lemma chCont (F : TopCat.Presheaf (ModuleCat ℚ) X) (U : Opens X) (s : F.obj (op U)) :
    Continuous (ch F U s) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, t, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun x ⟨hxV, heq⟩ => ?_
  obtain ⟨W, hxW, iU, iV, hW⟩ := F.germ_eq x.1 x.2 hxV s t heq
  filter_upwards [(W.isOpen.preimage continuous_subtype_val).mem_nhds hxW] with y hy
  refine ⟨iV.le hy, ?_⟩
  change F.germ U y.1 y.2 s = F.germ V y.1 (iV.le hy) t
  rw [← F.germ_res_apply iU y.1 hy s, hW, F.germ_res_apply]

lemma etaleLC [LocallyCompactSpace X] (F : TopCat.Presheaf (ModuleCat ℚ) X) :
    LocallyCompactSpace F.EtaleSpace := by
  refine ⟨fun z N hN => ?_⟩
  obtain ⟨U, hzU, s, hs⟩ := F.exists_germ_eq z.germ
  have hz : ch F U s ⟨z.base, hzU⟩ = z := by cases z; exact congrArg (EtaleSpace.mk _) hs
  have ho : IsOpenMap (ch F U s) := fun V hV => by
    have hgo : IsOpen {w : F.EtaleSpace | ∃ h : w.base ∈ U, w.germ = F.germ U w.base h s} :=
      isOpen_generateFrom_of_mem ⟨U, s, rfl⟩
    have hf : ch F U s '' V = {w | ∃ h : w.base ∈ U, w.germ = F.germ U w.base h s} ∩
        (EtaleSpace.base ⁻¹' (Subtype.val '' V)) := by
      ext ⟨y, v⟩; refine ⟨?_, ?_⟩
      · rintro ⟨x, hx, h⟩; cases h; exact ⟨⟨x.2, rfl⟩, x, hx, rfl⟩
      · rintro ⟨⟨_, hg⟩, x, hx, h⟩; dsimp at h hg; subst h; exact ⟨x, hx, congrArg (EtaleSpace.mk x.1) hg.symm⟩
    rw [hf]
    exact hgo.inter ((U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hV).preimage (EtaleSpace.continuous_base F))
  have := U.isOpen.locallyCompactSpace
  obtain ⟨K, hKx, hKN, hK⟩ := local_compact_nhds ((chCont F U s).continuousAt (hz.symm ▸ hN))
  exact ⟨ch F U s '' K, by simpa only [hz] using ho.image_mem_nhds hKx,
    image_subset_iff.2 hKN, hK.image (chCont F U s)⟩

lemma imgOpen {F G : TopCat.Presheaf (ModuleCat ℚ) X} (f : F ⟶ G) :
    IsOpen {z : G.EtaleSpace | ∃ v : F.stalk z.base, (stalkFunctor (ModuleCat ℚ) z.base).map f v = z.germ} := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨v, hv⟩ => ?_
  obtain ⟨U, hz, s, hs⟩ := F.exists_germ_eq v
  filter_upwards [z.eventually_nhds hz (f.app (op U) s) (by rw [← stalkFunctor_map_germ_apply, hs, hv])]
    with y ⟨hyU, hyg⟩
  exact ⟨F.germ U y.base hyU s, by rw [stalkFunctor_map_germ_apply, hyg]⟩

def opS {F : Sheaves X} (S : Subobject F) : Opens F.presheaf.EtaleSpace :=
  ⟨{z | ∃ v, (st z.base).map S.arrow v = z.germ}, imgOpen S.arrow.hom⟩

lemma opSMono {F : Sheaves X} : Monotone (opS (F := F)) :=
  fun S T h z ⟨v, hv⟩ => ⟨(st z.base).map (Subobject.ofLE S T h) v, by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Subobject.ofLE_arrow, hv]⟩

lemma opSTop {F : Sheaves X} (z : F.presheaf.EtaleSpace) : z ∈ opS (⊤ : Subobject F) := by
  let L := st z.base
  let g : L.obj F := z.germ
  exact ⟨inv (L.map (⊤ : Subobject F).arrow) g,
    congrArg (fun m : L.obj F ⟶ L.obj F => m g) (IsIso.inv_hom_id (L.map (⊤ : Subobject F).arrow))⟩

lemma subLe {F : Sheaves X} {S T : Subobject F} (h : opS S ≤ opS T) : S ≤ T := by
  have hc : S.arrow ≫ cokernel.π T.arrow = 0 := map0 _ fun x => by
    ext v
    obtain ⟨w, hw⟩ := h (show (⟨x, (st x).map S.arrow v⟩ : F.presheaf.EtaleSpace) ∈ opS S from ⟨v, rfl⟩)
    change (st x).map T.arrow w = (st x).map S.arrow v at hw
    change (st x).map (S.arrow ≫ cokernel.π T.arrow) v = 0
    rw [Functor.map_comp, ConcreteCategory.comp_apply, ← hw, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, cokernel.condition, Functor.map_zero]; rfl
  exact Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow hc) (Abelian.monoLift_comp _ _ _)

lemma opSSup {F : Sheaves X} {I : Type} [Nonempty I] (S : I → Subobject F) (hS : Directed (· ≤ ·) S) :
    opS (⨆ i, S i) = ⨆ i, opS (S i) := by
  refine le_antisymm (fun z hz => ?_) (iSup_le fun i => opSMono (le_iSup S i))
  let L := st z.base
  let f : (∐ fun i => (S i : Sheaves X)) ⟶ F := Sigma.desc fun i => (S i).arrow
  have hle : (⨆ i, S i) ≤ imageSubobject f := iSup_le fun i =>
    Subobject.le_of_comm (Sigma.ι (fun i => (S i : Sheaves X)) i ≫ factorThruImageSubobject f) (by simp [f])
  let R : Submodule ℚ (L.obj F) := ⨆ i, LinearMap.range (L.map (S i).arrow).hom
  let q : L.obj F ⟶ ModuleCat.of ℚ (L.obj F ⧸ R) := ModuleCat.ofHom R.mkQ
  have hq : L.map f ≫ q = 0 := (isColimitOfPreserves L (coproductIsCoproduct _)).hom_ext fun ⟨i⟩ => by
    let ι := Sigma.ι (fun i => (S i : Sheaves X)) i
    change L.map ι ≫ L.map f ≫ q = L.map ι ≫ 0
    rw [← Category.assoc, ← L.map_comp, show ι ≫ f = (S i).arrow by simp [ι, f], comp_zero]
    ext v; exact (Submodule.Quotient.mk_eq_zero R).2
      (le_iSup (fun i => LinearMap.range (L.map (S i).arrow).hom) i ⟨v, rfl⟩)
  obtain ⟨v, hv⟩ := opSMono hle hz
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (L.map (factorThruImageSubobject f))).1 (Functor.map_epi L _) v
  have he : L.map f w = z.germ := by
    rw [← imageSubobject_arrow_comp f, L.map_comp, ConcreteCategory.comp_apply, hw]; exact hv
  have hzR : z.germ ∈ R := (Submodule.Quotient.mk_eq_zero R).1 <| by
    have h0 := congrArg (fun m : L.obj (∐ fun i => (S i : Sheaves X)) ⟶ _ => m w) hq
    change R.mkQ (L.map f w) = 0 at h0; rwa [he] at h0
  have hm : Monotone (fun A : Subobject F => LinearMap.range (L.map A.arrow).hom) :=
    fun A B h x ⟨u, hu⟩ => ⟨L.map (Subobject.ofLE A B h) u, by
      change L.map B.arrow (L.map (Subobject.ofLE A B h) u) = x
      rw [← ConcreteCategory.comp_apply, ← L.map_comp, Subobject.ofLE_arrow]; exact hu⟩
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ (Directed.mono_comp (· ≤ ·) hm hS)).1 hzR
  exact le_iSup (fun i => opS (S i)) i hi

lemma kLift {C : Type*} [Category C] [HasZeroMorphisms C] {L : C ⥤ ModuleCat.{0} ℚ}
    [L.PreservesZeroMorphisms] {A B : C} (f : A ⟶ B) [HasKernel f]
    [PreservesLimit (parallelPair f 0) L] (v : L.obj A)
    (he : ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v) ≫ L.map f = 0) :
    ∃ t : L.obj (kernel f), L.map (kernel.ι f) t = v := by
  let e : Q1 ⟶ L.obj A := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ v)
  let c : KernelFork (L.map f) := KernelFork.ofι e he
  let u : Q1 ⟶ L.obj (kernel f) := (isLimitOfHasKernelOfPreservesLimit L f).lift c
  have hu : u ≫ L.map (kernel.ι f) = e := (isLimitOfHasKernelOfPreservesLimit L f).fac c .zero
  exact ⟨u (1 : ℚ), (congrArg (fun m : Q1 ⟶ L.obj A => m (1 : ℚ)) hu).trans
    (LinearMap.toSpanSingleton_apply_one ℚ _ v)⟩

lemma kerIff {F G : Sheaves X} (f : F ⟶ G) (z : F.presheaf.EtaleSpace) :
    z ∈ opS (kernelSubobject f) ↔ (st z.base).map f z.germ = 0 := by
  let L := st z.base
  refine ⟨fun ⟨v, hv⟩ => ?_, fun h => ?_⟩
  · change L.map (kernelSubobject f).arrow v = z.germ at hv
    change L.map f z.germ = 0
    rw [← hv, ← ConcreteCategory.comp_apply, ← L.map_comp, kernelSubobject_arrow_comp, L.map_zero]; rfl
  · let g : L.obj F := z.germ
    obtain ⟨v, hv⟩ := kLift (L := L) f g <| ModuleCat.hom_ext <| LinearMap.ext_ring <| by
      simpa using (show L.map f g = 0 from h)
    refine ⟨L.map (kernelSubobjectIso f).inv v, ?_⟩
    change L.map (kernelSubobject f).arrow (L.map (kernelSubobjectIso f).inv v) = z.germ
    rw [← ConcreteCategory.comp_apply, ← L.map_comp, kernelSubobject_arrow']; exact hv

lemma opSInf {F : Sheaves X} {J : Type} (S : J → Subobject F) :
    opS (⨅ j, S j) = ⨅ j, opS (S j) := by
  refine le_antisymm (le_iInf fun j => opSMono (iInf_le S j)) fun z hz => ?_
  let W := ⨅ j, opS (S j)
  obtain ⟨U, hzU, s, hs⟩ := F.presheaf.exists_germ_eq z.germ
  let V : Opens X := ⟨Subtype.val '' (ch F.presheaf U s ⁻¹' (W : Set _)),
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (W.isOpen.preimage (chCont F.presheaf U s))⟩
  have hVU : V ≤ U := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hzV : z.base ∈ V := ⟨⟨z.base, hzU⟩, by
    have hc : ch F.presheaf U s ⟨z.base, hzU⟩ = z := by cases z; exact congrArg (EtaleSpace.mk _) hs
    change ch F.presheaf U s ⟨z.base, hzU⟩ ∈ W; rwa [hc], rfl⟩
  let τ := F.presheaf.map (homOfLE hVU).op s
  let L : Sheaves X ⥤ ModuleCat.{0} ℚ := sc V
  have hzero (j : J) : L.map (cokernel.π (S j).arrow) τ = 0 := by
    apply section_ext (cokernel (S j).arrow) V; intro x hx
    have hg : (⟨x, F.presheaf.germ V x hx τ⟩ : F.presheaf.EtaleSpace) ∈ W := by
      obtain ⟨y, hy, rfl⟩ := hx; change ch F.presheaf U s y ∈ W at hy
      convert hy using 1
      exact congrArg (EtaleSpace.mk y.1) (F.presheaf.germ_res_apply (homOfLE hVU) y.1 (show y.1 ∈ V from ⟨y, hy, rfl⟩) s)
    obtain ⟨v, hv⟩ := (iInf_le (fun j => opS (S j)) j) hg
    change (st x).map (S j).arrow v = F.presheaf.germ V x hx τ at hv
    change (cokernel (S j).arrow).presheaf.germ V x hx ((cokernel.π (S j).arrow).hom.app (op V) τ) =
      (cokernel (S j).arrow).presheaf.germ V x hx 0
    refine (stalkFunctor_map_germ_apply V x hx (cokernel.π (S j).arrow).hom τ).symm.trans <|
      Eq.trans ?_ (map_zero ((cokernel (S j).arrow).presheaf.germ V x hx).hom).symm
    change (st x).map (cokernel.π (S j).arrow) (F.presheaf.germ V x hx τ) = 0
    rw [← hv, ← ConcreteCategory.comp_apply, ← Functor.map_comp, cokernel.condition, Functor.map_zero]; rfl
  let T : J → Sheaves X := fun j => cokernel (S j).arrow
  let f : F ⟶ ∏ᶜ T := Pi.lift fun j => cokernel.π (S j).arrow
  have : PreservesLimits L := (inferInstance : PreservesLimits (sc V))
  have : PreservesLimitsOfShape (Discrete J) L := PreservesLimitsOfSize.preservesLimitsOfShape
  have : PreservesLimit (Discrete.functor T) L := PreservesLimitsOfShape.preservesLimit
  let e : Q1 ⟶ L.obj F := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ τ)
  have he : e ≫ L.map f = 0 :=
    (isLimitOfPreserves L (productIsProduct T)).hom_ext fun ⟨j⟩ => by
      change (e ≫ L.map f) ≫ L.map (Pi.π T j) = 0 ≫ L.map (Pi.π T j)
      rw [Category.assoc, ← L.map_comp, show f ≫ Pi.π T j = cokernel.π (S j).arrow by simp [f], zero_comp]
      exact ModuleCat.hom_ext <| LinearMap.ext_ring <| by simpa [e] using hzero j
  obtain ⟨t, ht⟩ := kLift (L := L) f τ he
  have hle : kernelSubobject f ≤ ⨅ j, S j := le_iInf fun j => by
    have h0 : (kernelSubobject f).arrow ≫ cokernel.π (S j).arrow = 0 := by
      rw [show cokernel.π (S j).arrow = f ≫ Pi.π T j by simp [f], ← Category.assoc,
        kernelSubobject_arrow_comp, zero_comp]
    exact Subobject.le_of_comm (Abelian.monoLift (S j).arrow _ h0) (Abelian.monoLift_comp _ _ _)
  let Lz := st z.base
  let w : Lz.obj (kernel f) := (kernel f).presheaf.germ V z.base hzV t
  have heq : Lz.map (kernelSubobjectIso f).inv ≫ Lz.map (kernelSubobject f).arrow = Lz.map (kernel.ι f) := by
    rw [← Lz.map_comp, kernelSubobject_arrow']
  exact opSMono hle ⟨Lz.map (kernelSubobjectIso f).inv w,
    (congrArg (fun m : Lz.obj (kernel f) ⟶ Lz.obj F => m w) heq).trans <|
      (stalkFunctor_map_germ_apply V z.base hzV (kernel.ι f).hom t).trans <|
        (congrArg (fun u => F.presheaf.germ V z.base hzV u) ht).trans <|
          (F.presheaf.germ_res_apply (homOfLE hVU) z.base hzV s).trans hs⟩

lemma lcAB6 (X : TopCat) [LocallyCompactSpace X] : SheafAB6 X := by
  intro F J I S hI hS
  have := etaleLC F.presheaf; have := hI
  have : Nonempty ((j : J) → I j) := ⟨fun j => Classical.choice (hI j)⟩
  have hD : Directed (· ≤ ·) (fun f : (j : J) → I j => ⨅ j, S j (f j)) := fun f g => by
    choose k hf hg using fun j => hS j (f j) (g j)
    exact ⟨k, le_iInf fun j => (iInf_le _ j).trans (hf j), le_iInf fun j => (iInf_le _ j).trans (hg j)⟩
  refine le_antisymm (subLe ?_) (iSup_le fun f => le_iInf fun j => (iInf_le _ j).trans (le_iSup _ _))
  rw [opSInf, opSSup _ hD]; intro z hz
  obtain ⟨K, hK, hzK, hKV⟩ := exists_compact_subset (⨅ j, opS (⨆ i, S j i)).isOpen hz
  have hcov (j : J) : ∃ i : I j, K ⊆ (opS (S j i) : Set _) :=
    hK.elim_directed_cover (fun i => (opS (S j i) : Set _)) (fun i => (opS (S j i)).isOpen)
      (by rw [← Opens.coe_iSup, ← opSSup (S j) (hS j)]; exact hKV.trans (iInf_le (fun j => opS (⨆ i, S j i)) j))
      (fun a b => let ⟨k, ha, hb⟩ := hS j a b; ⟨k, opSMono ha, opSMono hb⟩)
  choose f hf using hcov
  have hW : (⟨interior K, isOpen_interior⟩ : Opens _) ≤ opS (⨅ j, S j (f j)) := by
    rw [opSInf]; exact le_iInf fun j => interior_subset.trans (hf j)
  exact le_iSup (fun g : (j : J) → I j => opS (⨅ j, S j (g j))) f (hW hzK)

abbrev lPsh (X : TopCat) : X.Presheaf (ModuleCat ℚ) := (Functor.const (Opens X)ᵒᵖ).obj Q1
abbrev cl (X : TopCat) : Sheaves X := (constantSheaf (Opens.grothendieckTopology X) (ModuleCat ℚ)).obj Q1

def lg (x : X) : Q1 ⟶ (st x).obj (cl X) :=
  (lPsh X).Γgerm x ≫ (stalkFunctor (ModuleCat ℚ) x).map (toSheafify (Opens.grothendieckTopology X) (lPsh X))

lemma lgIso (x : X) : IsIso (lg x) := by
  let D := (OpenNhds.inclusion x).op ⋙ lPsh X
  let e := (colimit.isColimit D).coconePointUniqueUpToIso (isColimitConstCocone (OpenNhds x)ᵒᵖ Q1)
  have he : colimit.ι D (op ⟨⊤, trivial⟩) ≫ e.hom = 𝟙 Q1 :=
    (colimit.isColimit D).fac (constCocone (OpenNhds x)ᵒᵖ Q1) (op ⟨⊤, trivial⟩)
  have hg : (lPsh X).Γgerm x = e.inv := (cancel_mono e.hom).1 (he.trans e.inv_hom_id.symm)
  exact IsIso.comp_isIso' (hg ▸ e.isIso_inv) (stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat ℚ) (lPsh X))

def lp (x : X) : (cl X).presheaf.EtaleSpace := ⟨x, lg x 1⟩

lemma lpCont (X : TopCat) : Continuous (lp (X := X)) := by
  let u := toSheafify (Opens.grothendieckTopology X) (lPsh X)
  convert (chCont (cl X).presheaf ⊤ (u.app (op ⊤) (1 : ℚ))).comp
    (Continuous.subtype_mk continuous_id fun _ => trivial) using 1
  funext x; refine congrArg (EtaleSpace.mk x) ?_
  have h := (lPsh X).germ_res_apply (homOfLE (le_rfl : (⊤ : Opens X) ≤ ⊤)) x trivial (1 : ℚ)
  exact ((stalkFunctor_map_germ_apply ⊤ x trivial u (1 : ℚ)).symm.trans
    (congrArg (fun v => (stalkFunctor (ModuleCat ℚ) x).map u v) h)).symm

def pe (x : X) : cl X ⟶ sky x :=
  have := lgIso x
  (stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x).homEquiv _ Q1 (inv (lg x))

lemma peNe (x : X) : (st x).map (pe x) (lg x 1) ≠ 0 := by
  have := lgIso x
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x
  have hc : (st x).map (pe x) ≫ adj.counit.app Q1 = inv (lg x) :=
    (adj.homEquiv (cl X) Q1).symm_apply_apply (inv (lg x))
  intro h
  have h1 : inv (lg x) (lg x 1) = (1 : ℚ) := congrArg (fun m : Q1 ⟶ Q1 => m (1 : ℚ)) (IsIso.hom_inv_id (lg x))
  have hw : (adj.counit.app Q1).hom ((st x).map (pe x) (lg x 1)) = inv (lg x) (lg x 1) :=
    congrArg (fun m : (st x).obj (cl X) ⟶ Q1 => m (lg x 1)) hc
  have h01 : (0 : ℚ) = 1 := (map_zero (adj.counit.app Q1).hom).symm.trans <|
    (congrArg (adj.counit.app Q1).hom h).symm.trans (hw.trans h1)
  exact zero_ne_one h01

def po {G : Sheaves X} (g : G ⟶ cl X) (U : Opens X) : Subobject G :=
  ⨅ x : {x : X // x ∉ U}, kernelSubobject (g ≫ pe x.1)

lemma poLe {G : Sheaves X} (g : G ⟶ cl X) {U : Opens X} {x : X} (hx : x ∉ U) :
    po g U ≤ kernelSubobject (g ≫ pe x) :=
  iInf_le (fun y : {y : X // y ∉ U} => kernelSubobject (g ≫ pe y.1)) ⟨x, hx⟩

lemma poMono {G : Sheaves X} (g : G ⟶ cl X) : Monotone (po g) :=
  fun _ _ h => le_iInf fun x => poLe g fun hx => x.2 (h hx)

lemma memPo [T1Space X] {G : Sheaves X} (g : G ⟶ cl X) (U : Opens X)
    {z : G.presheaf.EtaleSpace} (hz : z.base ∈ U) : z ∈ opS (po g U) := by
  rw [po, opSInf]
  let W : Opens G.presheaf.EtaleSpace :=
    ⟨EtaleSpace.base ⁻¹' U, U.isOpen.preimage (EtaleSpace.continuous_base _)⟩
  have hW : W ≤ ⨅ x : {x : X // x ∉ U}, opS (kernelSubobject (g ≫ pe x.1)) :=
    le_iInf fun x w hw => (kerIff _ w).2 <|
      (ModuleCat.isZero_iff_subsingleton.1 (away0 fun (h : x.1 = w.base) => x.2 (h.symm ▸ hw))).elim _ _
  exact hW hz

lemma qFailAB6 : ¬ SheafAB6 (TopCat.of ℚ) := by
  intro h
  let X := TopCat.of ℚ; let F := cl X; let C := {a : ℝ // Irrational a}
  let out (a : C) (n : ℕ) : Opens ℚ :=
    ⟨{q | ((n : ℝ) + 1)⁻¹ < |(q : ℝ) - a.1|},
      isOpen_lt continuous_const (Rat.continuous_coe_real.sub continuous_const).abs⟩
  have hm (a : C) : Monotone (out a) := fun m n hmn q hq =>
    lt_of_le_of_lt (inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) (by exact_mod_cast Nat.add_le_add_right hmn 1)) hq
  let S (a : C) (n : ℕ) : Subobject F := po (𝟙 F) (out a n)
  have hcov (a : C) : (⨆ n, S a n) = ⊤ := top_unique <| subLe fun z _ => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr fun e => a.2 ⟨z.base, e⟩))
    exact opSMono (le_iSup (S a) n)
      (memPo (𝟙 F) (out a n) (show ((n : ℝ) + 1)⁻¹ < |(z.base : ℝ) - a.1| by simpa [one_div] using hn))
  have he := h F C (fun _ => ℕ) S (fun _ => ⟨0⟩) fun a => ((poMono (𝟙 F)).comp (hm a)).directed_le
  simp only [hcov, iInf_top] at he
  have hD : Directed (· ≤ ·) (fun f : C → ℕ => ⨅ a, S a (f a)) := fun f g =>
    ⟨fun a => max (f a) (g a),
      le_iInf fun a => (iInf_le _ a).trans (poMono _ (hm a (le_max_left _ _))),
      le_iInf fun a => (iInf_le _ a).trans (poMono _ (hm a (le_max_right _ _)))⟩
  have h0 : lp (0 : X) ∈ opS (⨆ f : C → ℕ, ⨅ a, S a (f a)) := by rw [← he]; exact opSTop _
  rw [opSSup _ hD, Opens.mem_iSup] at h0
  obtain ⟨f, hf⟩ := h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ((opS (⨅ a, S a (f a))).isOpen.preimage (lpCont X)) 0 hf
  obtain ⟨z, hz, hz0, hzb⟩ := exists_irrational_btwn (half_pos hδ)
  let a : C := ⟨z, hz⟩; let ρ : ℝ := min (((f a : ℝ) + 1)⁻¹) (δ / 2)
  have hρ : 0 < ρ := lt_min (by positivity) (half_pos hδ)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show z < z + ρ by linarith)
  have hqW : lp (X := X) q ∈ opS (⨅ a, S a (f a)) := hball <| by
    have hd : dist (q : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hz0.trans hq1)]
      have : ρ ≤ δ / 2 := min_le_right _ _; linarith
    simpa [Metric.mem_ball, ← Rat.dist_cast] using hd
  have hq : q ∉ out a (f a) := not_lt_of_ge <|
    ((by rw [abs_of_pos (sub_pos.mpr hq1)]; linarith : |(q : ℝ) - z| < ρ).le.trans (min_le_left _ _))
  have hle : (⨅ b, S b (f b)) ≤ kernelSubobject (𝟙 F ≫ pe (X := X) q) :=
    (iInf_le (fun b => S b (f b)) a).trans (poLe (𝟙 F) hq)
  have hk := (kerIff (𝟙 F ≫ pe (X := X) q) (lp (X := X) q)).1 (opSMono hle hqW)
  rw [Category.id_comp] at hk
  exact peNe (X := X) q hk

lemma openApprox (U : Opens ℝ) (hne : (U : Set ℝ).Nonempty) :
    ∃ (I : Type) (D : I → Opens ℝ), Nonempty I ∧ Directed (· ≤ ·) D ∧ (⨆ i, D i) = U ∧ ∀ i, D i ≠ U := by
  choose K hK hxK hKU using fun x : U => exists_compact_subset U.isOpen x.2
  let O (x : U) : Opens ℝ := ⟨interior (K x), isOpen_interior⟩
  let D (s : Finset U) : Opens ℝ := ⨆ x ∈ s, O x
  have hm : Monotone D := fun _ _ h => iSup_le fun x => iSup_le fun hx => le_iSup₂_of_le x (h hx) le_rfl
  refine ⟨Finset U, D, ⟨∅⟩, hm.directed_le,
    le_antisymm (iSup_le fun _ => iSup_le fun x => iSup_le fun _ => interior_subset.trans (hKU x)) fun x hx => by
      let y : U := ⟨x, hx⟩
      have hy : O y ≤ D {y} := le_iSup_of_le y (le_iSup_of_le (Finset.mem_singleton_self y) le_rfl)
      exact le_iSup D {y} (hy (hxK y)),
    fun s he => ?_⟩
  have hs : (⋃ y ∈ s, K y) = U := Subset.antisymm (iUnion₂_subset fun y _ => hKU y) <| by
    have hsub : (D s : Set ℝ) ⊆ ⋃ y ∈ s, K y := by
      simp only [D, O, Opens.coe_iSup]; exact iUnion₂_mono fun _ _ => interior_subset
    exact (congrArg (fun V : Opens ℝ => (V : Set ℝ)) he) ▸ hsub
  have hc : IsCompact (U : Set ℝ) := hs ▸ s.isCompact_biUnion fun y _ => hK y
  exact (isClopen_iff.mp ⟨hc.isClosed, U.isOpen⟩).elim hne.ne_empty fun h => noncompact_univ ℝ (h ▸ hc)

lemma rNotLFG : ¬ SheafLocallyFinitelyGenerated (TopCat.of ℝ) := by
  rintro ⟨J, G, hfg, hgen⟩
  let X := TopCat.of ℝ; let F := cl X
  have hF : 𝟙 F ≠ 0 := fun h => peNe (X := X) 0 <| by
    have h0 : pe (X := X) 0 = 0 := by rw [← Category.id_comp (pe (X := X) 0), h, zero_comp]
    rw [h0, Functor.map_zero]; rfl
  obtain ⟨j, g, hg⟩ := hgen (𝟙 F) hF
  rw [Category.comp_id] at hg
  let U : Opens ℝ := ⟨lp (X := X) ⁻¹' {z | ∃ v, (st z.base).map g v = z.germ},
    (imgOpen g.hom).preimage (lpCont X)⟩
  have hmem {x : X} {v : (st x).obj (G j)} (hv : (st x).map g v ≠ 0) : x ∈ U := by
    have := lgIso (X := X) x
    let a : ℚ := inv (lg (X := X) x) ((st x).map g v)
    have ha : lg (X := X) x a = (st x).map g v :=
      congrArg (fun m : (st x).obj F ⟶ (st x).obj F => m _) (IsIso.inv_hom_id (lg (X := X) x))
    have ha0 : a ≠ 0 := fun h0 => hv (by rw [← ha, h0, map_zero])
    refine ⟨a⁻¹ • v, ?_⟩
    change ((st x).map g).hom (a⁻¹ • v) = (lg (X := X) x).hom 1
    rw [map_smul, ← ha]; change a⁻¹ • (lg (X := X) x).hom a = (lg (X := X) x).hom 1
    rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ ha0]
  have hne : (U : Set ℝ).Nonempty := by
    by_contra h0; refine hg (map0 g fun x => ?_); ext v; by_contra hv; exact h0 ⟨x, hmem hv⟩
  obtain ⟨I, D, hI, hD, hDU, hDne⟩ := openApprox U hne
  let S (i : I) : Subobject (G j) := po g (D i)
  have htop : (⨆ i, S i) = ⊤ := top_unique <| subLe fun z _ => by
    by_cases hz : (st z.base).map g z.germ = 0
    · let i0 : I := Classical.choice hI
      have hle : kernelSubobject g ≤ S i0 := le_iInf fun x =>
        Subobject.le_of_comm (factorThruKernelSubobject (g ≫ pe x.1) (kernelSubobject g).arrow
          (by rw [← Category.assoc, kernelSubobject_arrow_comp, zero_comp]))
          (factorThruKernelSubobject_comp_arrow _ _ _)
      exact opSMono (hle.trans (le_iSup S i0)) ((kerIff g z).2 hz)
    · have hzm : z.base ∈ ⨆ i, D i := by rw [hDU]; exact hmem hz
      obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hzm
      exact opSMono (le_iSup S i) (memPo g (D i) hi)
  obtain ⟨i, hi⟩ := hfg j I S hI (fun a b => let ⟨k, ha, hb⟩ := hD a b; ⟨k, poMono g ha, poMono g hb⟩) htop
  have hUi : U ≤ D i := fun (x : X) ⟨v, hv⟩ => by
    by_contra hx
    have h0 : g ≫ pe (X := X) x = 0 := by
      apply (cancel_epi (⊤ : Subobject (G j)).arrow).1
      rw [← Subobject.ofLE_arrow (hi.ge.trans (poLe g hx)), Category.assoc,
        kernelSubobject_arrow_comp, comp_zero, comp_zero]
    let v' : (st x).obj (G j) := v
    have hv' : (st x).map g v' = lg (X := X) x 1 := hv
    exact peNe (X := X) x <| by
      rw [← hv', ← ConcreteCategory.comp_apply, ← Functor.map_comp, h0, Functor.map_zero]; rfl
  exact hDne i (le_antisymm (hDU ▸ le_iSup D i) hUi)

end
end M

theorem OMA.solution : type_of% @OMA.S_mo_403013.main :=
  ⟨⟨inferInstance, M.simpleSubq _, M.qFailAB6⟩,
   ⟨inferInstance, M.simpleSubq _, M.lcAB6 _, M.rNotLFG⟩⟩
