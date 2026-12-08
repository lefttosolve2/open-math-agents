import OMAStatements.S_mo_403013
open CategoryTheory CategoryTheory.Limits Filter Opposite Set TopCat.Presheaf TopologicalSpace OMA.S_mo_403013
open scoped Topology Classical
noncomputable section
variable {X : TopCat} {F G : Sheaves X}

def AB (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (J : Type) (I : J → Type) (U : ∀ j, I j → Opens X), (∀ j, Nonempty (I j)) →
    (∀ j, Directed (· ≤ ·) (U j)) → (⨅ j, ⨆ i, U j i) = ⨆ f : (j : J) → I j, ⨅ j, U j (f j)

theorem cn (X : Type) [TopologicalSpace X] [LocallyCompactSpace X] : AB X := by
  intro J I U hI hU
  refine le_antisymm (fun x hx => ?_) (iSup_le fun f => le_iInf fun j => (iInf_le _ j).trans (le_iSup (U j) (f j)))
  obtain ⟨K, hK, hxK, hKV⟩ := exists_compact_subset (⨅ j, ⨆ i, U j i : Opens X).isOpen hx
  choose f hf using fun j => (hI j).elim fun _ => hK.elim_directed_cover (fun i => (U j i : Set X)) (fun i => (U j i).isOpen) (by rw [← Opens.coe_iSup]; exact hKV.trans (iInf_le (fun j => ⨆ i, U j i) j)) (hU j)
  exact le_iSup (fun g : ∀ j, I j => ⨅ j, U j (g j)) f ((show (⟨interior K, isOpen_interior⟩ : Opens X) ≤ ⨅ j, U j (f j) from le_iInf fun j => interior_subset.trans (hf j)) hxK)

def out (a : {a : ℝ // Irrational a}) (r : {r : ℝ // 0 < r}) : Opens ℚ :=
  ⟨{q | r.1 < dist (q : ℝ) a.1}, isOpen_lt continuous_const (Rat.continuous_coe_real.dist continuous_const)⟩

theorem rF : ¬ AB ℚ := fun h => by
  have he := h _ (fun _ => {r : ℝ // 0 < r}) out (fun _ => ⟨⟨1, one_pos⟩⟩) fun a r s =>
    ⟨⟨min r.1 s.1, lt_min r.2 s.2⟩, fun q hq => (min_le_left r.1 s.1).trans_lt hq, fun q hq => (min_le_right r.1 s.1).trans_lt hq⟩
  have cov (a : {a : ℝ // Irrational a}) : (⨆ r, out a r) = ⊤ := top_unique fun q _ => by
    have : 0 < dist (q : ℝ) a.1 := dist_pos.2 fun h => a.2 ⟨q, h⟩
    exact Opens.mem_iSup.2 ⟨⟨_ / 2, half_pos this⟩, half_lt_self this⟩
  simp only [cov, iInf_top] at he
  have h0 : (0 : ℚ) ∈ (⊤ : Opens ℚ) := trivial
  rw [he, Opens.mem_iSup] at h0
  obtain ⟨f, hf⟩ := h0
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (⨅ a, out a (f a)).isOpen 0 hf
  obtain ⟨z, hz, hz0, hzb⟩ := exists_irrational_btwn (half_pos hδ)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right z (lt_min (f ⟨z, hz⟩).2 (half_pos hδ)))
  have m := min_le_left (f ⟨z, hz⟩).1 (δ / 2)
  have m' := min_le_right (f ⟨z, hz⟩).1 (δ / 2)
  have : q ∈ out ⟨z, hz⟩ (f ⟨z, hz⟩) := iInf_le (fun a => out a (f a)) ⟨z, hz⟩ (hb (by
    simp only [Metric.mem_ball, ← Rat.dist_cast, Real.dist_eq, Rat.cast_zero, sub_zero, abs_lt]
    constructor <;> linarith))
  change (f _).1 < dist (q : ℝ) z at this
  rw [Real.dist_eq, lt_abs] at this
  rcases this with h | h <;> linarith

abbrev Ln := ModuleCat.of ℚ ℚ
def sky (x : X) : Sheaves X := skyscraperSheaf x Ln
abbrev SE (x : X) := TopCat.Sheaf.forget (ModuleCat ℚ) X ⋙ stalkFunctor (ModuleCat ℚ) x

theorem lz : ¬ IsZero Ln := fun h => not_subsingleton ℚ (ModuleCat.isZero_iff_subsingleton.1 h)

theorem ss [T1Space X] (x : X) : Simple (sky x) := by
  have ce : (SE x).obj (sky x) ≅ Ln := skyscraperPresheafStalkOfSpecializes x Ln specializes_rfl
  have az {y} (h : x ≠ y) : IsZero ((SE y).obj (sky x)) :=
    (skyscraperPresheafStalkOfNotSpecializesIsTerminal x Ln fun hs => h (specializes_iff_eq.1 hs)).isZero
  refine ⟨fun {F} f => ⟨fun _ hz => lz ?_, fun hn => ?_⟩⟩
  · exact (((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).1 (.of_epi_eq_zero f hz)) x).of_iso ce.symm
  · refine (isIso_iff_stalkFunctor_map_iso f).2 fun y => ?_
    change IsIso ((SE y).map f)
    by_cases hy : x = y
    · subst hy
      have : Simple Ln := (simple_iff_isSimpleModule' Ln).2 inferInstance
      have := Simple.of_iso ce
      refine isIso_of_mono_of_nonzero fun hz => hn (((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).2 fun y => ?_).eq_of_src f 0)
      by_cases h : x = y
      · subst h; exact .of_mono_eq_zero _ hz
      · exact .of_mono ((SE y).map f) (az h)
    · exact isIso_of_source_target_iso_zero _ (IsZero.of_mono ((SE y).map f) (az hy)).isoZero (az hy).isoZero

theorem hss [T1Space X] : HasSimpleSubquotients X := fun F hF => by
  obtain ⟨x, hx⟩ : ∃ x, ¬ IsZero ((SE x).obj F) := by
    by_contra! h; exact hF ((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero F).2 h)
  have : Nontrivial ((SE x).obj F) := not_subsingleton_iff_nontrivial.1 fun h => hx (ModuleCat.isZero_iff_subsingleton.2 h)
  obtain ⟨v, hv⟩ := exists_ne (0 : (SE x).obj F)
  obtain ⟨ell, hell⟩ := Module.Projective.exists_dual_eq_one ℚ hv
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x
  let f : F ⟶ sky x := adj.homEquiv F Ln (ModuleCat.ofHom ell)
  have hf : f ≠ 0 := fun h => by
    have := (adj.homEquiv F Ln).injective (h.trans (adj.homAddEquiv_zero F Ln).symm)
    exact one_ne_zero (hell.symm.trans (congrArg (fun u : (SE x).obj F ⟶ Ln => u v) this))
  have := ss x
  exact ⟨⊤, sky x, (⊤ : Subobject F).arrow ≫ f, ss x, have := epi_of_nonzero_to_simple hf; inferInstance⟩

def chart (P : X.Presheaf (ModuleCat ℚ)) (U : Opens X) (s : P.obj (op U)) (x : U) : P.EtaleSpace := ⟨x.1, P.germ U x.1 x.2 s⟩

theorem cc (P : X.Presheaf (ModuleCat ℚ)) (U : Opens X) (s : P.obj (op U)) : Continuous (chart P U s) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨V, t, rfl⟩
  refine isOpen_iff_mem_nhds.2 fun x ⟨hxV, heq⟩ => ?_
  obtain ⟨W, hxW, iWU, iWV, hW⟩ := P.germ_eq x.1 x.2 hxV s t heq
  refine mem_of_superset ((W.isOpen.preimage continuous_subtype_val).mem_nhds hxW) fun y hy => ⟨iWV.le hy, ?_⟩
  change P.germ U y.1 y.2 s = P.germ V y.1 (iWV.le hy) t
  rw [← P.germ_res_apply iWU y.1 hy s, hW, P.germ_res_apply]

theorem elc (P : X.Presheaf (ModuleCat ℚ)) [LocallyCompactSpace X] : LocallyCompactSpace P.EtaleSpace := by
  refine ⟨fun ⟨b, w⟩ N hN => ?_⟩
  obtain ⟨U, hb, s, rfl⟩ := P.exists_germ_eq w
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨K, hK, hKN, hKc⟩ := local_compact_nhds ((cc P U s).continuousAt.preimage_mem_nhds (x := (⟨b, hb⟩ : U)) hN)
  refine ⟨chart P U s '' K, ?_, image_subset_iff.2 hKN, hKc.image (cc P U s)⟩
  have h1 := (EtaleSpace.continuous_base P).continuousAt.preimage_mem_nhds (x := chart P U s ⟨b, hb⟩) (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hK)
  refine mem_of_superset (inter_mem h1 (EtaleSpace.eventually_nhds (chart P U s ⟨b, hb⟩) hb s rfl)) ?_
  rintro ⟨b', w'⟩ ⟨⟨y, hy, rfl⟩, h, e⟩
  exact ⟨y, hy, congrArg (fun w => (⟨y.1, w⟩ : P.EtaleSpace)) e.symm⟩

theorem sio {P Q : X.Presheaf (ModuleCat ℚ)} (f : P ⟶ Q) :
    IsOpen {z : Q.EtaleSpace | ∃ v : P.stalk z.base, (stalkFunctor (ModuleCat ℚ) z.base).map f v = z.germ} := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨v, hv⟩ => ?_
  obtain ⟨U, hz, s, hs⟩ := P.exists_germ_eq v
  filter_upwards [z.eventually_nhds hz (f.app (op U) s) (by rw [← stalkFunctor_map_germ_apply, hs, hv])] with y ⟨hyU, hyg⟩
  exact ⟨P.germ U y.base hyU s, by rw [stalkFunctor_map_germ_apply, hyg]⟩

theorem smz (f : F ⟶ G) (h : ∀ x : X, (stalkFunctor (ModuleCat ℚ) x).map f.hom = 0) : f = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U s
  apply section_ext G U.unop
  intro x hx
  change G.presheaf.germ U.unop x hx (f.hom.app U s) = G.presheaf.germ U.unop x hx 0
  rw [← stalkFunctor_map_germ_apply U.unop x hx f.hom s, h x]
  change ((0 : F.presheaf.stalk x ⟶ G.presheaf.stalk x).hom) _ = _
  simp

def so (S : Subobject F) : Opens F.presheaf.EtaleSpace :=
  ⟨{z | ∃ v, (SE z.base).map S.arrow v = z.germ}, sio S.arrow.hom⟩

theorem som : Monotone (so (F := F)) := fun S T h z ⟨v, hv⟩ =>
  ⟨(SE z.base).map (Subobject.ofLE S T h) v, by rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, Subobject.ofLE_arrow, hv]⟩

def ea {V : ModuleCat ℚ} (v : V) : Ln ⟶ V := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v)

theorem ek {P M N : ModuleCat.{0} ℚ} (f : M ⟶ N) (m : P ⟶ M) (w : m ≫ f = 0) (h : IsLimit (KernelFork.ofι m w)) (v : M) (hv : f v = 0) :
    ∃ b : P, m b = v := by
  let c : KernelFork f := KernelFork.ofι (ea v) (ModuleCat.hom_ext (LinearMap.ext fun a => by simp [ea, hv]))
  exact ⟨(h.lift c : Ln ⟶ P) (1 : ℚ), (congrArg (fun m : Ln ⟶ M => m (1 : ℚ)) (h.fac c .zero : h.lift c ≫ m = ea v)).trans (LinearMap.toSpanSingleton_apply_one ℚ M v)⟩

theorem koi (f : F ⟶ G) (z : F.presheaf.EtaleSpace) : z ∈ so (kernelSubobject f) ↔ (SE z.base).map f z.germ = 0 :=
  ⟨fun ⟨v, hv⟩ => by
    rw [← hv, ← ConcreteCategory.comp_apply, ← Functor.map_comp, kernelSubobject_arrow_comp, Functor.map_zero]; rfl,
   fun h => by
    obtain ⟨v, hv⟩ := ek _ _ (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero]) (isLimitOfHasKernelOfPreservesLimit (SE z.base) f) z.germ h
    exact ⟨(SE z.base).map (kernelSubobjectIso f).inv v, by rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, kernelSubobject_arrow']; exact hv⟩⟩

theorem soi (B : Subobject F) (z : F.presheaf.EtaleSpace) : z ∈ so B ↔ (SE z.base).map (cokernel.π B.arrow) z.germ = 0 :=
  ⟨fun ⟨v, hv⟩ => by
    rw [← hv, ← ConcreteCategory.comp_apply, ← Functor.map_comp, cokernel.condition, Functor.map_zero]; rfl,
   fun h => ek ((SE z.base).map (cokernel.π B.arrow)) ((SE z.base).map B.arrow) (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero])
     (isLimitForkMapOfIsLimit' (SE z.base) (cokernel.condition _) (Abelian.monoIsKernelOfCokernel
       (CokernelCofork.ofπ (cokernel.π B.arrow) (cokernel.condition _)) (cokernelIsCokernel B.arrow))) z.germ h⟩

theorem sle {S T : Subobject F} (h : so S ≤ so T) : S ≤ T := by
  have hc : S.arrow ≫ cokernel.π T.arrow = 0 := smz _ fun x => by
    change (SE x).map (S.arrow ≫ cokernel.π T.arrow) = 0
    ext v
    rw [Functor.map_comp, ConcreteCategory.comp_apply]
    exact (soi T ⟨x, _⟩).1 (h ⟨v, rfl⟩)
  exact Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow hc) (Abelian.monoLift_comp T.arrow S.arrow hc)

theorem sods {I : Type} [Nonempty I] (S : I → Subobject F) (hS : Directed (· ≤ ·) S) :
    so (⨆ i, S i) = ⨆ i, so (S i) := by
  refine le_antisymm (fun z hz => ?_) (iSup_le fun i => som (le_iSup S i))
  let L := SE z.base
  let f : (∐ fun i => (S i : Sheaves X)) ⟶ F := Sigma.desc fun i => (S i).arrow
  have hI : imageSubobject f = ⨆ i, S i := le_antisymm
    (imageSubobject_le _ (Sigma.desc fun i => Subobject.ofLE _ _ (le_iSup S i)) (Sigma.hom_ext _ _ fun i => by simp [f]))
    (iSup_le fun i => Subobject.le_of_comm (Sigma.ι (fun i => (S i : Sheaves X)) i ≫ factorThruImageSubobject _) (by rw [Category.assoc, imageSubobject_arrow_comp]; simp [f]))
  let R : Submodule ℚ (L.obj F) := ⨆ i, LinearMap.range (L.map (S i).arrow).hom
  let q : L.obj F ⟶ ModuleCat.of ℚ (L.obj F ⧸ R) := ModuleCat.ofHom R.mkQ
  have hq : L.map f ≫ q = 0 := (isColimitOfPreserves L (coproductIsCoproduct _)).hom_ext fun ⟨i⟩ => by
    change L.map (Sigma.ι (fun i => (S i : Sheaves X)) i) ≫ L.map f ≫ q = _ ≫ 0
    rw [← Category.assoc, ← L.map_comp]
    simp only [f, Sigma.ι_desc, comp_zero]
    ext v
    exact (Submodule.Quotient.mk_eq_zero R).2 (le_iSup (fun i => LinearMap.range (L.map (S i).arrow).hom) i ⟨v, rfl⟩)
  rw [← hI] at hz
  obtain ⟨v, hv⟩ := hz
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (L.map (factorThruImageSubobject f))).1 (Functor.map_epi L _) v
  have he : L.map f w = z.germ := by
    rw [← imageSubobject_arrow_comp f, L.map_comp, ConcreteCategory.comp_apply, hw]; exact hv
  have rm {S T : Subobject F} (h : S ≤ T) : LinearMap.range (L.map S.arrow).hom ≤ LinearMap.range (L.map T.arrow).hom := by
    rw [← Subobject.ofLE_arrow h, L.map_comp, ModuleCat.hom_comp]; exact LinearMap.range_comp_le_range _ _
  have hzR : z.germ ∈ R := (Submodule.Quotient.mk_eq_zero R).1 (by
    have := congrArg (fun m : L.obj (∐ fun i => (S i : Sheaves X)) ⟶ _ => m w) hq
    rw [ConcreteCategory.comp_apply, he] at this; exact this)
  obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed _ fun i j => let ⟨k, hik, hjk⟩ := hS i j; ⟨k, rm hik, rm hjk⟩).1 hzR
  exact le_iSup (fun i => so (S i)) i hi

abbrev SV (U : Opens X) := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) ⋙ (evaluation (Opens X)ᵒᵖ (ModuleCat.{0} ℚ)).obj (op U)

theorem kpa {J : Type} (S : J → Subobject F) : kernelSubobject (Pi.lift fun j => cokernel.π (S j).arrow) = ⨅ j, S j := by
  refine le_antisymm (le_iInf fun j => ?_) (le_kernelSubobject _ _ (Pi.hom_ext _ _ fun j => ?_))
  · have h : (kernelSubobject (Pi.lift fun j => cokernel.π (S j).arrow)).arrow ≫ cokernel.π (S j).arrow = 0 := by
      rw [← Pi.lift_π (fun j => cokernel.π (S j).arrow) j, ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
    exact Subobject.le_of_comm (Abelian.monoLift _ _ h) (Abelian.monoLift_comp _ _ h)
  · rw [Category.assoc, Pi.lift_π, zero_comp, ← Subobject.ofLE_arrow (iInf_le S j), Category.assoc, cokernel.condition, comp_zero]

theorem pzs {J : Type} {T : J → Sheaves X} (e : ∀ j, F ⟶ T j) (U : Opens X) (s : (SV U).obj F)
    (h : ∀ j, (SV U).map (e j) s = 0) : (SV U).map (Pi.lift e) s = 0 := by
  let L : Sheaves X ⥤ ModuleCat.{0} ℚ := SV U
  have : PreservesLimits L := (inferInstance : PreservesLimits (SV U))
  have : PreservesLimitsOfShape (Discrete J) L := PreservesLimitsOfSize.preservesLimitsOfShape
  have : PreservesLimit (Discrete.functor T) L := PreservesLimitsOfShape.preservesLimit
  refine Concrete.isLimit_ext _ (isLimitOfPreserves L (productIsProduct T)) _ _ fun ⟨j⟩ => ?_
  change L.map (Pi.π T j) (L.map (Pi.lift e) s) = L.map (Pi.π T j) 0
  rw [map_zero, ← ConcreteCategory.comp_apply, ← L.map_comp, Pi.lift_π]; exact h j

theorem zg {J : Type} {T : J → Sheaves X} (e : ∀ j, F ⟶ T j) (U : Opens X) (s : (SV U).obj F)
    (h : ∀ j, (SV U).map (e j) s = 0) (x : X) (hx : x ∈ U) :
    (SE x).map (Pi.lift e) (F.presheaf.germ U x hx s) = 0 := by
  change (stalkFunctor (ModuleCat ℚ) x).map (Pi.lift e).hom (F.presheaf.germ U x hx s) = 0
  rw [stalkFunctor_map_germ_apply]
  exact (congrArg (fun u => (∏ᶜ T).presheaf.germ U x hx u) (pzs e U s h)).trans (map_zero _)

theorem szs (f : F ⟶ G) (U : Opens X) (s : F.presheaf.obj (op U))
    (h : ∀ x (hx : x ∈ U), (SE x).map f (F.presheaf.germ U x hx s) = 0) : (SV U).map f s = 0 :=
  section_ext G U _ _ fun x hx => (stalkFunctor_map_germ_apply U x hx f.hom s).symm.trans ((h x hx).trans (map_zero (G.presheaf.germ U x hx).hom).symm)

theorem soinf {J : Type} (S : J → Subobject F) : so (⨅ j, S j) = ⨅ j, so (S j) := by
  refine le_antisymm (le_iInf fun j => som (iInf_le S j)) ?_
  rintro ⟨b, w⟩ hz
  obtain ⟨U, hb, s, rfl⟩ := F.presheaf.exists_germ_eq w
  let W := ⨅ j, so (S j)
  let V : Opens X := ⟨Subtype.val '' (chart F.presheaf U s ⁻¹' (W : Set F.presheaf.EtaleSpace)),
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ (W.isOpen.preimage (cc _ U s))⟩
  have hVU : V ≤ U := by rintro x ⟨y, _, rfl⟩; exact y.2
  have hzV : b ∈ V := ⟨⟨b, hb⟩, hz, rfl⟩
  have hg (x : X) (hx : x ∈ V) : (⟨x, F.presheaf.germ V x hx (F.presheaf.map (homOfLE hVU).op s)⟩ : F.presheaf.EtaleSpace) ∈ W := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [F.presheaf.germ_res_apply (homOfLE hVU) y.1 ⟨y, hy, rfl⟩ s]; exact hy
  rw [← kpa S, koi, ← F.presheaf.germ_res_apply (homOfLE hVU) b hzV s]
  exact zg (fun j => cokernel.π (S j).arrow) V _ (fun j => szs _ V _ fun x hx => (soi (S j) ⟨x, _⟩).1 (iInf_le (fun j => so (S j)) j (hg x hx))) b hzV

theorem lcs (X : TopCat) [LocallyCompactSpace X] : SheafAB6 X := fun F J I S hI hS => by
  have := elc F.presheaf
  have := hI
  have : Nonempty ((j : J) → I j) := ⟨fun j => (hI j).some⟩
  have hD : Directed (· ≤ ·) (fun f : (j : J) → I j => ⨅ j, S j (f j)) := fun f g => by
    choose k hf hg using fun j => hS j (f j) (g j)
    exact ⟨k, le_iInf fun j => (iInf_le _ j).trans (hf j), le_iInf fun j => (iInf_le _ j).trans (hg j)⟩
  have hh : so (⨅ j, ⨆ i, S j i) = so (⨆ f : (j : J) → I j, ⨅ j, S j (f j)) :=
    (soinf _).trans ((iInf_congr fun j => sods (S j) (hS j)).trans
      ((cn F.presheaf.EtaleSpace J I (fun j i => so (S j i)) hI fun j => Directed.mono_comp _ som (hS j)).trans
        ((iSup_congr fun f => (soinf _).symm).trans (sods _ hD).symm)))
  exact (sle hh.le).antisymm (sle hh.ge)

abbrev lq (X : TopCat) : X.Presheaf (ModuleCat ℚ) := (Functor.const (Opens X)ᵒᵖ).obj Ln
abbrev cL (X : TopCat) : Sheaves X := (constantSheaf (Opens.grothendieckTopology X) (ModuleCat ℚ)).obj Ln
abbrev lu (X : TopCat) : lq X ⟶ (cL X).presheaf := toSheafify (Opens.grothendieckTopology X) (lq X)

def lg (x : X) : Ln ⟶ (SE x).obj (cL X) := (lq X).Γgerm x ≫ (stalkFunctor (ModuleCat ℚ) x).map (lu X)

theorem lgi (x : X) : IsIso (lg x) := by
  let D := (OpenNhds.inclusion x).op ⋙ lq X
  let e := (colimit.isColimit D).coconePointUniqueUpToIso (isColimitConstCocone _ Ln : IsColimit (constCocone (OpenNhds x)ᵒᵖ Ln : Cocone D))
  have h : (lq X).Γgerm x ≫ e.hom = 𝟙 Ln := (colimit.isColimit D).comp_coconePointUniqueUpToIso_hom _ (op ⟨⊤, trivial⟩)
  have : (lq X).Γgerm x = e.inv := (cancel_mono e.hom).1 (h.trans e.inv_hom_id.symm)
  have : IsIso ((lq X).Γgerm x) := by rw [this]; exact e.isIso_inv
  exact IsIso.comp_isIso' this (stalkFunctor_map_unit_toSheafify_isIso x _ _)

def ls (U : Opens X) : (cL X).presheaf.obj (op U) := (lu X).app (op U) (1 : ℚ)

theorem lsg (U : Opens X) (x : X) (hx : x ∈ U) : (cL X).presheaf.germ U x hx (ls U) = lg x 1 :=
  (stalkFunctor_map_germ_apply U x hx (lu X) (1 : ℚ)).symm.trans
    (congrArg (fun v => (stalkFunctor (ModuleCat ℚ) x).map (lu X) v)
      ((lq X).germ_res_apply (homOfLE (le_top : U ≤ ⊤)) x hx (1 : ℚ)))

def lpt (x : X) : (cL X).presheaf.EtaleSpace := ⟨x, lg x 1⟩

def lsup (A : Subobject (cL X)) : Opens X :=
  ⟨lpt ⁻¹' (so A : Set (cL X).presheaf.EtaleSpace), (so A).isOpen.preimage (by
    have h := (cc (cL X).presheaf ⊤ (ls ⊤)).comp (continuous_id.subtype_mk fun x : X => (trivial : x ∈ (⊤ : Opens X)))
    convert h using 1
    funext x
    exact congrArg (fun g => (⟨x, g⟩ : (cL X).presheaf.EtaleSpace)) (lsg ⊤ x trivial).symm)⟩

def pe (x : X) : cL X ⟶ sky x := by
  have := lgi x
  exact (stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x).homEquiv (cL X) Ln (inv (lg x))

theorem pen (x : X) : (SE x).map (pe x) (lg x 1) ≠ 0 := fun hz => by
  have := lgi x
  let adj := stalkSkyscraperSheafAdjunction (C := ModuleCat ℚ) x
  have h : (SE x).map (pe x) ≫ adj.counit.app Ln = inv (lg x) := (adj.homEquiv (cL X) Ln).symm_apply_apply (inv (lg x))
  have h1 : inv (lg x) (lg x 1) = 1 := congrArg (fun m : Ln ⟶ Ln => m (1 : ℚ)) (IsIso.hom_inv_id (lg x))
  have hw := congrArg (fun m : (SE x).obj (cL X) ⟶ Ln => m (lg x 1)) h
  change adj.counit.app Ln ((SE x).map (pe x) (lg x 1)) = _ at hw
  change (SE x).map (pe x) (lg x 1) = 0 at hz
  rw [hz, h1] at hw
  have h0 : (0 : ℚ) = 1 := (map_zero (adj.counit.app Ln).hom).symm.trans hw
  exact zero_ne_one h0

theorem lsl {A B : Subobject (cL X)} (h : lsup A ≤ lsup B) : A ≤ B := sle fun ⟨x, g⟩ hz => by
  have := lgi x
  obtain ⟨a, rfl⟩ : ∃ a : ℚ, (lg x).hom a = g := (ConcreteCategory.bijective_of_isIso (lg x)).2 g
  obtain ⟨v, hv⟩ : ∃ v, ((SE x).map A.arrow).hom v = (lg x).hom a := hz
  have e (c : ℚ) : (lg x).hom c = c • (lg x).hom 1 := by simpa using map_smul (lg x).hom c 1
  show ∃ w, ((SE x).map B.arrow).hom w = (lg x).hom a
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero, map_zero]⟩
  · obtain ⟨w, hw⟩ : ∃ w, ((SE x).map B.arrow).hom w = (lg x).hom 1 := h (show x ∈ lsup A from ⟨a⁻¹ • v, by
      show ((SE x).map A.arrow).hom (a⁻¹ • v) = (lg x).hom 1
      rw [map_smul, hv, e a, smul_smul, inv_mul_cancel₀ ha, one_smul]⟩)
    exact ⟨a • w, by rw [map_smul, hw, e a]⟩

def os (U : Opens X) : Subobject (cL X) := kernelSubobject (Pi.lift fun x : {x : X // x ∉ U} => pe x.1)

theorem oss (U : Opens X) : lsup (os U) = U := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · by_contra hn
    have := (koi _ ⟨x, lg x 1⟩).1 hx
    refine pen x ?_
    rw [show pe x = Pi.lift (fun x : {x : X // x ∉ U} => pe x.1) ≫ Pi.π _ ⟨x, hn⟩ by simp, Functor.map_comp, ConcreteCategory.comp_apply]
    change (SE x).map (Pi.π _ ⟨x, hn⟩) ((SE x).map (Pi.lift fun x : {x : X // x ∉ U} => pe x.1) (lg x 1)) = 0
    rw [this, map_zero]
  · refine (koi _ ⟨x, lg x 1⟩).2 ?_
    rw [← lsg U x hx]
    refine zg (fun y : {y : X // y ∉ U} => pe y.1) U _ (fun y => ?_) x hx
    have : IsZero ((SV U).obj (sky y.1)) := by
      change IsZero ((skyscraperPresheaf y.1 Ln).obj (op U))
      rw [skyscraperPresheaf_obj, if_neg y.2]
      exact terminalIsTerminal.isZero
    exact (ModuleCat.isZero_iff_subsingleton.1 this).elim _ _

def lso (X : TopCat) : Subobject (cL X) ≃o Opens X where
  toEquiv := ⟨lsup, os, fun _ => le_antisymm (lsl (oss _).le) (lsl (oss _).symm.le), oss⟩
  map_rel_iff' := ⟨lsl, fun h _ hx => som h hx⟩

theorem rsf : ¬ SheafAB6 (TopCat.of ℚ) := fun h => rF fun J I U hI hU => by
  let e := lso (TopCat.of ℚ)
  simpa only [OrderIso.map_iInf, OrderIso.map_iSup, OrderIso.apply_symm_apply] using
    congrArg e (h _ J I (fun j i => e.symm (U j i)) hI fun j => Directed.mono_comp (· ≤ ·) e.symm.monotone (hU j))

theorem oa (U : Opens ℝ) (hne : (U : Set ℝ).Nonempty) :
    ∃ (I : Type) (D : I → Opens ℝ), Nonempty I ∧ Directed (· ≤ ·) D ∧ (⨆ i, D i) = U ∧ ∀ i, D i ≠ U :=
  ⟨{K : Set ℝ // IsCompact K ∧ K ⊆ U}, fun K => ⟨interior K.1, isOpen_interior⟩,
    ⟨⟨∅, isCompact_empty, empty_subset _⟩⟩,
    fun K L => ⟨⟨K.1 ∪ L.1, K.2.1.union L.2.1, union_subset K.2.2 L.2.2⟩, interior_mono subset_union_left, interior_mono subset_union_right⟩,
    le_antisymm (iSup_le fun K => interior_subset.trans K.2.2) fun x hx => by
      obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset U.isOpen hx
      exact Opens.mem_iSup.2 ⟨⟨K, hK, hKU⟩, hxK⟩,
    fun K h => by
      have e : K.1 = U := K.2.2.antisymm ((congrArg (fun V : Opens ℝ => (V : Set ℝ)) h).symm.subset.trans interior_subset)
      rcases isClopen_iff.1 (⟨e ▸ K.2.1.isClosed, U.isOpen⟩ : IsClopen (U : Set ℝ)) with h | h
      · exact hne.ne_empty h
      · exact noncompact_univ ℝ (h ▸ e ▸ K.2.1)⟩

theorem rshf : ∃ F : Sheaves (TopCat.of ℝ), ¬ IsZero F ∧
    ∀ G : Sheaves (TopCat.of ℝ), SheafFinitelyGenerated G → ∀ g : G ⟶ F, g = 0 := by
  refine ⟨cL _, fun h => ?_, fun G hG g => ?_⟩
  · have := lgi (0 : TopCat.of ℝ)
    exact lz (((TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).1 h 0).of_iso (asIso (lg (0 : TopCat.of ℝ))))
  by_contra hg
  let e := lso (TopCat.of ℝ)
  let B := imageSubobject g
  have hU : (e B : Set ℝ).Nonempty := by
    by_contra h0
    have hB : B = ⊥ := e.injective (Opens.ext (not_nonempty_iff_eq_empty.1 h0) |>.trans (OrderIso.map_bot e).symm)
    have hA (T : Subobject (cL (TopCat.of ℝ))) (hT : T = ⊥) : T.arrow = 0 := by subst hT; exact Subobject.bot_arrow
    have h := imageSubobject_arrow_comp g
    rw [hA B hB, comp_zero] at h
    exact hg h.symm
  obtain ⟨I, D, hI, hD, hDU, hne⟩ := oa _ hU
  let A : I → Subobject (cL (TopCat.of ℝ)) := fun i => e.symm (D i)
  have hA : Directed (· ≤ ·) A := Directed.mono_comp _ e.symm.monotone hD
  have hAB : (⨆ i, A i) = B := e.injective (by simpa only [A, OrderIso.map_iSup, OrderIso.apply_symm_apply] using hDU)
  let p (i : I) := g ≫ cokernel.π (A i).arrow
  let K (i : I) : Subobject G := kernelSubobject (p i)
  have hc (z : G.presheaf.EtaleSpace) (i : I) : (SE z.base).map (p i) z.germ = (SE z.base).map (cokernel.π (A i).arrow) ((SE z.base).map g z.germ) := by
    simp only [p, Functor.map_comp]; rfl
  have hm (i j : I) (h : A i ≤ A j) : K i ≤ K j := sle fun z hz => by
    refine (koi (p j) z).2 ((hc z j).trans ((soi (A j) ⟨z.base, (SE z.base).map g z.germ⟩).1 (som h ((soi (A i) _).2 (by
      exact (hc z i).symm.trans ((koi (p i) z).1 hz))))))
  have hK : Directed (· ≤ ·) K := fun i j => by
    obtain ⟨k, hi, hj⟩ := hA i j
    exact ⟨k, hm i k hi, hm j k hj⟩
  have htop : (⨆ i, K i) = ⊤ := top_unique (sle fun z _ => by
    have hy : (⟨z.base, (SE z.base).map g z.germ⟩ : (cL (TopCat.of ℝ)).presheaf.EtaleSpace) ∈ so B :=
      ⟨(SE z.base).map (factorThruImageSubobject g) z.germ, congrArg (fun m : (SE z.base).obj G ⟶ _ => m z.germ)
        (show (SE z.base).map (factorThruImageSubobject g) ≫ (SE z.base).map B.arrow = (SE z.base).map g by
          rw [← Functor.map_comp, imageSubobject_arrow_comp])⟩
    have := hI
    rw [← hAB, sods A hA, Opens.mem_iSup] at hy
    obtain ⟨i, hi⟩ := hy
    exact som (le_iSup K i) ((koi (p i) z).2 ((hc z i).trans ((soi (A i) _).1 hi))))
  obtain ⟨i, hi⟩ := hG I K hI hK htop
  have hz : p i = 0 := by
    have hc := kernelSubobject_arrow_comp (p i)
    change (K i).arrow ≫ p i = 0 at hc
    apply (cancel_epi (⊤ : Subobject G).arrow).1
    rw [← Subobject.ofLE_arrow hi.ge, Category.assoc, hc, comp_zero]
    simp
  have hle : B ≤ A i := imageSubobject_le g (Abelian.monoLift (A i).arrow g hz) (by simp)
  exact hne i ((le_iSup D i).trans_eq hDU |>.antisymm (by simpa only [A, OrderIso.apply_symm_apply] using e.monotone hle))

theorem rnl : ¬ SheafLocallyFinitelyGenerated (TopCat.of ℝ) := by
  rintro ⟨I, G, hfg, hg⟩
  obtain ⟨F, hF, hv⟩ := rshf
  obtain ⟨i, a, ha⟩ := hg (𝟙 F) fun h => hF ((IsZero.iff_id_eq_zero F).2 h)
  exact ha (by rw [hv _ (hfg i) a, zero_comp])

theorem OMA.solution : type_of% @OMA.S_mo_403013.main :=
  ⟨⟨inferInstance, hss, rsf⟩, inferInstance, hss, lcs _, rnl⟩
