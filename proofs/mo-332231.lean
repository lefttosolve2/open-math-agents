import OMAStatements.S_mo_332231
import Mathlib

namespace OMA.P_mo_332231

open CategoryTheory TopologicalSpace

section OrderIsoToHomeomorph

private def coatom {X : Type} [TopologicalSpace X] [T1Space X] (x : X) : Opens X :=
  ⟨{x}ᶜ, isClosed_singleton.isOpen_compl⟩

private lemma le_coatom_iff {X : Type} [TopologicalSpace X] [T1Space X]
    {U : Opens X} {x : X} : U ≤ coatom x ↔ x ∉ U := by
  change (U : Set X) ⊆ {x}ᶜ ↔ x ∉ (U : Set X)
  exact Set.subset_compl_singleton_iff

private lemma coatom_inj {X : Type} [TopologicalSpace X] [T1Space X]
    {x₁ x₂ : X} (h : coatom x₁ = coatom x₂) : x₁ = x₂ := by
  by_contra hne
  have hmem : x₁ ∈ coatom x₂ := hne
  rw [← h] at hmem
  exact hmem rfl

private lemma isCoatom_coatom {X : Type} [TopologicalSpace X] [T1Space X] (x : X) :
    IsCoatom (coatom x) := by
  refine ⟨?_, ?_⟩
  · intro htop
    have hx : x ∈ (⊤ : Opens X) := Set.mem_univ x
    rw [← htop] at hx
    exact hx rfl
  · intro U hlt
    ext y
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    by_cases hy : y = x
    · subst hy
      by_contra hxU
      have hle : U ≤ coatom y := le_coatom_iff.mpr hxU
      exact not_lt_of_ge hle hlt
    · have hmem : y ∈ coatom x := hy
      exact hlt.le hmem

private lemma eq_coatom_of_isCoatom {X : Type} [TopologicalSpace X] [T1Space X]
    {U : Opens X} (hU : IsCoatom U) : ∃ x : X, U = coatom x := by
  have hx : ∃ x : X, x ∉ U := by
    by_contra h
    push Not at h
    apply hU.1
    ext x
    simp only [Opens.coe_top, Set.mem_univ, iff_true]
    exact h x
  rcases hx with ⟨x, hxU⟩
  refine ⟨x, ?_⟩
  have hle : U ≤ coatom x := le_coatom_iff.mpr hxU
  by_contra hne
  have hlt : U < coatom x := lt_of_le_of_ne hle hne
  exact (isCoatom_coatom x).1 (hU.2 (coatom x) hlt)

private lemma homeomorph_of_opens_orderIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] (e : Opens X ≃o Opens Y) : Nonempty (X ≃ₜ Y) := by
  have he_coatom : ∀ x : X, ∃ y : Y, e (coatom x) = coatom y := by
    intro x
    have hcx : IsCoatom (e (coatom x)) := by
      have h1 : e (coatom x) ≠ ⊤ := by
        intro htop
        apply (isCoatom_coatom x).1
        apply e.injective
        rw [htop, e.map_top]
      refine ⟨h1, fun V hlt => ?_⟩
      have hlt' : coatom x < e.symm V := by
        calc coatom x = e.symm (e (coatom x)) := (e.symm_apply_apply _).symm
          _ < e.symm V := e.symm.strictMono hlt
      have htop' : e.symm V = ⊤ := (isCoatom_coatom x).2 (e.symm V) hlt'
      calc V = e (e.symm V) := (e.apply_symm_apply V).symm
        _ = e ⊤ := by rw [htop']
        _ = ⊤ := e.map_top
    exact eq_coatom_of_isCoatom hcx
  have he_symm_coatom : ∀ y : Y, ∃ x : X, e.symm (coatom y) = coatom x := by
    intro y
    have hcy : IsCoatom (e.symm (coatom y)) := by
      have h1 : e.symm (coatom y) ≠ ⊤ := by
        intro htop
        apply (isCoatom_coatom y).1
        apply e.symm.injective
        rw [htop, e.symm.map_top]
      refine ⟨h1, fun U hlt => ?_⟩
      have hlt' : coatom y < e U := by
        calc coatom y = e (e.symm (coatom y)) := (e.apply_symm_apply _).symm
          _ < e U := e.strictMono hlt
      have htop' : e U = ⊤ := (isCoatom_coatom y).2 (e U) hlt'
      calc U = e.symm (e U) := (e.symm_apply_apply U).symm
        _ = e.symm ⊤ := by rw [htop']
        _ = ⊤ := e.symm.map_top
    exact eq_coatom_of_isCoatom hcy
  let f : X → Y := fun x => Classical.choose (he_coatom x)
  let g : Y → X := fun y => Classical.choose (he_symm_coatom y)
  have hf_spec : ∀ x : X, e (coatom x) = coatom (f x) := fun x => Classical.choose_spec (he_coatom x)
  have hg_spec : ∀ y : Y, e.symm (coatom y) = coatom (g y) := fun y => Classical.choose_spec (he_symm_coatom y)
  have hgf : ∀ x : X, g (f x) = x := by
    intro x
    apply coatom_inj
    rw [← hg_spec (f x), ← hf_spec x, e.symm_apply_apply]
  have hfg : ∀ y : Y, f (g y) = y := by
    intro y
    apply coatom_inj
    rw [← hf_spec (g y), ← hg_spec y, e.apply_symm_apply]
  have hf_pre : ∀ V : Opens Y, f ⁻¹' (V : Set Y) = ((e.symm V : Opens X) : Set X) := by
    intro V
    ext x
    simp only [Set.mem_preimage, SetLike.mem_coe]
    calc f x ∈ V ↔ ¬ (V ≤ coatom (f x)) := by rw [le_coatom_iff, not_not]
      _ ↔ ¬ (V ≤ e (coatom x)) := by rw [← hf_spec x]
      _ ↔ ¬ (e.symm V ≤ coatom x) := by rw [← e.symm_apply_le]
      _ ↔ x ∈ e.symm V := by rw [le_coatom_iff, not_not]
  have hg_pre : ∀ U : Opens X, g ⁻¹' (U : Set X) = ((e U : Opens Y) : Set Y) := by
    intro U
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe]
    calc g y ∈ U ↔ ¬ (U ≤ coatom (g y)) := by rw [le_coatom_iff, not_not]
      _ ↔ ¬ (U ≤ e.symm (coatom y)) := by rw [← hg_spec y]
      _ ↔ ¬ (e U ≤ coatom y) := by rw [← e.le_symm_apply]
      _ ↔ y ∈ e U := by rw [le_coatom_iff, not_not]
  refine ⟨⟨⟨f, g, hgf, hfg⟩, ?_, ?_⟩⟩
  · rw [continuous_def]
    intro s hs
    rw [show f ⁻¹' s = f ⁻¹' ((⟨s, hs⟩ : Opens Y) : Set Y) from rfl, hf_pre]
    exact (e.symm ⟨s, hs⟩).isOpen
  · rw [continuous_def]
    intro t ht
    rw [show g ⁻¹' t = g ⁻¹' ((⟨t, ht⟩ : Opens X) : Set X) from rfl, hg_pre]
    exact (e ⟨t, ht⟩).isOpen

end OrderIsoToHomeomorph

section SiteEquivalence

private noncomputable def opensOrderIsoOfCatEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Opens X ≌ Opens Y) : Opens X ≃o Opens Y where
  toFun := e.functor.obj
  invFun := e.inverse.obj
  left_inv U := by
    have iso := e.unitIso.app U
    exact le_antisymm (leOfHom iso.inv) (leOfHom iso.hom)
  right_inv V := by
    have iso := e.counitIso.app V
    exact le_antisymm (leOfHom iso.hom) (leOfHom iso.inv)
  map_rel_iff' {U₁ U₂} := by
    constructor
    · intro h
      have h1 : e.inverse.obj (e.functor.obj U₁) ≤ e.inverse.obj (e.functor.obj U₂) :=
        leOfHom (e.inverse.map (homOfLE h))
      have u1 := leOfHom (e.unitIso.app U₁).hom
      have u2 := leOfHom (e.unitIso.app U₂).inv
      exact u1.trans (h1.trans u2)
    · intro h
      exact leOfHom (e.functor.map (homOfLE h))

private lemma isContinuous_opensMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : TopCat.of X ⟶ TopCat.of Y) :
    (Opens.map f).IsContinuous (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X) :=
  Functor.IsContinuous.mk fun G =>
    (isSheaf_iff_isSheaf_of_type _ _).mp (TopCat.Sheaf.pushforward_sheaf_of_sheaf f G.property)

private noncomputable def siteEquivOfHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) : OMA.S_mo_332231.SiteEquiv X Y :=
  let f : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom ⟨h.symm, h.symm.continuous⟩
  let g : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨h, h.continuous⟩
  { equiv :=
      { functor := Opens.map f
        inverse := Opens.map g
        unitIso := NatIso.ofComponents (fun U => eqToIso (by
          rcases U with ⟨U, hU⟩
          ext x
          simp only [Functor.id_obj, Functor.comp_obj, SetLike.mem_coe]
          change x ∈ U ↔ h.symm (h x) ∈ U
          simp)) (fun _ => rfl)
        counitIso := NatIso.ofComponents (fun V => eqToIso (by
          rcases V with ⟨V, hV⟩
          ext y
          simp only [Functor.comp_obj, Functor.id_obj, SetLike.mem_coe]
          change h (h.symm y) ∈ V ↔ y ∈ V
          simp)) (fun _ => rfl)
        functor_unitIso_comp := fun _ => rfl }
    functor_continuous := isContinuous_opensMap f
    inverse_continuous := isContinuous_opensMap g }

end SiteEquivalence

section ToposEquivalence

private noncomputable def subterminalSheaf {X : Type} [TopologicalSpace X] (U : Opens X) :
    OMA.S_mo_332231.Topos X where
  obj :=
    { obj := fun V => PLift (V.unop ≤ U)
      map := fun f => TypeCat.ofHom (fun h => PLift.up (le_trans (leOfHom f.unop) h.down))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro V S hS x _hx
    have hVU : V ≤ U := by
      intro z hz
      obtain ⟨W, f, hSf, hzW⟩ := (Opens.mem_grothendieckTopology X).mp hS z hz
      exact (x f hSf).down hzW
    refine ⟨PLift.up hVU, fun W f hSf => Subsingleton.elim _ _, fun t _ => Subsingleton.elim _ _⟩

private instance subterminalSheaf_sections_subsingleton {X : Type} [TopologicalSpace X]
    (U : Opens X) (V : (Opens X)ᵒᵖ) :
    Subsingleton ((subterminalSheaf U).obj.obj V) :=
  inferInstanceAs (Subsingleton (PLift (V.unop ≤ U)))

private def IsSubterminal {X : Type} [TopologicalSpace X] (F : OMA.S_mo_332231.Topos X) : Prop :=
  ∀ G : OMA.S_mo_332231.Topos X, Subsingleton (G ⟶ F)

private lemma subterminalSheaf_isSubterminal {X : Type} [TopologicalSpace X] (U : Opens X) :
    IsSubterminal (subterminalSheaf U) := by
  intro G
  refine ⟨fun α β => ?_⟩
  apply Sheaf.hom_ext
  ext V g
  exact Subsingleton.elim _ _

private lemma op_hom_subsingleton {X : Type} [TopologicalSpace X]
    {W₁ W₂ : (Opens X)ᵒᵖ} (a b : W₁ ⟶ W₂) : a = b := by
  rw [← Quiver.Hom.op_unop a, ← Quiver.Hom.op_unop b]
  exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)

private lemma subterminal_subsingleton_sections {X : Type} [TopologicalSpace X]
    {F : OMA.S_mo_332231.Topos X} (hF : IsSubterminal F) (V : Opens X) :
    Subsingleton (F.obj.obj (Opposite.op V)) := by
  refine ⟨fun a b => ?_⟩
  let mkHom : F.obj.obj (Opposite.op V) → (subterminalSheaf V ⟶ F) := fun s =>
    ⟨{ app := fun W => TypeCat.ofHom (fun (h : PLift (W.unop ≤ V)) => F.obj.map (homOfLE h.down).op s)
       naturality := fun W₁ W₂ f => by
         ext h
         change F.obj.map (homOfLE _).op s = (F.obj.map (homOfLE _).op ≫ F.obj.map f) s
         rw [← Functor.map_comp]
         exact congrArg (fun g => (F.obj.map g) s) (op_hom_subsingleton _ _) }⟩
  have heq : mkHom a = mkHom b := (hF (subterminalSheaf V)).elim _ _
  have happ := congrArg
    (fun (φ : subterminalSheaf V ⟶ F) =>
      (ConcreteCategory.hom (φ.hom.app (Opposite.op V))).toFun (PLift.up le_rfl)) heq
  change (ConcreteCategory.hom (F.obj.map (homOfLE (le_rfl : V ≤ V)).op)) a =
    (ConcreteCategory.hom (F.obj.map (homOfLE (le_rfl : V ≤ V)).op)) b at happ
  rw [Subsingleton.elim (homOfLE (le_rfl : V ≤ V)) (𝟙 V), op_id, F.obj.map_id] at happ
  simpa using happ

private noncomputable def openOfSubterminal {X : Type} [TopologicalSpace X]
    (F : OMA.S_mo_332231.Topos X) : Opens X :=
  ⨆ (V : {V : Opens X // Nonempty (F.obj.obj (Opposite.op V))}), V.1

private lemma openOfSubterminal_nonempty {X : Type} [TopologicalSpace X]
    {F : OMA.S_mo_332231.Topos X} (hF : IsSubterminal F) :
    Nonempty (F.obj.obj (Opposite.op (openOfSubterminal F))) := by
  let U₀ := openOfSubterminal F
  let S : Sieve U₀ :=
    { arrows := fun {W} _ => Nonempty (F.obj.obj (Opposite.op W))
      downward_closed := fun {_ _ _} h₁ g => ⟨F.obj.map g.op (Classical.choice h₁)⟩ }
  have hS : S ∈ Opens.grothendieckTopology X U₀ := by
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨V, hxV⟩ := Opens.mem_iSup.mp hx
    exact ⟨V.1, homOfLE (le_iSup (fun W : {W : Opens X // Nonempty (F.obj.obj (Opposite.op W))} => W.1) V),
      V.2, hxV⟩
  have hcond := (isSheaf_iff_isSheaf_of_type _ _).mp F.property S hS
  let xfam : Presieve.FamilyOfElements F.obj S.arrows := fun {W} _ hW => Classical.choice hW
  have hcompat : xfam.Compatible := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
    have := subterminal_subsingleton_sections hF Z
    exact Subsingleton.elim _ _
  obtain ⟨s, _hs, _⟩ := hcond xfam hcompat
  exact ⟨s⟩

private noncomputable def subterminalIso {X : Type} [TopologicalSpace X]
    {F : OMA.S_mo_332231.Topos X} (hF : IsSubterminal F) :
    F ≅ subterminalSheaf (openOfSubterminal F) := by
  have hU₀ := openOfSubterminal_nonempty hF
  have hiff : ∀ W : Opens X, Nonempty (F.obj.obj (Opposite.op W)) ↔ W ≤ openOfSubterminal F := by
    intro W
    constructor
    · intro hW
      exact le_iSup (fun V : {V : Opens X // Nonempty (F.obj.obj (Opposite.op V))} => V.1) ⟨W, hW⟩
    · intro hle
      exact ⟨F.obj.map (homOfLE hle).op (Classical.choice hU₀)⟩
  refine
    { hom := ⟨{ app := fun W => TypeCat.ofHom (fun a => PLift.up ((hiff W.unop).mp ⟨a⟩))
                naturality := fun _ _ _ => by ext _; exact Subsingleton.elim _ _ }⟩
      inv := ⟨{ app := fun W => TypeCat.ofHom (fun (h : PLift (W.unop ≤ openOfSubterminal F)) =>
                  Classical.choice ((hiff W.unop).mpr h.down))
                naturality := fun W₁ W₂ _ => by
                  ext _
                  have := subterminal_subsingleton_sections hF W₂.unop
                  exact Subsingleton.elim _ _ }⟩
      hom_inv_id := by
        apply Sheaf.hom_ext
        ext W a
        have := subterminal_subsingleton_sections hF W.unop
        exact Subsingleton.elim _ _
      inv_hom_id := by
        apply Sheaf.hom_ext
        ext W h
        exact Subsingleton.elim _ _ }

private lemma subterminal_hom_iff_le {X : Type} [TopologicalSpace X] (U₁ U₂ : Opens X) :
    Nonempty (subterminalSheaf U₁ ⟶ subterminalSheaf U₂) ↔ U₁ ≤ U₂ := by
  constructor
  · rintro ⟨α⟩
    exact (α.hom.app (Opposite.op U₁) (PLift.up le_rfl)).down
  · intro h
    refine ⟨⟨{ app := fun W => TypeCat.ofHom (fun (a : PLift (W.unop ≤ U₁)) => PLift.up (a.down.trans h))
               naturality := fun _ _ _ => by ext _; exact Subsingleton.elim _ _ }⟩⟩

private lemma isSubterminal_map_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (E : OMA.S_mo_332231.Topos X ≌ OMA.S_mo_332231.Topos Y)
    {F : OMA.S_mo_332231.Topos X} (hF : IsSubterminal F) :
    IsSubterminal (E.functor.obj F) := by
  intro G
  refine ⟨fun f g => ?_⟩
  have heq : E.inverse.map f ≫ (E.unitIso.app F).inv = E.inverse.map g ≫ (E.unitIso.app F).inv :=
    (hF (E.inverse.obj G)).elim _ _
  exact E.inverse.map_injective ((cancel_mono (E.unitIso.app F).inv).mp heq)

private noncomputable def opensOrderIsoOfToposEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (E : OMA.S_mo_332231.Topos X ≌ OMA.S_mo_332231.Topos Y) : Opens X ≃o Opens Y := by
  let φ : Opens X → Opens Y := fun U => openOfSubterminal (E.functor.obj (subterminalSheaf U))
  let ψ : Opens Y → Opens X := fun V => openOfSubterminal (E.inverse.obj (subterminalSheaf V))
  have hφ_iso : ∀ U : Opens X,
      E.functor.obj (subterminalSheaf U) ≅ subterminalSheaf (φ U) := fun U =>
    subterminalIso (isSubterminal_map_equiv E (subterminalSheaf_isSubterminal U))
  have hψ_iso : ∀ V : Opens Y,
      E.inverse.obj (subterminalSheaf V) ≅ subterminalSheaf (ψ V) := fun V =>
    subterminalIso (isSubterminal_map_equiv E.symm (subterminalSheaf_isSubterminal V))
  have hmono : ∀ {U₁ U₂ : Opens X}, U₁ ≤ U₂ ↔ φ U₁ ≤ φ U₂ := by
    intro U₁ U₂
    calc U₁ ≤ U₂ ↔ Nonempty (subterminalSheaf U₁ ⟶ subterminalSheaf U₂) :=
            (subterminal_hom_iff_le U₁ U₂).symm
      _ ↔ Nonempty (E.functor.obj (subterminalSheaf U₁) ⟶ E.functor.obj (subterminalSheaf U₂)) := by
            constructor
            · rintro ⟨α⟩; exact ⟨E.functor.map α⟩
            · rintro ⟨β⟩; exact ⟨E.functor.preimage β⟩
      _ ↔ Nonempty (subterminalSheaf (φ U₁) ⟶ subterminalSheaf (φ U₂)) := by
            constructor
            · rintro ⟨β⟩; exact ⟨(hφ_iso U₁).inv ≫ β ≫ (hφ_iso U₂).hom⟩
            · rintro ⟨γ⟩; exact ⟨(hφ_iso U₁).hom ≫ γ ≫ (hφ_iso U₂).inv⟩
      _ ↔ φ U₁ ≤ φ U₂ := subterminal_hom_iff_le _ _
  have hleft : ∀ U : Opens X, ψ (φ U) = U := by
    intro U
    have hiso : subterminalSheaf (ψ (φ U)) ≅ subterminalSheaf U :=
      (hψ_iso (φ U)).symm ≪≫ E.inverse.mapIso (hφ_iso U).symm ≪≫ (E.unitIso.app (subterminalSheaf U)).symm
    exact le_antisymm ((subterminal_hom_iff_le _ _).mp ⟨hiso.hom⟩)
      ((subterminal_hom_iff_le _ _).mp ⟨hiso.inv⟩)
  have hright : ∀ V : Opens Y, φ (ψ V) = V := by
    intro V
    have hiso : subterminalSheaf (φ (ψ V)) ≅ subterminalSheaf V :=
      (hφ_iso (ψ V)).symm ≪≫ E.functor.mapIso (hψ_iso V).symm ≪≫ E.counitIso.app (subterminalSheaf V)
    exact le_antisymm ((subterminal_hom_iff_le _ _).mp ⟨hiso.hom⟩)
      ((subterminal_hom_iff_le _ _).mp ⟨hiso.inv⟩)
  exact
    { toFun := φ
      invFun := ψ
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := hmono.symm }

private noncomputable def toposEquivOfSiteEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (S : OMA.S_mo_332231.SiteEquiv X Y) :
    OMA.S_mo_332231.Topos X ≌ OMA.S_mo_332231.Topos Y := by
  haveI := S.functor_continuous
  haveI := S.inverse_continuous
  let F : OMA.S_mo_332231.Topos X ⥤ OMA.S_mo_332231.Topos Y :=
    { obj := fun G => ⟨S.equiv.inverse.op ⋙ G.obj,
        (isSheaf_iff_isSheaf_of_type _ _).mpr
          (Functor.IsContinuous.op_comp_isSheaf_of_types G)⟩
      map := fun α => ⟨Functor.whiskerLeft S.equiv.inverse.op α.hom⟩ }
  let G : OMA.S_mo_332231.Topos Y ⥤ OMA.S_mo_332231.Topos X :=
    { obj := fun H => ⟨S.equiv.functor.op ⋙ H.obj,
        (isSheaf_iff_isSheaf_of_type _ _).mpr
          (Functor.IsContinuous.op_comp_isSheaf_of_types H)⟩
      map := fun β => ⟨Functor.whiskerLeft S.equiv.functor.op β.hom⟩ }
  refine
    { functor := F
      inverse := G
      unitIso := NatIso.ofComponents (fun A =>
        { hom := ⟨{ app := fun U => A.obj.map (S.equiv.unitIso.app U.unop).inv.op
                    naturality := fun U₁ U₂ f => by
                      dsimp [F, G]
                      rw [← Functor.map_comp, ← Functor.map_comp]
                      exact congrArg A.obj.map (op_hom_subsingleton _ _) }⟩
          inv := ⟨{ app := fun U => A.obj.map (S.equiv.unitIso.app U.unop).hom.op
                    naturality := fun U₁ U₂ f => by
                      dsimp [F, G]
                      rw [← Functor.map_comp, ← Functor.map_comp]
                      exact congrArg A.obj.map (op_hom_subsingleton _ _) }⟩
          hom_inv_id := by
            apply Sheaf.hom_ext
            ext1
            funext U
            change A.obj.map _ ≫ A.obj.map _ = 𝟙 (A.obj.obj U)
            rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id]
            exact A.obj.map_id _
          inv_hom_id := by
            apply Sheaf.hom_ext
            ext1
            funext U
            change A.obj.map _ ≫ A.obj.map _ = 𝟙 (A.obj.obj (Opposite.op (S.equiv.inverse.obj (S.equiv.functor.obj U.unop))))
            rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id]
            exact A.obj.map_id _ }) (fun α => by
              apply Sheaf.hom_ext
              ext1
              funext U
              dsimp [F, G]
              exact (α.hom.naturality (S.equiv.unitIso.app U.unop).inv.op).symm)
      counitIso := NatIso.ofComponents (fun B =>
        { hom := ⟨{ app := fun V => B.obj.map (S.equiv.counitIso.app V.unop).inv.op
                    naturality := fun V₁ V₂ g => by
                      dsimp [F, G]
                      rw [← Functor.map_comp, ← Functor.map_comp]
                      exact congrArg B.obj.map (op_hom_subsingleton _ _) }⟩
          inv := ⟨{ app := fun V => B.obj.map (S.equiv.counitIso.app V.unop).hom.op
                    naturality := fun V₁ V₂ g => by
                      dsimp [F, G]
                      rw [← Functor.map_comp, ← Functor.map_comp]
                      exact congrArg B.obj.map (op_hom_subsingleton _ _) }⟩
          hom_inv_id := by
            apply Sheaf.hom_ext
            ext1
            funext V
            change B.obj.map _ ≫ B.obj.map _ = 𝟙 (B.obj.obj (Opposite.op (S.equiv.functor.obj (S.equiv.inverse.obj V.unop))))
            rw [← Functor.map_comp, ← op_comp, Iso.hom_inv_id, op_id]
            exact B.obj.map_id _
          inv_hom_id := by
            apply Sheaf.hom_ext
            ext1
            funext V
            change B.obj.map _ ≫ B.obj.map _ = 𝟙 (B.obj.obj V)
            rw [← Functor.map_comp, ← op_comp, Iso.inv_hom_id, op_id]
            exact B.obj.map_id _ }) (fun β => by
              apply Sheaf.hom_ext
              ext1
              funext V
              dsimp [F, G]
              exact (β.hom.naturality (S.equiv.counitIso.app V.unop).inv.op).symm)
      functor_unitIso_comp := fun A => by
        apply Sheaf.hom_ext
        ext1
        funext V
        change A.obj.map _ ≫ A.obj.map _ = 𝟙 (A.obj.obj (S.equiv.inverse.op.obj V))
        rw [← Functor.map_comp]
        exact Eq.trans
          (congrArg (fun f : S.equiv.inverse.op.obj V ⟶ S.equiv.inverse.op.obj V => A.obj.map f)
            (op_hom_subsingleton _ _))
          (A.obj.map_id _) }

end ToposEquivalence

end OMA.P_mo_332231

theorem OMA.solution : type_of% @OMA.S_mo_332231.main := by
  intro M₁ M₂ d₁ d₂ _ _ _ _ _ _ _ _ _ _ _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨S⟩
    exact OMA.P_mo_332231.homeomorph_of_opens_orderIso
      (OMA.P_mo_332231.opensOrderIsoOfCatEquiv S.equiv)
  · rintro ⟨h⟩
    exact ⟨OMA.P_mo_332231.siteEquivOfHomeomorph h⟩
  · rintro ⟨E⟩
    exact OMA.P_mo_332231.homeomorph_of_opens_orderIso
      (OMA.P_mo_332231.opensOrderIsoOfToposEquiv E)
  · rintro ⟨h⟩
    exact ⟨OMA.P_mo_332231.toposEquivOfSiteEquiv
      (OMA.P_mo_332231.siteEquivOfHomeomorph h)⟩
