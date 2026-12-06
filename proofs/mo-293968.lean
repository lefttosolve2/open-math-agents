import OMAStatements.S_mo_293968

open CategoryTheory AlgebraicGeometry Opposite

namespace OMA_mo_293968

/-- Construct the object `id_X : X ⟶ X` in `X.Etale`. -/
noncomputable def etaleTopObj (X : Scheme.{0}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) inferInstance

/-- Every covering sieve in `Scheme.grothendieckTopology @Etale` hits every point of `Y`. -/
private lemma exists_arrow_mem_range_of_mem_precoverage {Y : Scheme.{0}} {T : Sieve Y}
    (hT : T ∈ (Scheme.grothendieckTopology (@Etale.{0})) Y) (y : Y) :
    ∃ (W : Scheme.{0}) (h : W ⟶ Y), T.arrows h ∧ y ∈ Set.range ⇑h := by
  change (Scheme.precoverage (@Etale.{0})).Saturate Y T at hT
  induction hT with
  | of Y₀ R hR =>
    have hjs : R ∈ Scheme.jointlySurjectivePrecoverage.coverings Y₀ := hR.1
    rw [Precoverage.mem_comap_iff] at hjs
    rcases hjs y with ⟨Z, g, hg, z, hz⟩
    cases hg with
    | of hf =>
      refine ⟨_, _, ⟨_, 𝟙 _, _, hf, Category.id_comp _⟩, z, hz⟩
  | top Y₀ =>
    exact ⟨Y₀, 𝟙 Y₀, trivial, y, rfl⟩
  | pullback Y₀ S' _ Z g ih =>
    rcases ih (g y) with ⟨W, s, hs, w, hw⟩
    refine ⟨Limits.pullback s g, Limits.pullback.snd s g, ?_, ?_⟩
    · change S'.arrows (Limits.pullback.snd s g ≫ g)
      rw [← Limits.pullback.condition]
      exact S'.downward_closed hs _
    · rcases Scheme.Pullback.exists_preimage_pullback w y hw with ⟨p, _, hp⟩
      exact ⟨p, hp⟩
  | transitive Y₀ S' R' _ hR' ihS ihR =>
    rcases ihS y with ⟨V, s, hs, v, rfl⟩
    rcases ihR hs v with ⟨W, t, ht, w, rfl⟩
    exact ⟨W, t ≫ s, ht, w, rfl⟩

/-- Every covering sieve in `X.smallEtaleTopology` hits every point of `U.left`. -/
private lemma exists_arrow_mem_range_of_mem_smallEtaleTopology {X : Scheme.{0}} {U : X.Etale}
    {S : Sieve U} (hS : S ∈ X.smallEtaleTopology U) (u : U.left) :
    ∃ (V : X.Etale) (a : V ⟶ U), S.arrows a ∧ u ∈ Set.range ⇑a.left := by
  change (Precoverage.comap (Scheme.Etale.forget X)
    (Scheme.overGrothendieckTopology (@Etale.{0}) X).toPrecoverage).Saturate U S at hS
  induction hS with
  | of U' R hR =>
    rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
      GrothendieckTopology.mem_over_iff] at hR
    rcases exists_arrow_mem_range_of_mem_precoverage hR u with ⟨W, h, hh, w, hw⟩
    rcases hh with ⟨V₀, g₀, a₀, ⟨V₁, b₁, g₁, hg₁, heq1⟩, heq2⟩
    cases hg₁ with
    | of hf =>
      rename_i V f
      refine ⟨V, f, ⟨_, 𝟙 V, f, hf, Category.id_comp f⟩, b₁.left (a₀ w), ?_⟩
      change (a₀ ≫ b₁.left ≫ f.left) w = u
      have hbase : h = a₀ ≫ b₁.left ≫ f.left := by
        rw [heq2, ← heq1]
        rfl
      rw [← hbase]
      exact hw
  | top U' =>
    exact ⟨U', 𝟙 U', trivial, u, rfl⟩
  | pullback U' S' _ V g ih =>
    rcases ih (g.left u) with ⟨W, s, hs, w, hw⟩
    let P : X.Etale := Limits.pullback s g
    have hp : (S'.pullback g).arrows (Limits.pullback.snd s g : P ⟶ V) := by
      change S'.arrows (Limits.pullback.snd s g ≫ g)
      rw [← Limits.pullback.condition]
      exact S'.downward_closed hs _
    let F := Scheme.Etale.forget X ⋙ Over.forget X
    have : Limits.PreservesLimitsOfShape Limits.WalkingCospan F := inferInstance
    let iso : P.left ≅ Limits.pullback s.left g.left := Limits.PreservesPullback.iso F s g
    rcases Scheme.Pullback.exists_preimage_pullback w u hw with ⟨p₀, _, hp₀⟩
    refine ⟨P, Limits.pullback.snd s g, hp, iso.inv p₀, ?_⟩
    have hinv : iso.inv ≫ (Limits.pullback.snd s g).left = Limits.pullback.snd s.left g.left :=
      Limits.PreservesPullback.iso_inv_snd F s g
    change (iso.inv ≫ (Limits.pullback.snd s g).left) p₀ = u
    rw [hinv]
    exact hp₀
  | transitive U' S' R' _ hR' ihS ihR =>
    rcases ihS u with ⟨V, s, hs, v, rfl⟩
    rcases ihR hs v with ⟨W, t, ht, w, rfl⟩
    exact ⟨W, t ≫ s, ht, w, rfl⟩

/-- Unpacks vanishing in the first plus construction `J.toPlus`. -/
private lemma eq_zero_of_toPlus_eq_zero {X : Scheme.{0}}
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}) (U : X.Etale) (x : P.obj (op U))
    (hx : ((X.smallEtaleTopology.toPlus P).app (op U)) x = 0) :
    ∃ S : X.smallEtaleTopology.Cover U, ∀ I : S.Arrow, P.map I.f.op x = 0 := by
  let J := X.smallEtaleTopology
  let F := J.diagram P U
  have hcolim_eq :
      (Limits.colimit.ι F (op ⊤)) ((⊤ : J.Cover U).toMultiequalizer P x) =
        (Limits.colimit.ι F (op ⊤)) (0 : F.obj (op ⊤)) := by
    rw [map_zero]
    exact hx
  have hc : Limits.IsColimit ((forget AddCommGrpCat.{1}).mapCocone (Limits.colimit.cocone F)) :=
    (Limits.PreservesColimit.preserves (Limits.colimit.isColimit F)).some
  rcases (Limits.Types.FilteredColimit.isColimit_eq_iff (F ⋙ forget AddCommGrpCat.{1}) hc).mp
      hcolim_eq with ⟨k, φ, ψ, heq⟩
  have hzero : (F.map ψ) (0 : F.obj (op ⊤)) = 0 := map_zero _
  have hmap_eq : (F.map φ) ((⊤ : J.Cover U).toMultiequalizer P x) = 0 := by
    change (F.map φ) ((⊤ : J.Cover U).toMultiequalizer P x) = (F.map ψ) (0 : F.obj (op ⊤)) at heq
    rw [hzero] at heq
    exact heq
  refine ⟨unop k, fun I => ?_⟩
  have hι := congrArg (fun z : F.obj k => Limits.Multiequalizer.ι ((unop k).index P) I z) hmap_eq
  have hzero_ι : (Limits.Multiequalizer.ι ((unop k).index P) I) (0 : F.obj k) = 0 := map_zero _
  rw [hzero_ι] at hι
  have hcomp_eq : ((⊤ : J.Cover U).toMultiequalizer P ≫ F.map φ ≫
      Limits.Multiequalizer.ι ((unop k).index P) I) x =
      (Limits.Multiequalizer.ι ((unop k).index P) I) ((F.map φ) ((⊤ : J.Cover U).toMultiequalizer P x)) := rfl
  rw [← hcomp_eq] at hι
  have hdiag : F.map φ ≫ Limits.Multiequalizer.ι ((unop k).index P) I =
      Limits.Multiequalizer.ι ((⊤ : J.Cover U).index P)
        (GrothendieckTopology.Cover.Arrow.map I φ.unop) := by
    rw [GrothendieckTopology.diagram_map]
    exact Limits.Multiequalizer.lift_ι _ _ _ _ _
  have hto : (⊤ : J.Cover U).toMultiequalizer P ≫
      Limits.Multiequalizer.ι ((⊤ : J.Cover U).index P)
        (GrothendieckTopology.Cover.Arrow.map I φ.unop) = P.map I.f.op := by
    dsimp only [GrothendieckTopology.Cover.toMultiequalizer]
    exact Limits.Multiequalizer.lift_ι _ _ _ _ _
  have hfull : (⊤ : J.Cover U).toMultiequalizer P ≫ F.map φ ≫
      Limits.Multiequalizer.ι ((unop k).index P) I = P.map I.f.op :=
    (congrArg (fun (m : F.obj (op ⊤) ⟶ P.obj (op I.Y)) =>
      (⊤ : J.Cover U).toMultiequalizer P ≫ m) hdiag).trans hto
  exact (congrArg (fun (m : P.obj (op U) ⟶ P.obj (op I.Y)) => m x) hfull).symm.trans hι

/-- If sheafification of `P` is zero, any section over `id_X` vanishes on an étale neighborhood of `x₀`. -/
private lemma exists_etale_vanish_of_isZero {X : Scheme.{0}}
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1})
    (hZero : Limits.IsZero ((presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj P))
    (x : P.obj (op (etaleTopObj X))) (x₀ : X) :
    ∃ (W : X.Etale) (f : W ⟶ etaleTopObj X) (w₀ : W.left),
      W.hom w₀ = x₀ ∧ P.map f.op x = 0 := by
  let J := X.smallEtaleTopology
  let Q : Sheaf J AddCommGrpCat.{1} :=
    { obj := J.sheafify P
      property := J.sheafify_isSheaf P }
  let φ : (presheafToSheaf J AddCommGrpCat.{1}).obj P ⟶ Q :=
    ⟨sheafifyLift J (J.toSheafify P) Q.property⟩
  have hφ0 : φ = 0 := hZero.eq_of_src φ 0
  have hto : J.toSheafify P = 0 := by
    have hcomp := toSheafify_sheafifyLift J (J.toSheafify P) Q.property
    have hhom0 : φ.hom = 0 := congrArg (fun ψ => ψ.hom) hφ0
    change toSheafify J P ≫ φ.hom = J.toSheafify P at hcomp
    rw [hhom0, Limits.comp_zero] at hcomp
    exact hcomp.symm
  have happ : ((J.toPlus (J.plusObj P)).app (op (etaleTopObj X)))
      (((J.toPlus P).app (op (etaleTopObj X))) x) = 0 := by
    have hnat := GrothendieckTopology.toPlus_naturality J (J.toPlus P)
    have hsheaf_def : J.toSheafify P = J.toPlus P ≫ J.plusMap (J.toPlus P) := rfl
    have happ0 := congrArg (fun η : P ⟶ J.sheafify P => (η.app (op (etaleTopObj X))) x) hto
    have hlhs : ((J.toPlus (J.plusObj P)).app (op (etaleTopObj X)))
        (((J.toPlus P).app (op (etaleTopObj X))) x) =
        ((J.toSheafify P).app (op (etaleTopObj X))) x := by
      rw [hsheaf_def, ← hnat]
      rfl
    have hrhs : ((0 : P ⟶ J.sheafify P).app (op (etaleTopObj X))) x = 0 := rfl
    exact hlhs.trans (happ0.trans hrhs)
  rcases eq_zero_of_toPlus_eq_zero (J.plusObj P) (etaleTopObj X)
    (((J.toPlus P).app (op (etaleTopObj X))) x) happ with ⟨S₁, hS₁⟩
  rcases exists_arrow_mem_range_of_mem_smallEtaleTopology S₁.condition x₀ with ⟨W₁, f₁, hf₁, w₁, hw₁⟩
  let I₁ : S₁.Arrow := ⟨W₁, f₁, hf₁⟩
  have hI₁ : ((J.toPlus P).app (op W₁)) (P.map f₁.op x) = 0 := by
    have hnat1 := (J.toPlus P).naturality f₁.op
    have hnat_app := congrArg (fun m : P.obj (op (etaleTopObj X)) ⟶ (J.plusObj P).obj (op W₁) => m x) hnat1
    change ((J.toPlus P).app (op W₁)) (P.map f₁.op x) =
      ((J.plusObj P).map f₁.op) (((J.toPlus P).app (op (etaleTopObj X))) x) at hnat_app
    rw [hnat_app]
    exact hS₁ I₁
  rcases eq_zero_of_toPlus_eq_zero P W₁ (P.map f₁.op x) hI₁ with ⟨S₂, hS₂⟩
  rcases exists_arrow_mem_range_of_mem_smallEtaleTopology S₂.condition w₁ with ⟨W₂, f₂, hf₂, w₂, hw₂⟩
  let I₂ : S₂.Arrow := ⟨W₂, f₂, hf₂⟩
  refine ⟨W₂, f₂ ≫ f₁, w₂, ?_, ?_⟩
  · have hcompat : f₁.left ≫ (etaleTopObj X).hom = W₁.hom := MorphismProperty.Over.w f₁
    have hcompat2 : f₂.left ≫ W₁.hom = W₂.hom := MorphismProperty.Over.w f₂
    have hx₀ : W₁.hom w₁ = x₀ := by
      rw [← hcompat]
      change (etaleTopObj X).hom (f₁.left w₁) = x₀
      rw [hw₁]
      rfl
    change W₂.hom w₂ = x₀
    rw [← hcompat2, Scheme.Hom.comp_apply, hw₂, hx₀]
  · change P.map (f₁.op ≫ f₂.op) x = 0
    rw [P.map_comp]
    exact hS₂ I₂

/-- Constant presheaf of locally constant `ℤ`-valued functions on the small étale site of `S`. -/
noncomputable def constZPresheaf (S : Scheme.{0}) : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{1} where
  obj V := AddCommGrpCat.of (LocallyConstant (unop V).left (ULift.{1} ℤ))
  map f := AddCommGrpCat.ofHom
    { toFun := LocallyConstant.comap f.unop.left.base.hom
      map_zero' := by ext; rfl
      map_add' := fun a b => by ext; rfl }
  map_id V := by
    ext a x
    rfl
  map_comp f g := by
    ext a x
    rfl

/-- `constZPresheaf S` is a sheaf for `S.smallEtaleTopology`. -/
private lemma constZPresheaf_isSheaf (S : Scheme.{0}) :
    Presheaf.IsSheaf S.smallEtaleTopology (constZPresheaf S) := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp S.smallEtaleTopology (constZPresheaf S) (forget AddCommGrpCat.{1})]
  intro E U T hT x hx
  let xVal : ∀ {V : S.Etale} (f : V ⟶ U), T.arrows f → E → LocallyConstant V.left (ULift.{1} ℤ) :=
    fun f hf e => (ConcreteCategory.hom (x f hf)) e
  have hpoint : ∀ u : U.left, ∃ (V : S.Etale) (f : V ⟶ U) (hf : T.arrows f) (v : V.left),
      f.left v = u := fun u => by
    rcases exists_arrow_mem_range_of_mem_smallEtaleTopology hT u with ⟨V, f, hf, v, hv⟩
    exact ⟨V, f, hf, v, hv⟩
  have hwell : ∀ {V₁ V₂ : S.Etale} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U)
      (hf₁ : T.arrows f₁) (hf₂ : T.arrows f₂) (v₁ : V₁.left) (v₂ : V₂.left)
      (heq : f₁.left v₁ = f₂.left v₂) (e : E),
      (xVal f₁ hf₁ e) v₁ = (xVal f₂ hf₂ e) v₂ := by
    intro V₁ V₂ f₁ f₂ hf₁ hf₂ v₁ v₂ heq e
    let P := Limits.pullback f₁ f₂
    let F := Scheme.Etale.forget S ⋙ Over.forget S
    have : Limits.PreservesLimitsOfShape Limits.WalkingCospan F := inferInstance
    let iso : P.left ≅ Limits.pullback f₁.left f₂.left := Limits.PreservesPullback.iso F f₁ f₂
    rcases Scheme.Pullback.exists_preimage_pullback v₁ v₂ heq with ⟨p₀, hp₁, hp₂⟩
    let p := iso.inv p₀
    have hcomp := hx (Limits.pullback.fst f₁ f₂) (Limits.pullback.snd f₁ f₂)
      hf₁ hf₂ Limits.pullback.condition
    have hcomp_e := congrArg
      (fun φ => ((show LocallyConstant P.left (ULift.{1} ℤ) from (ConcreteCategory.hom φ) e)) p) hcomp
    have hfst : (Limits.pullback.fst f₁ f₂).left p = v₁ := by
      have hi : iso.inv ≫ (Limits.pullback.fst f₁ f₂).left = Limits.pullback.fst f₁.left f₂.left :=
        Limits.PreservesPullback.iso_inv_fst F f₁ f₂
      change (iso.inv ≫ (Limits.pullback.fst f₁ f₂).left) p₀ = v₁
      rw [hi]
      exact hp₁
    have hsnd : (Limits.pullback.snd f₁ f₂).left p = v₂ := by
      have hi : iso.inv ≫ (Limits.pullback.snd f₁ f₂).left = Limits.pullback.snd f₁.left f₂.left :=
        Limits.PreservesPullback.iso_inv_snd F f₁ f₂
      change (iso.inv ≫ (Limits.pullback.snd f₁ f₂).left) p₀ = v₂
      rw [hi]
      exact hp₂
    change (xVal f₁ hf₁ e) ((Limits.pullback.fst f₁ f₂).left p) =
      (xVal f₂ hf₂ e) ((Limits.pullback.snd f₁ f₂).left p) at hcomp_e
    rw [hfst, hsnd] at hcomp_e
    exact hcomp_e
  let gFun : E → U.left → ULift.{1} ℤ := fun e u =>
    let spec1 := Classical.choose_spec (hpoint u)
    let f := Classical.choose spec1
    let spec2 := Classical.choose_spec spec1
    let hf := Classical.choose spec2
    let spec3 := Classical.choose_spec spec2
    let v := Classical.choose spec3
    (xVal f hf e) v
  have hgFun_eq : ∀ (e : E) {V : S.Etale} (f : V ⟶ U) (hf : T.arrows f) (v : V.left),
      gFun e (f.left v) = (xVal f hf e) v := by
    intro e V f hf v
    dsimp [gFun]
    let spec1 := Classical.choose_spec (hpoint (f.left v))
    let f' := Classical.choose spec1
    let spec2 := Classical.choose_spec spec1
    let hf' := Classical.choose spec2
    let spec3 := Classical.choose_spec spec2
    let v' := Classical.choose spec3
    have hv' : f'.left v' = f.left v := Classical.choose_spec spec3
    exact hwell f' f hf' hf v' v hv' e
  have hg_lc : ∀ e : E, IsLocallyConstant (gFun e) := by
    intro e s
    rw [isOpen_iff_forall_mem_open]
    intro u _
    rcases hpoint u with ⟨V, f, hf, v, rfl⟩
    have hfib : IsOpen ((xVal f hf e) ⁻¹' {(xVal f hf e) v}) :=
      (xVal f hf e).isLocallyConstant.isOpen_fiber ((xVal f hf e) v)
    have hopen : IsOpenMap ⇑f.left := by
      have : UniversallyOpen f.left := UniversallyOpen.of_flat f.left
      exact f.left.isOpenMap
    refine ⟨f.left '' ((xVal f hf e) ⁻¹' {(xVal f hf e) v}), ?_, hopen _ hfib, ?_⟩
    · rintro _ ⟨v', hv', rfl⟩
      change gFun e (f.left v') ∈ s
      rw [hgFun_eq e f hf v']
      have hv'' : (xVal f hf e) v' = (xVal f hf e) v := hv'
      rw [hv'', ← hgFun_eq e f hf v]
      assumption
    · exact ⟨v, rfl, rfl⟩
  let g : ((constZPresheaf S ⋙ forget AddCommGrpCat.{1}) ⋙ coyoneda.obj (op E)).obj (op U) :=
    TypeCat.ofHom fun e => ⟨gFun e, hg_lc e⟩
  refine ⟨g, ?_, ?_⟩
  · intro V f hf
    apply ConcreteCategory.hom_ext
    intro e
    apply LocallyConstant.ext
    intro v
    exact hgFun_eq e f hf v
  · intro g' hg'
    apply ConcreteCategory.hom_ext
    intro e
    apply LocallyConstant.ext
    intro u
    rcases hpoint u with ⟨V, f, hf, v, rfl⟩
    have hcompat := congrArg
      (fun φ => ((show LocallyConstant V.left (ULift.{1} ℤ) from (ConcreteCategory.hom φ) e)) v) (hg' f hf)
    have h1 : ((show LocallyConstant U.left (ULift.{1} ℤ) from (ConcreteCategory.hom g') e)) (f.left v) =
        (xVal f hf e) v := hcompat
    have h2 : ((show LocallyConstant U.left (ULift.{1} ℤ) from (ConcreteCategory.hom g) e)) (f.left v) =
        (xVal f hf e) v := hgFun_eq e f hf v
    exact h1.trans h2.symm

/-- Constant sheaf `ℤ` on the small étale site of `S`. -/
noncomputable def constZSheaf (S : Scheme.{0}) : Sheaf S.smallEtaleTopology AddCommGrpCat.{1} :=
  { obj := constZPresheaf S
    property := constZPresheaf_isSheaf S }

end OMA_mo_293968

theorem OMA.solution : type_of% @OMA.S_mo_293968.main := by
  intro hAll
  let R := MvPolynomial (Fin 2) ℚ
  let π : R →+* ℚ := MvPolynomial.eval 0
  have hπ : Function.Surjective π := fun q => ⟨MvPolynomial.C q, MvPolynomial.eval_C q⟩
  let X : Scheme.{0} := Spec (CommRingCat.of R)
  let Z : Scheme.{0} := Spec (CommRingCat.of ℚ)
  let i : Z ⟶ X := Spec.map (CommRingCat.ofHom π)
  have : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π) hπ
  let U_open : X.Opens := ⟨(Set.range ⇑i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let U : Scheme.{0} := U_open.toScheme
  let j : U ⟶ X := U_open.ι
  have hj_range : Set.range ⇑j = (Set.range ⇑i)ᶜ := Scheme.Opens.range_ι U_open
  have hcodim : ∀ z : Z, (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk (i z)) := by
    intro z
    have hz_bot : z.asIdeal = ⊥ := (Ideal.eq_bot_or_top z.asIdeal).resolve_right z.isPrime.ne_top
    have hiz_ker : (i z).asIdeal = RingHom.ker π := by
      have hi_apply : i z = PrimeSpectrum.comap π z := by
        simpa [i] using Spec.map_apply (CommRingCat.ofHom π) z
      rw [hi_apply]
      ext r
      change π r ∈ z.asIdeal ↔ π r = 0
      rw [hz_bot]
      rfl
    let φ₁ : R →ₐ[ℚ] Polynomial ℚ :=
      MvPolynomial.aeval (fun k : Fin 2 => if k = 0 then (0 : Polynomial ℚ) else Polynomial.X)
    let p₀ : Ideal R := ⊥
    let p₁ : Ideal R := RingHom.ker (φ₁ : R →+* Polynomial ℚ)
    let p₂ : Ideal R := (i z).asIdeal
    have hp₀ : p₀.IsPrime := Ideal.isPrime_bot
    have hp₁ : p₁.IsPrime := RingHom.ker_isPrime (φ₁ : R →+* Polynomial ℚ)
    have hp₂ : p₂.IsPrime := (i z).isPrime
    have h01 : p₀ < p₁ := by
      refine lt_of_le_of_ne bot_le ?_
      intro heq
      have hX0 : MvPolynomial.X (0 : Fin 2) ∈ p₁ := by
        change φ₁ (MvPolynomial.X 0) = 0
        dsimp [φ₁]
        rw [MvPolynomial.aeval_X]
        simp
      rw [← heq] at hX0
      exact MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2) hX0
    have h12_le : p₁ ≤ p₂ := by
      intro r hr
      dsimp only [p₂]
      rw [hiz_ker]
      change π r = 0
      have hEval : ∀ f : R, Polynomial.eval 0 (φ₁ f) = π f := by
        intro f
        induction f using MvPolynomial.induction_on with
        | C a =>
          dsimp [φ₁, π]
          rw [MvPolynomial.aeval_C, MvPolynomial.eval_C]
          simp
        | add f g hf hg => simp [map_add, hf, hg]
        | mul_X f k hf =>
          simp only [map_mul, Polynomial.eval_mul, hf]
          dsimp [φ₁, π]
          rw [MvPolynomial.aeval_X, MvPolynomial.eval_X]
          fin_cases k <;> simp
      have hr0 : φ₁ r = 0 := hr
      rw [← hEval r, hr0, Polynomial.eval_zero]
    have h12 : p₁ < p₂ := by
      refine lt_of_le_of_ne h12_le ?_
      intro heq
      have hX1 : MvPolynomial.X (1 : Fin 2) ∈ p₂ := by
        dsimp only [p₂]
        rw [hiz_ker]
        change π (MvPolynomial.X 1) = 0
        dsimp [π]
        rw [MvPolynomial.eval_X]
        rfl
      rw [← heq] at hX1
      have hX1' : φ₁ (MvPolynomial.X (1 : Fin 2)) = 0 := hX1
      dsimp [φ₁] at hX1'
      rw [MvPolynomial.aeval_X] at hX1'
      simp [Polynomial.X_ne_zero] at hX1'
    let isoStalk : X.presheaf.stalk (i z) ≅ CommRingCat.of (Localization.AtPrime p₂) :=
      Spec.stalkIso (CommRingCat.of R) (i z)
    have hkrull_eq : ringKrullDim (X.presheaf.stalk (i z)) = ringKrullDim (Localization.AtPrime p₂) :=
      ringKrullDim_eq_of_ringEquiv isoStalk.commRingCatIsoToRingEquiv
    rw [hkrull_eq, ringKrullDim, Order.krullDim_eq_iSup_length]
    let e := (IsLocalization.AtPrime.orderIsoOfPrime (Localization.AtPrime p₂) p₂).symm
    let q₀ : PrimeSpectrum (Localization.AtPrime p₂) := ⟨(e ⟨p₀, hp₀, bot_le⟩).1, (e ⟨p₀, hp₀, bot_le⟩).2⟩
    let q₁ : PrimeSpectrum (Localization.AtPrime p₂) := ⟨(e ⟨p₁, hp₁, h12_le⟩).1, (e ⟨p₁, hp₁, h12_le⟩).2⟩
    let q₂ : PrimeSpectrum (Localization.AtPrime p₂) := ⟨(e ⟨p₂, hp₂, le_rfl⟩).1, (e ⟨p₂, hp₂, le_rfl⟩).2⟩
    have hq01 : q₀ < q₁ := e.strictMono h01
    have hq12 : q₁ < q₂ := e.strictMono h12
    let chain : LTSeries (PrimeSpectrum (Localization.AtPrime p₂)) :=
      ⟨2, ![q₀, q₁, q₂], fun idx => by
        fin_cases idx
        · exact hq01
        · exact hq12⟩
    have hle : (chain.length : ℕ∞) ≤ ⨆ p : LTSeries (PrimeSpectrum (Localization.AtPrime p₂)), (p.length : ℕ∞) :=
      le_iSup (fun p : LTSeries (PrimeSpectrum (Localization.AtPrime p₂)) => (p.length : ℕ∞)) chain
    exact WithBot.coe_le_coe.mpr (by simpa [chain] using hle)
  let A := OMA_mo_293968.constZSheaf U
  let B := OMA_mo_293968.constZSheaf Z
  let jA := ((OMA.S_mo_293968.etalePullback j).sheafPushforwardContinuous AddCommGrpCat.{1}
    X.smallEtaleTopology U.smallEtaleTopology).obj A
  let iB := ((OMA.S_mo_293968.etalePullback i).sheafPushforwardContinuous AddCommGrpCat.{1}
    X.smallEtaleTopology Z.smallEtaleTopology).obj B
  have hZero : Limits.IsZero (OMA.S_mo_293968.sheafTensorProduct jA iB) :=
    hAll X Z U i j hj_range hcodim A B
  let z₀ : Z := ⟨⊥, Ideal.isPrime_bot⟩
  let xTop : (OMA.S_mo_293968.tensorPresheaf jA.obj iB.obj).obj (op (OMA_mo_293968.etaleTopObj X)) :=
    (LocallyConstant.const _ (ULift.up (1 : ℤ))) ⊗ₜ[ℤ]
      (LocallyConstant.const _ (ULift.up (1 : ℤ)))
  rcases OMA_mo_293968.exists_etale_vanish_of_isZero
      (OMA.S_mo_293968.tensorPresheaf jA.obj iB.obj) hZero xTop (i z₀) with
    ⟨W, f, wZ, hwZ, hvanish⟩
  rcases Scheme.Pullback.exists_preimage_pullback wZ z₀ hwZ with ⟨pZ, _, _⟩
  let η : X := ⟨⊥, Ideal.isPrime_bot⟩
  have hη_range : η ∈ Set.range ⇑W.hom := by
    have hopen : IsOpen (Set.range ⇑W.hom) := by
      have : UniversallyOpen W.hom := inferInstance
      simpa [Set.image_univ] using W.hom.isOpenMap Set.univ isOpen_univ
    have hopen' : @IsOpen (PrimeSpectrum R) PrimeSpectrum.zariskiTopology (Set.range ⇑W.hom) := hopen
    let iz₀ : PrimeSpectrum R := i z₀
    let η' : PrimeSpectrum R := η
    have hclos : iz₀ ∈ closure ({η'} : Set (PrimeSpectrum R)) := by
      rw [PrimeSpectrum.closure_singleton, PrimeSpectrum.mem_zeroLocus]
      intro a ha
      change a ∈ (⊥ : Ideal R) at ha
      rw [Ideal.mem_bot.mp ha]
      exact zero_mem _
    rw [mem_closure_iff] at hclos
    rcases hclos (Set.range ⇑W.hom) hopen' ⟨wZ, hwZ⟩ with ⟨y, hyW, hyη⟩
    rw [Set.mem_singleton_iff] at hyη
    change y = η at hyη
    rwa [← hyη]
  rcases hη_range with ⟨wU, hwU⟩
  have hη_not_Z : η ∉ Set.range ⇑i := by
    rintro ⟨z, hz⟩
    have hi_apply : i z = PrimeSpectrum.comap π z := by
      simpa [i] using Spec.map_apply (CommRingCat.ofHom π) z
    have hker : MvPolynomial.X (0 : Fin 2) ∈ (i z).asIdeal := by
      rw [hi_apply]
      change π (MvPolynomial.X 0) ∈ z.asIdeal
      dsimp [π]
      rw [MvPolynomial.eval_X]
      exact zero_mem _
    rw [hz] at hker
    exact MvPolynomial.X_ne_zero (R := ℚ) (0 : Fin 2) hker
  have hη_U : η ∈ Set.range ⇑j := by
    rw [hj_range]
    exact hη_not_Z
  rcases hη_U with ⟨uη, huη⟩
  rcases Scheme.Pullback.exists_preimage_pullback wU uη (by rw [hwU, huη]) with ⟨pU, _, _⟩
  let toLocU : jA.obj.obj (op W) →
      LocallyConstant ((OMA.S_mo_293968.etalePullback j).obj W).left (ULift.{1} ℤ) := id
  let toLocZ : iB.obj.obj (op W) →
      LocallyConstant ((OMA.S_mo_293968.etalePullback i).obj W).left (ULift.{1} ℤ) := id
  have haddU : ∀ s₁ s₂ : jA.obj.obj (op W),
      ((toLocU (s₁ + s₂)) pU).down = ((toLocU s₁) pU).down + ((toLocU s₂) pU).down :=
    fun _ _ => rfl
  have hsmulU : ∀ (c : ℤ) (s : jA.obj.obj (op W)),
      ((toLocU (c • s)) pU).down = c * ((toLocU s) pU).down := fun c s => by
    change (c • (toLocU s pU)).down = c * ((toLocU s) pU).down
    exact smul_eq_mul c _
  have haddZ : ∀ t₁ t₂ : iB.obj.obj (op W),
      ((toLocZ (t₁ + t₂)) pZ).down = ((toLocZ t₁) pZ).down + ((toLocZ t₂) pZ).down :=
    fun _ _ => rfl
  have hsmulZ : ∀ (c : ℤ) (t : iB.obj.obj (op W)),
      ((toLocZ (c • t)) pZ).down = c * ((toLocZ t) pZ).down := fun c t => by
    change (c • (toLocZ t pZ)).down = c * ((toLocZ t) pZ).down
    exact smul_eq_mul c _
  let evalBilin :
      (jA.obj.obj (op W)) →ₗ[ℤ] (iB.obj.obj (op W)) →ₗ[ℤ] ℤ :=
    LinearMap.mk₂ ℤ (fun s t => ((toLocU s) pU).down * ((toLocZ t) pZ).down)
      (fun s₁ s₂ t => by rw [haddU, add_mul])
      (fun c s t => by rw [hsmulU, mul_assoc, smul_eq_mul])
      (fun s t₁ t₂ => by rw [haddZ, mul_add])
      (fun c s t => by rw [hsmulZ, mul_left_comm, smul_eq_mul])
  let evalLin : TensorProduct ℤ (jA.obj.obj (op W)) (iB.obj.obj (op W)) →ₗ[ℤ] ℤ :=
    TensorProduct.lift evalBilin
  have heval0 : evalLin ((OMA.S_mo_293968.tensorPresheaf jA.obj iB.obj).map f.op xTop) = 0 := by
    rw [hvanish]
    exact map_zero evalLin
  have heval1 : evalLin ((OMA.S_mo_293968.tensorPresheaf jA.obj iB.obj).map f.op xTop) = 1 := by
    change (TensorProduct.lift evalBilin)
      (((jA.obj.map f.op) (LocallyConstant.const _ (ULift.up (1 : ℤ)))) ⊗ₜ[ℤ]
       ((iB.obj.map f.op) (LocallyConstant.const _ (ULift.up (1 : ℤ))))) = 1
    rw [TensorProduct.lift.tmul]
    change ((toLocU ((jA.obj.map f.op) (LocallyConstant.const _ (ULift.up (1 : ℤ))))) pU).down *
      ((toLocZ ((iB.obj.map f.op) (LocallyConstant.const _ (ULift.up (1 : ℤ))))) pZ).down = 1
    rfl
  rw [heval1] at heval0
  exact one_ne_zero heval0
