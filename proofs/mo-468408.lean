import OMAStatements.S_mo_468408

open CategoryTheory Limits Opposite TopologicalSpace OMA.S_mo_468408

universe u

namespace Mo468408Proof

section SheafSetup

variable {X : Type u} [TopologicalSpace X] {k : Type u} [CommRing k]

private abbrev Sh (X : Type u) [TopologicalSpace X] (k : Type u) [CommRing k] :=
  TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X)

private noncomputable abbrev stF (x : X) : Sh X k ⥤ ModuleCat.{u} k :=
  stalkSheafFunctor X k x

private def zsign (p : ℤ) : ℤ :=
  if Even p then 1 else -1

private lemma zsign_mul_self (p : ℤ) : zsign p * zsign p = 1 := by
  dsimp [zsign]; split_ifs <;> norm_num

private lemma zsign_add_one (p : ℤ) : zsign (p + 1) = -zsign p := by
  dsimp [zsign]
  by_cases hp : Even p
  · have h1 : ¬ Even (p + 1) := by rintro ⟨m, hm⟩; rcases hp with ⟨n, rfl⟩; omega
    rw [if_pos hp, if_neg h1]
  · have h1 : Even (p + 1) := by
      rcases Int.even_or_odd p with h | ⟨n, rfl⟩
      · exact absurd h hp
      · exact ⟨n + 1, by ring⟩
    rw [if_neg hp, if_pos h1]; norm_num

/-- Presheaf underlying the product of skyscraper sheaves `∏_{x ∈ X} (i_x)_*(E x)`. -/
private noncomputable def skyPsh (E : X → ModuleCat.{u} k) :
    TopCat.Presheaf (ModuleCat.{u} k) (TopCat.of X) where
  obj U := ModuleCat.of k (∀ y : (U.unop : Set X), E y.1)
  map h := ModuleCat.ofHom
    { toFun := fun s y => s ⟨y.1, leOfHom h.unop y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma isSheaf_skyPsh (E : X → ModuleCat.{u} k) :
    TopCat.Presheaf.IsSheaf (skyPsh E) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  have hmem : ∀ y : ((iSup U : Opens (TopCat.of X)) : Set X),
      ∃ i : ι, (y.1 : TopCat.of X) ∈ U i :=
    fun y => Opens.mem_iSup.mp y.2
  let pick : ∀ y : ((iSup U : Opens (TopCat.of X)) : Set X), ι :=
    fun y => Classical.choose (hmem y)
  have hpick : ∀ y : ((iSup U : Opens (TopCat.of X)) : Set X),
      (y.1 : TopCat.of X) ∈ U (pick y) :=
    fun y => Classical.choose_spec (hmem y)
  refine ⟨fun y => sf (pick y) ⟨y.1, hpick y⟩, fun i => ?_, fun g hg => ?_⟩
  · funext y
    let yi : ((iSup U : Opens (TopCat.of X)) : Set X) := ⟨y.1, Opens.mem_iSup.mpr ⟨i, y.2⟩⟩
    exact congrFun (hcompat (pick yi) i) ⟨y.1, hpick yi, y.2⟩
  · funext y
    exact (congrFun (hg (pick y)) ⟨y.1, hpick y⟩).trans rfl

/-- The product-of-skyscrapers sheaf `U ↦ ∏_{x ∈ U} E x`. -/
private noncomputable def skyProd (E : X → ModuleCat.{u} k) : Sh X k :=
  ⟨skyPsh E, isSheaf_skyPsh E⟩

private noncomputable def skyCocone {A : Sh X k} {E : X → ModuleCat.{u} k}
    (α : A ⟶ skyProd E) (x : X) :
    Cocone ((OpenNhds.inclusion (x : TopCat.of X)).op ⋙ A.obj) where
  pt := E x
  ι :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s => (α.hom.app (op U.unop.1)).hom s ⟨x, U.unop.2⟩
          map_add' := fun s t =>
            congrFun ((α.hom.app (op U.unop.1)).hom.map_add s t) ⟨x, U.unop.2⟩
          map_smul' := fun r s =>
            congrFun ((α.hom.app (op U.unop.1)).hom.map_smul r s) ⟨x, U.unop.2⟩ }
      naturality := fun {U V} h => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro s
        have hnat := ConcreteCategory.congr_hom
          (α.hom.naturality (op ((OpenNhds.inclusion (x : TopCat.of X)).map h.unop))) s
        exact congrFun hnat ⟨x, V.unop.2⟩ }

private noncomputable def skyToHom {A : Sh X k} {E : X → ModuleCat.{u} k}
    (α : A ⟶ skyProd E) (x : X) : (stF x).obj A ⟶ E x :=
  show colimit ((OpenNhds.inclusion (x : TopCat.of X)).op ⋙ A.obj) ⟶ E x from
    colimit.desc ((OpenNhds.inclusion (x : TopCat.of X)).op ⋙ A.obj) (skyCocone α x)

private lemma germ_skyToHom {A : Sh X k} {E : X → ModuleCat.{u} k}
    (α : A ⟶ skyProd E) (U : Opens (TopCat.of X)) (x : X) (hx : (x : TopCat.of X) ∈ U)
    (s : A.obj.obj (op U)) :
    skyToHom α x (TopCat.Presheaf.germ A.obj U (x : TopCat.of X) hx s) =
      α.hom.app (op U) s ⟨x, hx⟩ := by
  let U₀ : (OpenNhds (x : TopCat.of X))ᵒᵖ := op ⟨U, hx⟩
  exact ConcreteCategory.congr_hom
    (colimit.ι_desc (skyCocone α x) U₀) s

private noncomputable def homToSky {A : Sh X k} {E : X → ModuleCat.{u} k}
    (β : ∀ x : X, (stF x).obj A ⟶ E x) : A ⟶ skyProd E where
  hom :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s y => β y.1 (TopCat.Presheaf.germ A.obj U.unop (y.1 : TopCat.of X) y.2 s)
          map_add' := fun s t => by
            funext y
            exact ((TopCat.Presheaf.germ A.obj U.unop (y.1 : TopCat.of X) y.2 ≫
              β y.1).hom.map_add s t)
          map_smul' := fun r s => by
            funext y
            exact ((TopCat.Presheaf.germ A.obj U.unop (y.1 : TopCat.of X) y.2 ≫
              β y.1).hom.map_smul r s) }
      naturality := fun {U V} h => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; funext y
        exact congrArg (β y.1)
          (TopCat.Presheaf.germ_res_apply A.obj h.unop (y.1 : TopCat.of X) y.2 s) }

private lemma skyToHom_homToSky {A : Sh X k} {E : X → ModuleCat.{u} k}
    (β : ∀ x : X, (stF x).obj A ⟶ E x) (x : X) :
    skyToHom (homToSky β) x = β x := by
  apply TopCat.Presheaf.stalk_hom_ext A.obj
  intro U hx
  ext s
  exact germ_skyToHom (homToSky β) U x hx s

private lemma homToSky_skyToHom {A : Sh X k} {E : X → ModuleCat.{u} k}
    (α : A ⟶ skyProd E) :
    homToSky (skyToHom α) = α := by
  apply Sheaf.hom_ext; ext U s; funext y
  exact germ_skyToHom α U.unop y.1 y.2 s

private lemma sky_hom_ext {A : Sh X k} {E : X → ModuleCat.{u} k}
    {α β : A ⟶ skyProd E} (h : ∀ x : X, skyToHom α x = skyToHom β x) : α = β := by
  rw [← homToSky_skyToHom α, ← homToSky_skyToHom β, funext h]

private lemma skyToHom_comp {A' A : Sh X k} {E : X → ModuleCat.{u} k}
    (f : A' ⟶ A) (α : A ⟶ skyProd E) (x : X) :
    skyToHom (f ≫ α) x = (stF x).map f ≫ skyToHom α x := by
  apply TopCat.Presheaf.stalk_hom_ext A'.obj
  intro U hx
  ext s
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply U (x : TopCat.of X) hx f.hom s
  exact (germ_skyToHom (f ≫ α) U x hx s).trans
    ((germ_skyToHom α U x hx (f.hom.app (op U) s)).symm.trans (congrArg (skyToHom α x) hg.symm))

private lemma skyToHom_zero {A : Sh X k} {E : X → ModuleCat.{u} k} (x : X) :
    skyToHom (0 : A ⟶ skyProd E) x = 0 := by
  apply TopCat.Presheaf.stalk_hom_ext A.obj; intro U hx; ext s
  exact germ_skyToHom (0 : A ⟶ skyProd E) U x hx s

private noncomputable def ptLiftHom {B : Sh X k} {x : X} {M : ModuleCat.{u} k}
    (u : (stF x).obj B ⟶ M) (y : X) :
    (stF y).obj B ⟶ ModuleCat.of k (PLift (y = x) → M) :=
  ModuleCat.ofHom
    { toFun := fun b h => ((eqToHom (by rw [h.down]) : (stF y).obj B ⟶ (stF x).obj B) ≫ u).hom b
      map_add' := fun b₁ b₂ => by funext h; exact map_add _ b₁ b₂
      map_smul' := fun r b => by funext h; exact map_smul _ r b }

/-- Elementary proof that `stF x` preserves cokernels (via `skyProd` adjunction). -/
private noncomputable def stalkCokernelDesc {A B : Sh X k} (f : A ⟶ B) (x : X)
    {M : ModuleCat.{u} k} (g : (stF x).obj B ⟶ M)
    (hg : (stF x).map f ≫ g = 0) :
    (stF x).obj (cokernel f) ⟶ M :=
  skyToHom (cokernel.desc f (homToSky (ptLiftHom g)) (by
    apply sky_hom_ext; intro y
    rw [skyToHom_comp, skyToHom_homToSky, skyToHom_zero]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; funext ⟨h⟩; subst h
    change ((stF y).map f ≫ g) b = 0
    rw [hg]; rfl)) x ≫
    ModuleCat.ofHom
      { toFun := fun φ => φ ⟨rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

private lemma stalkCokernel_fac {A B : Sh X k} (f : A ⟶ B) (x : X)
    {M : ModuleCat.{u} k} (g : (stF x).obj B ⟶ M) (hg : (stF x).map f ≫ g = 0) :
    (stF x).map (cokernel.π f) ≫ stalkCokernelDesc f x g hg = g := by
  dsimp only [stalkCokernelDesc]
  rw [← Category.assoc, ← skyToHom_comp, cokernel.π_desc, skyToHom_homToSky]
  ext b; rfl

private lemma stalkCokernel_epi {A B : Sh X k} (f : A ⟶ B) (x : X)
    {M : ModuleCat.{u} k} {u₁ u₂ : (stF x).obj (cokernel f) ⟶ M}
    (h : (stF x).map (cokernel.π f) ≫ u₁ = (stF x).map (cokernel.π f) ≫ u₂) :
    u₁ = u₂ := by
  have hpi : cokernel.π f ≫ homToSky (ptLiftHom u₁) =
      cokernel.π f ≫ homToSky (ptLiftHom u₂) := by
    apply sky_hom_ext; intro y
    rw [skyToHom_comp, skyToHom_comp, skyToHom_homToSky, skyToHom_homToSky]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro b; funext ⟨hy⟩; subst hy
    change ((stF y).map (cokernel.π f) ≫ u₁) b = ((stF y).map (cokernel.π f) ≫ u₂) b
    rw [h]
  have hx := congrArg (fun α => skyToHom α x) ((cancel_epi (cokernel.π f)).mp hpi)
  rw [skyToHom_homToSky, skyToHom_homToSky] at hx
  ext c
  exact congrFun (ConcreteCategory.congr_hom hx c) ⟨rfl⟩

/-- Degree-0 Godement functor `F ↦ (U ↦ ∏_{x ∈ U} F_x)`. -/
private noncomputable def god0Obj (F : Sh X k) : Sh X k :=
  skyProd (fun x => (stF x).obj F)

private noncomputable def god0To {A F : Sh X k} (α : A ⟶ god0Obj F) (x : X) :
    (stF x).obj A ⟶ (stF x).obj F := skyToHom α x

private noncomputable def toGod0 {A F : Sh X k}
    (β : ∀ x : X, (stF x).obj A ⟶ (stF x).obj F) : A ⟶ god0Obj F := homToSky β

private lemma god0To_toGod0 {A F : Sh X k}
    (β : ∀ x : X, (stF x).obj A ⟶ (stF x).obj F) (x : X) :
    god0To (toGod0 β) x = β x := skyToHom_homToSky β x

private lemma god0_ext {A F : Sh X k} {α β : A ⟶ god0Obj F}
    (h : ∀ x : X, god0To α x = god0To β x) : α = β := sky_hom_ext h

private lemma god0To_comp {A' A F : Sh X k} (f : A' ⟶ A) (α : A ⟶ god0Obj F) (x : X) :
    god0To (f ≫ α) x = (stF x).map f ≫ god0To α x := skyToHom_comp f α x

private lemma god0To_zero {A F : Sh X k} (x : X) :
    god0To (0 : A ⟶ god0Obj F) x = 0 := skyToHom_zero x

private noncomputable def godEta (F : Sh X k) : F ⟶ god0Obj F :=
  toGod0 (fun x => 𝟙 ((stF x).obj F))

private noncomputable def god0Map {F G : Sh X k} (f : F ⟶ G) : god0Obj F ⟶ god0Obj G :=
  toGod0 (fun x => god0To (𝟙 (god0Obj F)) x ≫ (stF x).map f)

private lemma god0Map_comp {F G H : Sh X k} (f : F ⟶ G) (g : G ⟶ H) :
    god0Map (f ≫ g) = god0Map f ≫ god0Map g := by
  apply god0_ext; intro x
  dsimp only [god0Map]
  rw [god0To_toGod0, god0To_comp, god0To_toGod0, (stF x).map_comp, ← Category.assoc,
    ← Category.assoc, ← god0To_comp, Category.comp_id, god0To_toGod0]

private lemma god0Map_zero (F G : Sh X k) : god0Map (0 : F ⟶ G) = 0 := by
  apply god0_ext; intro x
  dsimp only [god0Map]
  rw [god0To_toGod0, god0To_zero, (stF x).map_zero, comp_zero]

private lemma godEta_naturality {F G : Sh X k} (f : F ⟶ G) :
    f ≫ godEta G = godEta F ≫ god0Map f := by
  apply god0_ext; intro x
  dsimp only [godEta, god0Map]
  rw [god0To_comp, god0To_toGod0, Category.comp_id, god0To_comp, god0To_toGod0,
    ← Category.assoc, ← god0To_comp, Category.comp_id, god0To_toGod0, Category.id_comp]

private noncomputable def godRetCocone (F : Sh X k) (x : X) :
    Cocone ((OpenNhds.inclusion (x : TopCat.of X)).op ⋙ (god0Obj F).obj) where
  pt := (stF x).obj F
  ι :=
    { app := fun U => ModuleCat.ofHom
        { toFun := fun s => s ⟨x, U.unop.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun {_ _} _ => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; rfl }

/-- Canonical stalk retraction `r_{F, x} : (god0 F)_x ⟶ F_x` splitting `(godEta F)_x`. -/
private noncomputable def godRet (F : Sh X k) (x : X) :
    (stF x).obj (god0Obj F) ⟶ (stF x).obj F :=
  show colimit ((OpenNhds.inclusion (x : TopCat.of X)).op ⋙ (god0Obj F).obj) ⟶ (stF x).obj F from
    colimit.desc ((OpenNhds.inclusion (x : TopCat.of X)).op ⋙ (god0Obj F).obj) (godRetCocone F x)

private lemma godEta_godRet (F : Sh X k) (x : X) :
    (stF x).map (godEta F) ≫ godRet F x = 𝟙 ((stF x).obj F) := by
  apply TopCat.Presheaf.stalk_hom_ext F.obj; intro U hx; ext s
  let U₀ : (OpenNhds (x : TopCat.of X))ᵒᵖ := op ⟨U, hx⟩
  have hg := TopCat.Presheaf.stalkFunctor_map_germ_apply U (x : TopCat.of X) hx (godEta F).hom s
  exact (congrArg (godRet F x) hg).trans
    (ConcreteCategory.congr_hom (colimit.ι_desc (godRetCocone F x) U₀)
      ((godEta F).hom.app (op U) s))

/-- Iterated cosyzygy sheaves `Z^q(F)` of the canonical Godement resolution. -/
private noncomputable def godZ : ℕ → Sh X k → Sh X k
  | 0, F => F
  | q + 1, F => cokernel (godEta (godZ q F))

private noncomputable def godPi (q : ℕ) (F : Sh X k) : god0Obj (godZ q F) ⟶ godZ (q + 1) F :=
  cokernel.π (godEta (godZ q F))

private noncomputable def godD (q : ℕ) (F : Sh X k) :
    god0Obj (godZ q F) ⟶ god0Obj (godZ (q + 1) F) :=
  godPi q F ≫ godEta (godZ (q + 1) F)

private lemma godEta_godD (F : Sh X k) : godEta F ≫ godD 0 F = 0 := by
  have h0 : godEta (godZ 0 F) ≫ godPi 0 F = 0 := cokernel.condition _
  exact (Category.assoc (godEta (godZ 0 F)) (godPi 0 F) (godEta (godZ 1 F))).symm.trans
    ((congrArg (· ≫ godEta (godZ 1 F)) h0).trans (zero_comp (f := godEta (godZ 1 F))))

private lemma godD_godD (q : ℕ) (F : Sh X k) : godD q F ≫ godD (q + 1) F = 0 := by
  have h0 : godEta (godZ (q + 1) F) ≫ godPi (q + 1) F = 0 := cokernel.condition _
  have h1 : godEta (godZ (q + 1) F) ≫ godD (q + 1) F = 0 :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h0).trans zero_comp)
  exact (Category.assoc (godPi q F) (godEta (godZ (q + 1) F)) (godD (q + 1) F)).trans
    ((congrArg (godPi q F ≫ ·) h1).trans comp_zero)

private noncomputable def godZMap : ∀ (q : ℕ) {F G : Sh X k}, (F ⟶ G) → (godZ q F ⟶ godZ q G)
  | 0, _, _, f => f
  | q + 1, F, G, f =>
    cokernel.desc (godEta (godZ q F))
      (god0Map (godZMap q f) ≫ godPi q G)
      (by rw [← Category.assoc, ← godEta_naturality, Category.assoc];
          exact (congrArg _ (cokernel.condition _)).trans comp_zero)

private noncomputable def godCMap (q : ℕ) {F G : Sh X k} (f : F ⟶ G) :
    god0Obj (godZ q F) ⟶ god0Obj (godZ q G) :=
  god0Map (godZMap q f)

private lemma godPi_godZMap (q : ℕ) {F G : Sh X k} (f : F ⟶ G) :
    godPi q F ≫ godZMap (q + 1) f = godCMap q f ≫ godPi q G :=
  cokernel.π_desc _ _ _

private lemma godZMap_comp : ∀ (q : ℕ) {F G H : Sh X k} (f : F ⟶ G) (g : G ⟶ H),
    godZMap q (f ≫ g) = godZMap q f ≫ godZMap q g
  | 0, _, _, _, _, _ => rfl
  | q + 1, _, _, _, f, g => by
    apply coequalizer.hom_ext
    change godPi q _ ≫ godZMap (q + 1) (f ≫ g) = godPi q _ ≫ godZMap (q + 1) f ≫ godZMap (q + 1) g
    rw [godPi_godZMap, ← Category.assoc, godPi_godZMap, Category.assoc, godPi_godZMap,
      ← Category.assoc]
    exact congrArg (· ≫ godPi q _)
      ((congrArg god0Map (godZMap_comp q f g)).trans (god0Map_comp _ _))

private lemma godZMap_zero : ∀ (q : ℕ) (F G : Sh X k), godZMap q (0 : F ⟶ G) = 0
  | 0, _, _ => rfl
  | q + 1, F, G => by
    apply coequalizer.hom_ext
    change godPi q F ≫ godZMap (q + 1) (0 : F ⟶ G) = godPi q F ≫ 0
    have hz : godCMap q (0 : F ⟶ G) = 0 :=
      (congrArg god0Map (godZMap_zero q F G)).trans (god0Map_zero _ _)
    rw [godPi_godZMap, hz, zero_comp, comp_zero]

private lemma godCMap_comp (q : ℕ) {F G H : Sh X k} (f : F ⟶ G) (g : G ⟶ H) :
    godCMap q (f ≫ g) = godCMap q f ≫ godCMap q g :=
  (congrArg god0Map (godZMap_comp q f g)).trans (god0Map_comp _ _)

private lemma godCMap_zero (q : ℕ) (F G : Sh X k) : godCMap q (0 : F ⟶ G) = 0 :=
  (congrArg god0Map (godZMap_zero q F G)).trans (god0Map_zero _ _)

private lemma godCMap_godD (q : ℕ) {F G : Sh X k} (f : F ⟶ G) :
    godCMap q f ≫ godD q G = godD q F ≫ godCMap (q + 1) f := by
  dsimp only [godD]
  rw [← Category.assoc, ← godPi_godZMap, Category.assoc, godEta_naturality, Category.assoc]; rfl

/-- Stalkwise contracting homotopy of the augmented Godement resolution `0 → F → C⁰(F) → ⋯`. -/
private noncomputable def godSigma (q : ℕ) (F : Sh X k) (x : X) :
    (stF x).obj (godZ (q + 1) F) ⟶ (stF x).obj (god0Obj (godZ q F)) :=
  stalkCokernelDesc (godEta (godZ q F)) x
    (𝟙 _ - godRet (godZ q F) x ≫ (stF x).map (godEta (godZ q F)))
    (by rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, godEta_godRet,
          Category.id_comp, sub_self])

private lemma godPi_godSigma (q : ℕ) (F : Sh X k) (x : X) :
    (stF x).map (godPi q F) ≫ godSigma q F x =
      𝟙 _ - godRet (godZ q F) x ≫ (stF x).map (godEta (godZ q F)) :=
  stalkCokernel_fac _ _ _ _

private lemma godSigma_godPi (q : ℕ) (F : Sh X k) (x : X) :
    godSigma q F x ≫ (stF x).map (godPi q F) = 𝟙 _ := by
  apply stalkCokernel_epi (godEta (godZ q F)) x
  change (stF x).map (godPi q F) ≫ godSigma q F x ≫ (stF x).map (godPi q F) =
    (stF x).map (godPi q F) ≫ 𝟙 _
  rw [Category.comp_id, ← Category.assoc, godPi_godSigma, Preadditive.sub_comp, Category.id_comp,
    Category.assoc, ← (stF x).map_comp, show godEta (godZ q F) ≫ godPi q F = 0 from
      cokernel.condition _, (stF x).map_zero, comp_zero, sub_zero]

private noncomputable def godK (q : ℕ) (F : Sh X k) (x : X) :
    (stF x).obj (god0Obj (godZ (q + 1) F)) ⟶ (stF x).obj (god0Obj (godZ q F)) :=
  godRet (godZ (q + 1) F) x ≫ godSigma q F x

private lemma godD_godK (q : ℕ) (F : Sh X k) (x : X) :
    (stF x).map (godD q F) ≫ godK q F x =
      𝟙 _ - godRet (godZ q F) x ≫ (stF x).map (godEta (godZ q F)) := by
  dsimp only [godD, godK]
  rw [(stF x).map_comp, Category.assoc, ← Category.assoc _ (godRet _ x), godEta_godRet,
    Category.id_comp, godPi_godSigma]

private lemma godRet_add_godD_godK (F : Sh X k) (x : X) :
    godRet (godZ 0 F) x ≫ (stF x).map (godEta (godZ 0 F)) +
      (stF x).map (godD 0 F) ≫ godK 0 F x = 𝟙 ((stF x).obj (god0Obj (godZ 0 F))) :=
  (congrArg _ (godD_godK 0 F x)).trans (add_sub_cancel _ _)

private lemma godK_godD_add (q : ℕ) (F : Sh X k) (x : X) :
    godK q F x ≫ (stF x).map (godD q F) +
      (stF x).map (godD (q + 1) F) ≫ godK (q + 1) F x =
        𝟙 ((stF x).obj (god0Obj (godZ (q + 1) F))) := by
  have h1 : godK q F x ≫ (stF x).map (godD q F) =
      godRet (godZ (q + 1) F) x ≫ (stF x).map (godEta (godZ (q + 1) F)) := by
    dsimp only [godD, godK]
    rw [(stF x).map_comp, Category.assoc, ← Category.assoc (godSigma q F x), godSigma_godPi,
      Category.id_comp]
  rw [h1, godD_godK (q + 1) F x, add_sub_cancel]

private noncomputable abbrev godC (q : ℕ) (F : Sh X k) : Sh X k :=
  god0Obj (godZ q F)

/-! ### Bounded-below Godement totalization -/

private noncomputable def totFib (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ) (x : X) :
    ModuleCat.{u} k :=
  ModuleCat.of k (∀ p : Finset.Icc n₀ n, (stF x).obj (godZ (n - p.1).toNat (G.X p.1)))

private noncomputable def totObj (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ) : Sh X k :=
  skyProd (totFib n₀ G n)

private noncomputable def totTo {A : Sh X k} {n₀ : ℤ} {G : CochainComplex (Sh X k) ℤ} {n : ℤ}
    (α : A ⟶ totObj n₀ G n) (x : X) : (stF x).obj A ⟶ totFib n₀ G n x := skyToHom α x

private noncomputable def toTot {A : Sh X k} {n₀ : ℤ} {G : CochainComplex (Sh X k) ℤ} {n : ℤ}
    (β : ∀ x : X, (stF x).obj A ⟶ totFib n₀ G n x) : A ⟶ totObj n₀ G n := homToSky β

private lemma totTo_toTot {A : Sh X k} {n₀ : ℤ} {G : CochainComplex (Sh X k) ℤ} {n : ℤ}
    (β : ∀ x : X, (stF x).obj A ⟶ totFib n₀ G n x) (x : X) :
    totTo (toTot β) x = β x := skyToHom_homToSky β x

private lemma tot_ext {A : Sh X k} {n₀ : ℤ} {G : CochainComplex (Sh X k) ℤ} {n : ℤ}
    {α β : A ⟶ totObj n₀ G n} (h : ∀ x : X, totTo α x = totTo β x) : α = β := sky_hom_ext h

private lemma totTo_comp {A' A : Sh X k} {n₀ : ℤ} {G : CochainComplex (Sh X k) ℤ} {n : ℤ}
    (f : A' ⟶ A) (α : A ⟶ totObj n₀ G n) (x : X) :
    totTo (f ≫ α) x = (stF x).map f ≫ totTo α x := skyToHom_comp f α x

private lemma totTo_zero {A : Sh X k} {n₀ : ℤ} {G : CochainComplex (Sh X k) ℤ} {n : ℤ} (x : X) :
    totTo (0 : A ⟶ totObj n₀ G n) x = 0 := skyToHom_zero x

private noncomputable def godCTo {A : Sh X k} {q : ℕ} {F : Sh X k}
    (α : A ⟶ godC q F) (x : X) : (stF x).obj A ⟶ (stF x).obj (godZ q F) := god0To α x

private noncomputable def toGodC {A : Sh X k} {q : ℕ} {F : Sh X k}
    (β : ∀ x : X, (stF x).obj A ⟶ (stF x).obj (godZ q F)) : A ⟶ godC q F := toGod0 β

private lemma godCTo_toGodC {A : Sh X k} {q : ℕ} {F : Sh X k}
    (β : ∀ x : X, (stF x).obj A ⟶ (stF x).obj (godZ q F)) (x : X) :
    godCTo (toGodC β) x = β x := god0To_toGod0 β x

private lemma godC_ext {A : Sh X k} {q : ℕ} {F : Sh X k} {α β : A ⟶ godC q F}
    (h : ∀ x : X, godCTo α x = godCTo β x) : α = β := god0_ext h

private lemma godCTo_comp {A' A : Sh X k} {q : ℕ} {F : Sh X k}
    (f : A' ⟶ A) (α : A ⟶ godC q F) (x : X) :
    godCTo (f ≫ α) x = (stF x).map f ≫ godCTo α x := god0To_comp f α x

private lemma godCTo_zero {A : Sh X k} {q : ℕ} {F : Sh X k} (x : X) :
    godCTo (0 : A ⟶ godC q F) x = 0 := god0To_zero x

private lemma isZero_totObj (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) {n : ℤ} (hn : n < n₀) :
    IsZero (totObj n₀ G n) := by
  rw [IsZero.iff_id_eq_zero]
  apply tot_ext; intro x
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro s; funext ⟨p, hp⟩
  simp only [Finset.mem_Icc] at hp; omega

private noncomputable def totEvalHom (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ) (x : X)
    (p : Finset.Icc n₀ n) : totFib n₀ G n x ⟶ (stF x).obj (godZ (n - p.1).toNat (G.X p.1)) :=
  ModuleCat.ofHom
    { toFun := fun φ => φ p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def totSingleHom (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ) (x : X)
    (p : Finset.Icc n₀ n) : (stF x).obj (godZ (n - p.1).toNat (G.X p.1)) ⟶ totFib n₀ G n x :=
  let castPQ : ∀ (q : Finset.Icc n₀ n), q = p →
      ((stF x).obj (godZ (n - p.1).toNat (G.X p.1)) ⟶
        (stF x).obj (godZ (n - q.1).toNat (G.X q.1))) := fun _ h => eqToHom (by rw [h])
  ModuleCat.ofHom
    { toFun := fun v q => if h : q = p then (castPQ q h).hom v else 0
      map_add' := fun v₁ v₂ => by
        funext q
        change (if h : q = p then (castPQ q h).hom (v₁ + v₂) else 0) =
          (if h : q = p then (castPQ q h).hom v₁ else 0) +
            (if h : q = p then (castPQ q h).hom v₂ else 0)
        split_ifs with h
        · exact (castPQ q h).hom.map_add v₁ v₂
        · exact (zero_add 0).symm
      map_smul' := fun r v => by
        funext q
        change (if h : q = p then (castPQ q h).hom (r • v) else 0) =
          r • (if h : q = p then (castPQ q h).hom v else 0)
        split_ifs with h
        · exact (castPQ q h).hom.map_smul r v
        · exact (smul_zero r).symm }

private noncomputable def totProj (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ)
    (p : Finset.Icc n₀ n) : totObj n₀ G n ⟶ godC (n - p.1).toNat (G.X p.1) :=
  toGodC fun x => totTo (𝟙 (totObj n₀ G n)) x ≫ totEvalHom n₀ G n x p

private noncomputable def totIncl (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ)
    (p : Finset.Icc n₀ n) : godC (n - p.1).toNat (G.X p.1) ⟶ totObj n₀ G n :=
  toTot fun x => godCTo (𝟙 (godC (n - p.1).toNat (G.X p.1))) x ≫ totSingleHom n₀ G n x p

private lemma totIncl_totProj_self (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ)
    (p : Finset.Icc n₀ n) :
    totIncl n₀ G n p ≫ totProj n₀ G n p = 𝟙 _ := by
  apply godC_ext; intro x
  dsimp only [totProj, totIncl]
  rw [godCTo_comp, godCTo_toGodC, ← Category.assoc, ← totTo_comp, Category.comp_id,
    totTo_toTot, Category.assoc]
  have h1 : totSingleHom n₀ G n x p ≫ totEvalHom n₀ G n x p = 𝟙 _ := by
    ext v
    change (if h : p = p then _ else 0) = v
    rw [dif_pos rfl]; dsimp only; rw [eqToHom_refl]; rfl
  rw [h1, Category.comp_id]

private lemma totIncl_totProj_ne (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ)
    {p q : Finset.Icc n₀ n} (h : p ≠ q) :
    totIncl n₀ G n p ≫ totProj n₀ G n q = 0 := by
  apply godC_ext; intro x
  dsimp only [totProj, totIncl]
  rw [godCTo_zero, godCTo_comp, godCTo_toGodC, ← Category.assoc, ← totTo_comp, Category.comp_id,
    totTo_toTot, Category.assoc]
  have h0 : totSingleHom n₀ G n x p ≫ totEvalHom n₀ G n x q = 0 := by
    ext v
    change (if h' : q = p then _ else 0) = 0
    exact dif_neg (Ne.symm h)
  rw [h0, comp_zero]

private lemma sum_totProj_totIncl (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ) :
    ∑ p : Finset.Icc n₀ n, totProj n₀ G n p ≫ totIncl n₀ G n p = 𝟙 (totObj n₀ G n) := by
  apply tot_ext; intro x
  have hadd : ∀ α β : totObj n₀ G n ⟶ totObj n₀ G n,
      totTo (α + β) x = totTo α x + totTo β x := fun α β => by
    apply TopCat.Presheaf.stalk_hom_ext (totObj n₀ G n).obj; intro U hx; ext u
    exact (germ_skyToHom (E := totFib n₀ G n) (α + β) U x hx u).trans
      (congrArg₂ (· + ·) (germ_skyToHom (E := totFib n₀ G n) α U x hx u).symm
        (germ_skyToHom (E := totFib n₀ G n) β U x hx u).symm)
  have hsum : ∀ (s : Finset (Finset.Icc n₀ n))
      (f : Finset.Icc n₀ n → (totObj n₀ G n ⟶ totObj n₀ G n)),
      totTo (∑ p ∈ s, f p) x = ∑ p ∈ s, totTo (f p) x := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, totTo_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  rw [hsum]
  have hterm : ∀ p : Finset.Icc n₀ n,
      totTo (totProj n₀ G n p ≫ totIncl n₀ G n p) x =
        totTo (𝟙 (totObj n₀ G n)) x ≫ totEvalHom n₀ G n x p ≫ totSingleHom n₀ G n x p :=
    fun p => by
      dsimp only [totIncl, totProj]
      rw [totTo_comp, totTo_toTot, ← Category.assoc, ← godCTo_comp, Category.comp_id,
        godCTo_toGodC, Category.assoc]
  simp_rw [hterm, ← Preadditive.comp_sum]
  have hid : ∑ p : Finset.Icc n₀ n, totEvalHom n₀ G n x p ≫ totSingleHom n₀ G n x p = 𝟙 _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro φ; funext q
    have hev : ∀ (s : Finset (Finset.Icc n₀ n))
        (g : Finset.Icc n₀ n → (totFib n₀ G n x ⟶ totFib n₀ G n x)),
        (∑ p ∈ s, g p).hom φ q = ∑ p ∈ s, (g p).hom φ q := fun s g => by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
    rw [hev]
    have heq : ∀ p : Finset.Icc n₀ n,
        (totEvalHom n₀ G n x p ≫ totSingleHom n₀ G n x p).hom φ q =
          if h : q = p then
            (eqToHom (by rw [h]) :
              (stF x).obj (godZ (n - p.1).toNat (G.X p.1)) ⟶
                (stF x).obj (godZ (n - q.1).toNat (G.X q.1))).hom (φ p)
          else 0 := fun _ => rfl
    simp_rw [heq]
    rw [Finset.sum_eq_single q (fun p _ hp => dif_neg hp.symm)
      (fun hc => absurd (Finset.mem_univ q) hc), dif_pos rfl, eqToHom_refl]; rfl
  rw [hid, Category.comp_id]

private noncomputable def totStep (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ) :
    totObj n₀ G n ⟶ totObj n₀ G (n + 1) :=
  ∑ p : Finset.Icc n₀ n,
    have hp := Finset.mem_Icc.mp p.2
    let pH : Finset.Icc n₀ (n + 1) := ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    let pV : Finset.Icc n₀ (n + 1) := ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1, by omega⟩⟩
    have eqH : (n - p.1).toNat = (n + 1 - pH.1).toNat := by dsimp [pH]; omega
    have eqV : (n - p.1).toNat + 1 = (n + 1 - pV.1).toNat := by dsimp [pV]; omega
    totProj n₀ G n p ≫
      ((godCMap (n - p.1).toNat (G.d p.1 (p.1 + 1)) ≫
          eqToHom (by rw [eqH]) ≫ totIncl n₀ G (n + 1) pH) +
        zsign p.1 •
          (godD (n - p.1).toNat (G.X p.1) ≫
            eqToHom (by rw [eqV]) ≫ totIncl n₀ G (n + 1) pV))

private lemma totIncl_totStep (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ)
    (p : Finset.Icc n₀ n) :
    totIncl n₀ G n p ≫ totStep n₀ G n =
      let hp := Finset.mem_Icc.mp p.2
      let pH : Finset.Icc n₀ (n + 1) := ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let pV : Finset.Icc n₀ (n + 1) := ⟨p.1, Finset.mem_Icc.mpr ⟨hp.1, by omega⟩⟩
      (godCMap (n - p.1).toNat (G.d p.1 (p.1 + 1)) ≫
          eqToHom (by congr 2; dsimp [pH]; omega) ≫ totIncl n₀ G (n + 1) pH) +
        zsign p.1 •
          (godD (n - p.1).toNat (G.X p.1) ≫
            eqToHom (by congr 2; dsimp [pV]; omega) ≫ totIncl n₀ G (n + 1) pV) := by
  simp only [totStep, Preadditive.comp_sum, ← Category.assoc]
  rw [Finset.sum_eq_single p]
  · rw [totIncl_totProj_self, Category.id_comp]
  · intro q _ hqp
    rw [totIncl_totProj_ne n₀ G n hqp.symm, zero_comp]
  · intro h; exact absurd (Finset.mem_univ p) h

private lemma eqToHom_godCMap {q₁ q₂ : ℕ} (hq : q₁ = q₂) {F H : Sh X k} (f : F ⟶ H) :
    (eqToHom (by rw [hq]) : godC q₁ F ⟶ godC q₂ F) ≫ godCMap q₂ f =
      godCMap q₁ f ≫ eqToHom (by rw [hq]) := by subst hq; simp

private lemma eqToHom_godD {q₁ q₂ : ℕ} (hq : q₁ = q₂) (F : Sh X k) :
    (eqToHom (by rw [hq]) : godC q₁ F ⟶ godC q₂ F) ≫ godD q₂ F =
      godD q₁ F ≫ eqToHom (by rw [hq]) := by subst hq; simp

private lemma totStep_comp (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (n : ℤ) :
    totStep n₀ G n ≫ totStep n₀ G (n + 1) = 0 := by
  rw [← Category.id_comp (totStep n₀ G n ≫ _), ← sum_totProj_totIncl n₀ G n,
    Preadditive.sum_comp]
  apply Finset.sum_eq_zero; intro p _
  have hp := Finset.mem_Icc.mp p.2
  rw [Category.assoc, ← Category.assoc (totIncl n₀ G n p), totIncl_totStep,
    Preadditive.add_comp, Preadditive.zsmul_comp, Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, totIncl_totStep, totIncl_totStep]
  simp only [Preadditive.comp_add, Preadditive.comp_zsmul, ← Category.assoc]
  -- Four terms: HH = 0, VV = 0, HV + VH = 0!
  have hHH : godCMap (n - p.1).toNat (G.d p.1 (p.1 + 1)) ≫
      (eqToHom (by congr 2; omega) :
        godC (n - p.1).toNat (G.X (p.1 + 1)) ⟶ godC (n + 1 - (p.1 + 1)).toNat (G.X (p.1 + 1))) ≫
      godCMap (n + 1 - (p.1 + 1)).toNat (G.d (p.1 + 1) (p.1 + 1 + 1)) = 0 := by
    rw [eqToHom_godCMap (by omega), ← Category.assoc, ← godCMap_comp,
      G.d_comp_d, godCMap_zero, zero_comp]
  have hVV : godD (n - p.1).toNat (G.X p.1) ≫
      (eqToHom (by congr 2; omega) :
        godC ((n - p.1).toNat + 1) (G.X p.1) ⟶ godC (n + 1 - p.1).toNat (G.X p.1)) ≫
      godD (n + 1 - p.1).toNat (G.X p.1) = 0 := by
    rw [eqToHom_godD (by omega), ← Category.assoc, godD_godD, zero_comp]
  have hHV : godCMap (n - p.1).toNat (G.d p.1 (p.1 + 1)) ≫
      (eqToHom (by congr 2; omega) :
        godC (n - p.1).toNat (G.X (p.1 + 1)) ⟶ godC (n + 1 - (p.1 + 1)).toNat (G.X (p.1 + 1))) ≫
      godD (n + 1 - (p.1 + 1)).toNat (G.X (p.1 + 1)) ≫
      (eqToHom (by congr 2; omega) :
        godC ((n + 1 - (p.1 + 1)).toNat + 1) (G.X (p.1 + 1)) ⟶
          godC (n + 1 + 1 - (p.1 + 1)).toNat (G.X (p.1 + 1))) =
      godD (n - p.1).toNat (G.X p.1) ≫
      (eqToHom (by congr 2; omega) :
        godC ((n - p.1).toNat + 1) (G.X p.1) ⟶ godC (n + 1 - p.1).toNat (G.X p.1)) ≫
      godCMap (n + 1 - p.1).toNat (G.d p.1 (p.1 + 1)) ≫
      (eqToHom (by congr 2; omega) :
        godC (n + 1 - p.1).toNat (G.X (p.1 + 1)) ⟶
          godC (n + 1 + 1 - (p.1 + 1)).toNat (G.X (p.1 + 1))) := by
    rw [← Category.assoc (eqToHom _), eqToHom_godD (by omega), Category.assoc (godD _ _),
      eqToHom_trans, ← Category.assoc (godCMap _ _), godCMap_godD,
      ← Category.assoc (eqToHom _), eqToHom_godCMap (by omega),
      Category.assoc (godCMap _ _), eqToHom_trans, Category.assoc]
  simp only [Category.assoc] at hHH hVV hHV ⊢
  rw [reassoc_of% hHH, zero_comp, comp_zero, zero_add,
    reassoc_of% hVV, zero_comp, comp_zero, smul_zero, add_zero]
  have hcross := congrArg (fun u => totProj n₀ G n p ≫ u ≫ totIncl n₀ G (n + 1 + 1)
    ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) hHV
  simp only [Category.assoc] at hcross
  rw [hcross, ← add_zsmul, zsign_add_one, neg_add_cancel, zero_zsmul]

/-- The bounded-below Godement total complex `T(G)`. -/
private noncomputable def totComplex (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) :
    CochainComplex (Sh X k) ℤ where
  X n := totObj n₀ G n
  d i j := if h : i + 1 = j then totStep n₀ G i ≫ eqToHom (by rw [h]) else 0
  shape _ _ h := dif_neg h
  d_comp_d' i j m hij hjm := by
    subst hij; subst hjm
    simp only [dif_pos rfl, eqToHom_refl, Category.comp_id, totStep_comp]

/-- Canonical cochain map `ι : G ⟶ T(G)`. -/
private noncomputable def totIota (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    (hG : ∀ n < n₀, IsZero (G.X n)) : G ⟶ totComplex n₀ G where
  f n := if hn : n₀ ≤ n then
      godEta (G.X n) ≫
        (eqToHom (by dsimp only [godC]; rw [show (n - n).toNat = 0 by omega]; rfl) :
          god0Obj (G.X n) ⟶ godC (n - n).toNat (G.X n)) ≫
        totIncl n₀ G n ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
    else 0
  comm' i j hij := by
    subst hij
    by_cases hi : n₀ ≤ i
    · have hi1 : n₀ ≤ i + 1 := by omega
      have hd : (totComplex n₀ G).d i (i + 1) = totStep n₀ G i := by
        change (if h : i + 1 = i + 1 then totStep n₀ G i ≫ eqToHom _ else 0) = _
        rw [dif_pos rfl, eqToHom_refl, Category.comp_id]
      let eL : god0Obj (G.X i) ⟶ godC (i - i).toNat (G.X i) :=
        eqToHom (by dsimp only [godC]; rw [show (i - i).toNat = 0 by omega]; rfl)
      let eR : god0Obj (G.X (i + 1)) ⟶ godC (i + 1 - (i + 1)).toNat (G.X (i + 1)) :=
        eqToHom (by dsimp only [godC]; rw [show (i + 1 - (i + 1)).toNat = 0 by omega]; rfl)
      let pL : Finset.Icc n₀ i := ⟨i, Finset.mem_Icc.mpr ⟨hi, le_rfl⟩⟩
      let pR : Finset.Icc n₀ (i + 1) := ⟨i + 1, Finset.mem_Icc.mpr ⟨hi1, le_rfl⟩⟩
      have hstep : (godEta (G.X i) ≫ eL ≫ totIncl n₀ G i pL) ≫ totStep n₀ G i =
          G.d i (i + 1) ≫ godEta (G.X (i + 1)) ≫ eR ≫ totIncl n₀ G (i + 1) pR := by
        rw [Category.assoc, Category.assoc, totIncl_totStep,
          Preadditive.comp_add, Preadditive.comp_zsmul]
        have hH : eL ≫ godCMap (i - i).toNat (G.d i (i + 1)) =
            god0Map (G.d i (i + 1)) ≫
              (eqToHom (by dsimp only [godC]; rw [show (i - i).toNat = 0 by omega]; rfl) :
                god0Obj (G.X (i + 1)) ⟶ godC (i - i).toNat (G.X (i + 1))) :=
          eqToHom_godCMap (q₁ := 0) (q₂ := (i - i).toNat) (by omega) (G.d i (i + 1))
        have hV : eL ≫ godD (i - i).toNat (G.X i) =
            godD 0 (G.X i) ≫
              (eqToHom (by dsimp only [godC]; rw [show (i - i).toNat = 0 by omega]) :
                godC 1 (G.X i) ⟶ godC ((i - i).toNat + 1) (G.X i)) :=
          eqToHom_godD (q₁ := 0) (q₂ := (i - i).toNat) (by omega) (G.X i)
        have h1 : godEta (G.X i) ≫ (eL ≫ godCMap (i - i).toNat (G.d i (i + 1))) ≫
              (eqToHom (by rw [show (i - i).toNat = (i + 1 - (pL.1 + 1)).toNat by
                dsimp only [pL]; omega]) :
                godC (i - i).toNat (G.X (i + 1)) ⟶ godC (i + 1 - (pL.1 + 1)).toNat (G.X (i + 1))) ≫
              totIncl n₀ G (i + 1) ⟨pL.1 + 1,
                Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp pL.2).1; omega,
                  by have := (Finset.mem_Icc.mp pL.2).2; omega⟩⟩ =
            G.d i (i + 1) ≫ godEta (G.X (i + 1)) ≫ eR ≫ totIncl n₀ G (i + 1) pR := by
          have he12 : (eqToHom (by dsimp only [godC]; rw [show (i - i).toNat = 0 by omega]; rfl) :
              god0Obj (G.X (i + 1)) ⟶ godC (i - i).toNat (G.X (i + 1))) ≫
              (eqToHom (by rw [show (i - i).toNat = (i + 1 - (pL.1 + 1)).toNat by
                dsimp only [pL]; omega]) :
                godC (i - i).toNat (G.X (i + 1)) ⟶ godC (i + 1 - (pL.1 + 1)).toNat (G.X (i + 1))) =
              eR := eqToHom_trans _ _
          have htail : (eqToHom (by dsimp only [godC]; rw [show (i - i).toNat = 0 by omega]; rfl) :
              god0Obj (G.X (i + 1)) ⟶ godC (i - i).toNat (G.X (i + 1))) ≫
              (eqToHom (by rw [show (i - i).toNat = (i + 1 - (pL.1 + 1)).toNat by
                dsimp only [pL]; omega]) :
                godC (i - i).toNat (G.X (i + 1)) ⟶ godC (i + 1 - (pL.1 + 1)).toNat (G.X (i + 1))) ≫
              totIncl n₀ G (i + 1) pR = eR ≫ totIncl n₀ G (i + 1) pR :=
            (Category.assoc _ _ _).symm.trans (congrArg (· ≫ totIncl n₀ G (i + 1) pR) he12)
          exact ((congrArg (godEta (G.X i) ≫ ·)
            ((congrArg (· ≫ _) hH).trans (Category.assoc _ _ _))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (godEta_naturality (G.d i (i + 1))).symm))).trans
            ((Category.assoc _ _ _).trans
              (congrArg (G.d i (i + 1) ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (godEta (G.X (i + 1)) ≫ ·) htail))))
        have h2 : godEta (G.X i) ≫ (eL ≫ godD (i - i).toNat (G.X i)) ≫
              (eqToHom (by rw [show (i - i).toNat + 1 = (i + 1 - pL.1).toNat by
                dsimp only [pL]; omega]) :
                godC ((i - i).toNat + 1) (G.X i) ⟶ godC (i + 1 - pL.1).toNat (G.X i)) ≫
              totIncl n₀ G (i + 1) ⟨pL.1,
                Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp pL.2).1,
                  by have := (Finset.mem_Icc.mp pL.2).2; omega⟩⟩ = 0 :=
          ((congrArg (godEta (G.X i) ≫ ·)
            ((congrArg (· ≫ _) hV).trans (Category.assoc _ _ _))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ _) (godEta_godD (G.X i))))).trans zero_comp
        rw [← Category.assoc eL, ← Category.assoc eL,
          Preadditive.comp_add, Preadditive.comp_zsmul, h1, h2, smul_zero, add_zero]
      have hL : (if hn : n₀ ≤ i then
          godEta (G.X i) ≫
            (eqToHom (by dsimp only [godC]; rw [show (i - i).toNat = 0 by omega]; rfl) :
              god0Obj (G.X i) ⟶ godC (i - i).toNat (G.X i)) ≫
            totIncl n₀ G i ⟨i, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
          else 0) = godEta (G.X i) ≫ eL ≫ totIncl n₀ G i pL := dif_pos hi
      have hR : (if hn : n₀ ≤ i + 1 then
          godEta (G.X (i + 1)) ≫
            (eqToHom (by dsimp only [godC]; rw [show (i + 1 - (i + 1)).toNat = 0 by omega]; rfl) :
              god0Obj (G.X (i + 1)) ⟶ godC (i + 1 - (i + 1)).toNat (G.X (i + 1))) ≫
            totIncl n₀ G (i + 1) ⟨i + 1, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
          else 0) = godEta (G.X (i + 1)) ≫ eR ≫ totIncl n₀ G (i + 1) pR := dif_pos hi1
      exact ((congrArg₂ (· ≫ ·) hL hd).trans hstep).trans (congrArg (G.d i (i + 1) ≫ ·) hR.symm)
    · exact (hG i (by omega)).eq_of_src _ _

end SheafSetup

/-! ### Mapping cone and nilpotent homotopy perturbation -/

section Cone

variable {C : Type*} [Category* C] [Abelian C]

private noncomputable def mapCone {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    CochainComplex C ℤ where
  X n := A.X (n + 1) ⊞ B.X n
  d i j := if h : i + 1 = j then
      (biprod.fst ≫ (-A.d (i + 1) (i + 1 + 1)) ≫ biprod.inl +
        (biprod.fst ≫ f.f (i + 1) + biprod.snd ≫ B.d i (i + 1)) ≫ biprod.inr) ≫
        eqToHom (by rw [h])
    else 0
  shape _ _ h := dif_neg h
  d_comp_d' i j m hij hjm := by
    subst hij; subst hjm
    simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [Category.assoc]

private noncomputable def cInl {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    A.X (n + 1) ⟶ (mapCone f).X n := biprod.inl
private noncomputable def cInr {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    B.X n ⟶ (mapCone f).X n := biprod.inr
private noncomputable def cFst {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    (mapCone f).X n ⟶ A.X (n + 1) := biprod.fst
private noncomputable def cSnd {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    (mapCone f).X n ⟶ B.X n := biprod.snd

@[simp] private lemma cInl_cFst {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cInl f n ≫ cFst f n = 𝟙 _ := biprod.inl_fst
@[simp] private lemma cInl_cSnd {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cInl f n ≫ cSnd f n = 0 := biprod.inl_snd
@[simp] private lemma cInr_cFst {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cInr f n ≫ cFst f n = 0 := biprod.inr_fst
@[simp] private lemma cInr_cSnd {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cInr f n ≫ cSnd f n = 𝟙 _ := biprod.inr_snd
@[simp] private lemma cInl_cFst_assoc {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ)
    {Z : C} (u : A.X (n + 1) ⟶ Z) : cInl f n ≫ cFst f n ≫ u = u := biprod.inl_fst_assoc u
@[simp] private lemma cInl_cSnd_assoc {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ)
    {Z : C} (u : B.X n ⟶ Z) : cInl f n ≫ cSnd f n ≫ u = 0 :=
  (biprod.inl_snd_assoc u).trans zero_comp
@[simp] private lemma cInr_cFst_assoc {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ)
    {Z : C} (u : A.X (n + 1) ⟶ Z) : cInr f n ≫ cFst f n ≫ u = 0 :=
  (biprod.inr_fst_assoc u).trans zero_comp
@[simp] private lemma cInr_cSnd_assoc {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ)
    {Z : C} (u : B.X n ⟶ Z) : cInr f n ≫ cSnd f n ≫ u = u := biprod.inr_snd_assoc u

private lemma cTotal {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cFst f n ≫ cInl f n + cSnd f n ≫ cInr f n = 𝟙 ((mapCone f).X n) := biprod.total

private lemma cone_ext_src {A B : CochainComplex C ℤ} (f : A ⟶ B) {n : ℤ} {Z : C}
    {u v : (mapCone f).X n ⟶ Z} (h1 : cInl f n ≫ u = cInl f n ≫ v)
    (h2 : cInr f n ≫ u = cInr f n ≫ v) : u = v := biprod.hom_ext' _ _ h1 h2

private lemma cone_ext_tgt {A B : CochainComplex C ℤ} (f : A ⟶ B) {n : ℤ} {Z : C}
    {u v : Z ⟶ (mapCone f).X n} (h1 : u ≫ cFst f n = v ≫ cFst f n)
    (h2 : u ≫ cSnd f n = v ≫ cSnd f n) : u = v := biprod.hom_ext _ _ h1 h2

private lemma mapCone_d {A B : CochainComplex C ℤ} (f : A ⟶ B) (i : ℤ) :
    (mapCone f).d i (i + 1) =
      cFst f i ≫ (-A.d (i + 1) (i + 1 + 1)) ≫ cInl f (i + 1) +
        (cFst f i ≫ f.f (i + 1) + cSnd f i ≫ B.d i (i + 1)) ≫ cInr f (i + 1) := by
  change (if h : i + 1 = i + 1 then _ ≫ eqToHom _ else 0) = _
  rw [dif_pos rfl, eqToHom_refl, Category.comp_id]; rfl

private lemma isZero_mapCone {A B : CochainComplex C ℤ} (f : A ⟶ B) {n : ℤ}
    (hA : IsZero (A.X (n + 1))) (hB : IsZero (B.X n)) :
    IsZero ((mapCone f).X n) := by
  rw [IsZero.iff_id_eq_zero]
  exact cone_ext_tgt f (hA.eq_of_tgt _ _) (hB.eq_of_tgt _ _)

private noncomputable def endPow {Y : C} (u : Y ⟶ Y) : ℕ → (Y ⟶ Y)
  | 0 => 𝟙 Y
  | m + 1 => u ≫ endPow u m

omit [Abelian C] in
private lemma endPow_succ_right {Y : C} (u : Y ⟶ Y) : ∀ m : ℕ, endPow u m ≫ u = endPow u (m + 1)
  | 0 => by simp [endPow]
  | m + 1 => by simp only [endPow, Category.assoc, endPow_succ_right u m]

/-- Nilpotent homotopy perturbation: if `prevD h + dNext h = 𝟙 + N` with `N` degreewise
nilpotent, then `K` is contractible. -/
private noncomputable def homotopyIdZeroOfNilpotent (K : CochainComplex C ℤ)
    (h : ∀ i j : ℤ, K.X i ⟶ K.X j)
    (hnil : ∀ n : ℤ, ∃ m : ℕ,
      endPow (h n (n - 1) ≫ K.d (n - 1) n + K.d n (n + 1) ≫ h (n + 1) n - 𝟙 (K.X n)) m = 0) :
    Homotopy (𝟙 K) 0 := by
  let U : ∀ n : ℤ, K.X n ⟶ K.X n := fun n =>
    h n (n - 1) ≫ K.d (n - 1) n + K.d n (n + 1) ≫ h (n + 1) n
  let N : ∀ n : ℤ, K.X n ⟶ K.X n := fun n => U n - 𝟙 (K.X n)
  have hU_comm : ∀ i j : ℤ, i + 1 = j → U i ≫ K.d i j = K.d i j ≫ U j := fun i j hij => by
    subst hij
    have he : i + 1 - 1 = i := by omega
    simp only [U, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      K.d_comp_d, comp_zero, zero_add]
    rw [he, ← Category.assoc (K.d i (i + 1)) (K.d (i + 1) (i + 1 + 1)), K.d_comp_d,
      zero_comp, add_zero]
  have hgeom : ∀ (n : ℤ) (r : ℕ),
      U n ≫ (∑ j ∈ Finset.range r, ((-1 : ℤ) ^ j) • endPow (N n) j) =
        𝟙 (K.X n) - ((-1 : ℤ) ^ r) • endPow (N n) r ∧
      (∑ j ∈ Finset.range r, ((-1 : ℤ) ^ j) • endPow (N n) j) ≫ U n =
        𝟙 (K.X n) - ((-1 : ℤ) ^ r) • endPow (N n) r := by
    intro n r
    have hUN : U n = 𝟙 (K.X n) + N n := by simp [N]
    induction r with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, pow_zero, one_zsmul, endPow, comp_zero, zero_comp,
        sub_self]
      exact ⟨rfl, rfl⟩
    | succ r ih =>
      have hsr : ((-1 : ℤ) ^ (r + 1)) • endPow (N n) (r + 1) =
          -(((-1 : ℤ) ^ r) • endPow (N n) (r + 1)) := by
        rw [pow_succ, mul_neg, mul_one, neg_smul]
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_range_succ, Preadditive.comp_add, ih.1, hUN, Preadditive.comp_zsmul,
          Preadditive.add_comp, Category.id_comp, show N n ≫ endPow (N n) r = endPow (N n) (r + 1)
            from rfl, zsmul_add, hsr]
        abel
      · rw [Finset.sum_range_succ, Preadditive.add_comp, ih.2, hUN, Preadditive.zsmul_comp,
          Preadditive.comp_add, Category.comp_id, endPow_succ_right, zsmul_add, hsr]
        abel
  let V : ∀ n : ℤ, K.X n ⟶ K.X n := fun n =>
    ∑ j ∈ Finset.range (Classical.choose (hnil n)), ((-1 : ℤ) ^ j) • endPow (N n) j
  have hUV : ∀ n : ℤ, U n ≫ V n = 𝟙 (K.X n) := fun n =>
    (hgeom n _).1.trans (by rw [Classical.choose_spec (hnil n), smul_zero, sub_zero])
  have hVU : ∀ n : ℤ, V n ≫ U n = 𝟙 (K.X n) := fun n =>
    (hgeom n _).2.trans (by rw [Classical.choose_spec (hnil n), smul_zero, sub_zero])
  have hV_comm : ∀ i j : ℤ, i + 1 = j → V i ≫ K.d i j = K.d i j ≫ V j := fun i j hij => by
    calc V i ≫ K.d i j
        = V i ≫ K.d i j ≫ U j ≫ V j := by rw [hUV, Category.comp_id]
      _ = (V i ≫ U i) ≫ K.d i j ≫ V j := by
          rw [← Category.assoc (K.d i j), ← hU_comm i j hij]; simp [Category.assoc]
      _ = K.d i j ≫ V j := by rw [hVU, Category.id_comp]
  exact
    { hom := fun i j => if j + 1 = i then h i j ≫ V j else 0
      zero := fun i j hij => if_neg hij
      comm := fun n => by
        rw [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, add_zero,
          dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega),
          if_pos rfl, if_pos (by omega : n - 1 + 1 = n), Category.assoc,
          hV_comm (n - 1) n (by omega)]
        simp only [U, Preadditive.add_comp, Category.assoc] at hUV ⊢
        rw [add_comm]; exact (hUV n).symm }

private lemma homotopy_id_zero_comm {K : CochainComplex C ℤ} (H : Homotopy (𝟙 K) 0) (n : ℤ) :
    H.hom n (n - 1) ≫ K.d (n - 1) n + K.d n (n + 1) ≫ H.hom (n + 1) n = 𝟙 (K.X n) := by
  have h := H.comm n
  rw [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, add_zero,
    dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega)] at h
  exact (add_comm _ _).trans h.symm

private lemma homotopy_zero_comm {K L : CochainComplex C ℤ} {φ : K ⟶ L} (H : Homotopy φ 0)
    (n : ℤ) :
    φ.f n = H.hom n (n - 1) ≫ L.d (n - 1) n + K.d n (n + 1) ≫ H.hom (n + 1) n := by
  have h := H.comm n
  rw [HomologicalComplex.zero_f_apply, add_zero,
    dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega)] at h
  exact h.trans (add_comm _ _)

private lemma eqToHom_d {K : CochainComplex C ℤ} {p q r : ℤ} (h : p = q) :
    (eqToHom (by rw [h]) : K.X p ⟶ K.X q) ≫ K.d q r = K.d p r := by
  subst h; simp

@[simp] private lemma mapCone_d_prev_fst {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    (mapCone f).d (n - 1) n ≫ cFst f n =
      cFst f (n - 1) ≫ (eqToHom (by congr 1; omega) : A.X (n - 1 + 1) ⟶ A.X n) ≫
        (-A.d n (n + 1)) := by
  have hfst : ∀ i j : ℤ, i + 1 = j →
      (mapCone f).d i j ≫ cFst f j = cFst f i ≫ (-A.d (i + 1) (j + 1)) := fun i j h => by
    subst h; rw [mapCone_d]
    simp only [Preadditive.add_comp, Category.assoc, cInl_cFst, cInr_cFst, Category.comp_id,
      comp_zero, add_zero]
  rw [hfst (n - 1) n (by omega), ← eqToHom_d (K := A) (by omega : n - 1 + 1 = n)]
  simp only [Preadditive.comp_neg]

@[simp] private lemma mapCone_d_prev_snd {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    (mapCone f).d (n - 1) n ≫ cSnd f n =
      cFst f (n - 1) ≫ (eqToHom (by congr 1; omega) : A.X (n - 1 + 1) ⟶ A.X n) ≫ f.f n +
        cSnd f (n - 1) ≫ B.d (n - 1) n := by
  have hsnd : ∀ (i j : ℤ) (h : i + 1 = j), (mapCone f).d i j ≫ cSnd f j =
      cFst f i ≫ (eqToHom (by rw [h]) : A.X (i + 1) ⟶ A.X j) ≫ f.f j +
        cSnd f i ≫ B.d i j := fun i j h => by
    subst h; rw [mapCone_d]
    simp only [Preadditive.add_comp, Category.assoc, cInl_cSnd, cInr_cSnd, Category.comp_id,
      comp_zero, zero_add, eqToHom_refl, Category.id_comp]
  exact hsnd (n - 1) n (by omega)

@[simp] private lemma cInl_mapCone_d {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cInl f n ≫ (mapCone f).d n (n + 1) =
      (-A.d (n + 1) (n + 1 + 1)) ≫ cInl f (n + 1) + f.f (n + 1) ≫ cInr f (n + 1) := by
  rw [mapCone_d]; simp

@[simp] private lemma cInr_mapCone_d {A B : CochainComplex C ℤ} (f : A ⟶ B) (n : ℤ) :
    cInr f n ≫ (mapCone f).d n (n + 1) = B.d n (n + 1) ≫ cInr f (n + 1) := by
  rw [mapCone_d]; simp

/-- If `mapCone f` is contractible, then `f` is an isomorphism in the homotopy category. -/
private lemma isIso_of_cone_contractible {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (H : Homotopy (𝟙 (mapCone f)) 0) :
    IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f) := by
  let g : B ⟶ A :=
    { f := fun n =>
        cInr f n ≫ H.hom n (n - 1) ≫ cFst f (n - 1) ≫
          (eqToHom (by congr 1; omega) : A.X (n - 1 + 1) ⟶ A.X n)
      comm' := fun i j hij => by
        subst hij
        have e := congrArg (fun u => cInr f i ≫ u ≫ cFst f i) (homotopy_id_zero_comm H i)
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          mapCone_d_prev_fst, Preadditive.comp_neg, Category.id_comp, cInr_cFst] at e
        rw [← Category.assoc (cInr f i) ((mapCone f).d i (i + 1)), cInr_mapCone_d] at e
        have hi : i + 1 - 1 = i := by omega
        have hR : H.hom (i + 1) (i + 1 - 1) ≫ cFst f (i + 1 - 1) ≫
            (eqToHom (by congr 1; omega) : A.X (i + 1 - 1 + 1) ⟶ A.X (i + 1)) =
            H.hom (i + 1) i ≫ cFst f i := by
          generalize_proofs pf; revert pf; rw [hi]; intro; simp
        change (cInr f i ≫ _) ≫ A.d i (i + 1) = B.d i (i + 1) ≫ cInr f (i + 1) ≫ _
        simp only [Category.assoc, eqToHom_d (by omega : i - 1 + 1 = i)] at e ⊢
        rw [hR]
        exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact (add_comm _ _).trans e)).symm }
  have hfg : Homotopy (f ≫ g) (𝟙 A) :=
    { hom := fun i j => if hij : j + 1 = i then
          (eqToHom (by congr 1; omega) : A.X i ⟶ A.X (j - 1 + 1 + 1)) ≫
            cInl f (j - 1 + 1) ≫ H.hom (j - 1 + 1) (j - 1) ≫ cFst f (j - 1) ≫
            (eqToHom (by congr 1; omega) : A.X (j - 1 + 1) ⟶ A.X j)
        else 0
      zero := fun i j hij => dif_neg hij
      comm := fun m => by
        obtain ⟨n, rfl⟩ : ∃ n : ℤ, n + 1 = m := ⟨m - 1, by omega⟩
        have e := congrArg (fun u => cInl f n ≫ u ≫ cFst f n) (homotopy_id_zero_comm H n)
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          mapCone_d_prev_fst, Preadditive.comp_neg, Category.id_comp, cInl_cFst] at e
        rw [← Category.assoc (cInl f n) ((mapCone f).d n (n + 1)), cInl_mapCone_d,
          Preadditive.add_comp, Preadditive.neg_comp] at e
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
          dif_pos rfl, dif_pos rfl, HomologicalComplex.comp_f, HomologicalComplex.id_f]
        have hn2 : n + 1 - 1 = n := by omega
        have hn3 : n - 1 + 1 = n := by omega
        have hcast1 : ∀ (m : ℤ) (hm : m = n),
            (eqToHom (by rw [hm]) : A.X (n + 1 + 1) ⟶ A.X (m + 1 + 1)) ≫
              cInl f (m + 1) ≫ H.hom (m + 1) m ≫ cFst f m ≫
              (eqToHom (by rw [hm]) : A.X (m + 1) ⟶ A.X (n + 1)) =
              cInl f (n + 1) ≫ H.hom (n + 1) n ≫ cFst f n := fun m hm => by
          subst hm; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hcast2 : ∀ (m : ℤ) (hm : m = n),
            (eqToHom (by rw [hm]) : A.X (n + 1) ⟶ A.X (m + 1)) ≫
              cInl f m ≫ H.hom m (n - 1) ≫ cFst f (n - 1) =
              cInl f n ≫ H.hom n (n - 1) ≫ cFst f (n - 1) := fun m hm => by
          subst hm; exact Category.id_comp _
        have hg1 : g.f (n + 1) = cInr f (n + 1) ≫ H.hom (n + 1) n ≫ cFst f n := by
          have hg1' : ∀ (m : ℤ) (hm : m = n),
              cInr f (n + 1) ≫ H.hom (n + 1) m ≫ cFst f m ≫
                (eqToHom (by rw [hm]) : A.X (m + 1) ⟶ A.X (n + 1)) =
              cInr f (n + 1) ≫ H.hom (n + 1) n ≫ cFst f n := fun m hm => by
            subst hm; simp only [eqToHom_refl, Category.comp_id]
          exact hg1' (n + 1 - 1) hn2
        rw [hcast1 (n + 1 - 1) hn2, hg1]
        have hcast2' := congrArg
          (fun u => u ≫ (eqToHom (by rw [hn3]) : A.X (n - 1 + 1) ⟶ A.X n) ≫ A.d n (n + 1))
          (hcast2 (n - 1 + 1) hn3)
        simp only [Category.assoc] at hcast2' ⊢
        rw [hcast2']
        apply eq_of_sub_eq_zero
        have he0 := sub_eq_zero.mpr e
        simp only [Preadditive.neg_comp, Category.assoc] at he0 ⊢
        convert he0 using 1; abel }
  have hgf : Homotopy (𝟙 B) (g ≫ f) :=
    { hom := fun i j => if j + 1 = i then cInr f i ≫ H.hom i j ≫ cSnd f j else 0
      zero := fun i j hij => if_neg hij
      comm := fun n => by
        have e := congrArg (fun u => cInr f n ≫ u ≫ cSnd f n) (homotopy_id_zero_comm H n)
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          mapCone_d_prev_snd, Category.id_comp, cInr_cSnd] at e
        rw [← Category.assoc (cInr f n) ((mapCone f).d n (n + 1)), cInr_mapCone_d] at e
        rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega),
          if_pos rfl, if_pos (by omega), HomologicalComplex.id_f, HomologicalComplex.comp_f]
        dsimp [g]; rw [← e]; simp only [Category.assoc]; abel }
  refine ⟨⟨(HomotopyCategory.quotient C (ComplexShape.up ℤ)).map g, ?_, ?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact HomotopyCategory.eq_of_homotopy _ _ hfg
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (HomotopyCategory.eq_of_homotopy _ _ hgf).symm

/-- Conversely, if `f` is an isomorphism in the homotopy category, `mapCone f` is contractible. -/
private lemma cone_contractible_of_isIso {A B : CochainComplex C ℤ} (f : A ⟶ B)
    (hf : IsIso ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f)) :
    Nonempty (Homotopy (𝟙 (mapCone f)) 0) := by
  let Q := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  obtain ⟨g, hg⟩ := Q.map_surjective (inv (Q.map f))
  let p : Homotopy (𝟙 A) (f ≫ g) := HomotopyCategory.homotopyOfEq _ _
    (by rw [Q.map_id, Q.map_comp, hg, IsIso.hom_inv_id])
  let q : Homotopy (𝟙 B) (g ≫ f) := HomotopyCategory.homotopyOfEq _ _
    (by rw [Q.map_id, Q.map_comp, hg, IsIso.inv_hom_id])
  have hp : ∀ n : ℤ,
      p.hom n (n - 1) ≫ A.d (n - 1) n + A.d n (n + 1) ≫ p.hom (n + 1) n + f.f n ≫ g.f n =
        𝟙 (A.X n) := fun n => by
    have c := p.comm n
    rw [HomologicalComplex.id_f, HomologicalComplex.comp_f,
      dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega)] at c
    rw [c]; abel
  have hq : ∀ n : ℤ,
      q.hom n (n - 1) ≫ B.d (n - 1) n + B.d n (n + 1) ≫ q.hom (n + 1) n + g.f n ≫ f.f n =
        𝟙 (B.X n) := fun n => by
    have c := q.comm n
    rw [HomologicalComplex.id_f, HomologicalComplex.comp_f,
      dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega)] at c
    rw [c]; abel
  let h : ∀ i j : ℤ, (mapCone f).X i ⟶ (mapCone f).X j := fun i j =>
    if hij : j + 1 = i then
      cFst f i ≫ (-p.hom (i + 1) (j + 1)) ≫ cInl f j +
        cSnd f i ≫ g.f i ≫ eqToHom (by rw [hij]) ≫ cInl f j +
        cSnd f i ≫ q.hom i j ≫ cInr f j
    else 0
  refine ⟨homotopyIdZeroOfNilpotent (mapCone f) h fun n => ⟨2, ?_⟩⟩
  set N : (mapCone f).X n ⟶ (mapCone f).X n :=
    h n (n - 1) ≫ (mapCone f).d (n - 1) n + (mapCone f).d n (n + 1) ≫ h (n + 1) n -
      𝟙 ((mapCone f).X n)
  have hn1 : n - 1 + 1 = n := by omega
  have hN_fst : N ≫ cFst f n = 0 := by
    apply cone_ext_src f
    · simp only [N, h, dif_pos hn1, dif_pos rfl, Preadditive.sub_comp, Preadditive.comp_sub,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← Category.assoc (cInl f n),
        cInl_mapCone_d, mapCone_d_prev_fst, cInl_cFst, cInl_cSnd, cInr_cFst,
        cInl_cFst_assoc, cInl_cSnd_assoc, cInr_cFst_assoc, cInr_cSnd_assoc,
        Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, eqToHom_refl,
        Category.id_comp, Category.comp_id, zero_comp, comp_zero, add_zero]
      have hpcast : ∀ (m : ℤ) (hm : m = n),
          p.hom (n + 1) m ≫ (eqToHom (by rw [hm]) : A.X m ⟶ A.X n) = p.hom (n + 1) n :=
        fun m hm => by subst hm; simp only [eqToHom_refl, Category.comp_id]
      have hsub1 : n + 1 - 1 = n := by omega
      have h1 := hp (n + 1)
      rw [hsub1] at h1
      rw [← Category.assoc (p.hom (n + 1) (n - 1 + 1)), hpcast (n - 1 + 1) hn1, ← h1]; abel
    · simp only [N, h, dif_pos hn1, dif_pos rfl, Preadditive.sub_comp, Preadditive.comp_sub,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← Category.assoc (cInr f n),
        cInr_mapCone_d, mapCone_d_prev_fst, cInl_cFst, cInr_cFst, cInr_cSnd,
        cInl_cFst_assoc, cInr_cFst_assoc, cInr_cSnd_assoc, Preadditive.comp_neg,
        Preadditive.neg_comp, eqToHom_refl, eqToHom_trans_assoc, Category.id_comp,
        Category.comp_id, zero_comp, comp_zero, add_zero, zero_add, sub_zero, neg_zero]
      rw [g.comm n (n + 1)]; abel
  have hN_inr : cInr f n ≫ N = 0 := by
    apply cone_ext_tgt f
    · rw [Category.assoc, hN_fst, comp_zero, zero_comp]
    · simp only [N, h, dif_pos hn1, dif_pos rfl, Preadditive.sub_comp, Preadditive.comp_sub,
        Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← Category.assoc (cInr f n),
        cInr_mapCone_d, mapCone_d_prev_snd, cInl_cSnd, cInr_cFst, cInr_cSnd,
        cInl_cFst_assoc, cInl_cSnd_assoc, cInr_cFst_assoc, cInr_cSnd_assoc, eqToHom_refl,
        eqToHom_trans_assoc, Category.id_comp, Category.comp_id, zero_comp, comp_zero, add_zero,
        zero_add]
      rw [← hq n]; abel
  simp only [endPow, Category.comp_id]
  calc N ≫ N = N ≫ (cFst f n ≫ cInl f n + cSnd f n ≫ cInr f n) ≫ N := by
        rw [cTotal, Category.id_comp]
    _ = (N ≫ cFst f n) ≫ cInl f n ≫ N + N ≫ cSnd f n ≫ (cInr f n ≫ N) := by
        simp [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    _ = 0 := by rw [hN_fst, hN_inr, zero_comp, comp_zero, comp_zero, add_zero]

private lemma biproj_iso_eq {D : Type*} [Category* D] [Preadditive D] {U V A B : D}
    (u₁ : U ⟶ A) (u₂ : U ⟶ B) (j₁ : A ⟶ V) (j₂ : B ⟶ V)
    (q₁ : V ⟶ A) (q₂ : V ⟶ B) (v₁ : A ⟶ U) (v₂ : B ⟶ U)
    (h11 : j₁ ≫ q₁ = 𝟙 A) (h12 : j₁ ≫ q₂ = 0) (h21 : j₂ ≫ q₁ = 0) (h22 : j₂ ≫ q₂ = 𝟙 B)
    (htot : u₁ ≫ v₁ + u₂ ≫ v₂ = 𝟙 U) :
    (u₁ ≫ j₁ + u₂ ≫ j₂) ≫ (q₁ ≫ v₁ + q₂ ≫ v₂) = 𝟙 U := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [← Category.assoc j₁, ← Category.assoc j₁, ← Category.assoc j₂, ← Category.assoc j₂,
    h11, h12, h21, h22, Category.id_comp, Category.id_comp, zero_comp, zero_comp,
    comp_zero, comp_zero, add_zero, zero_add, htot]

private lemma biproj_cone_comm {D : Type*} [Category* D] [Preadditive D]
    {U₁ U₂ V₁ V₂ A₁ A₂ B₁ B₂ : D}
    (u₁ : U₁ ⟶ A₁) (u₂ : U₁ ⟶ B₁) (j₁ : A₁ ⟶ V₁) (j₂ : B₁ ⟶ V₁)
    (q₁ : V₁ ⟶ A₁) (q₂ : V₁ ⟶ B₁)
    (u₁' : U₂ ⟶ A₂) (u₂' : U₂ ⟶ B₂) (j₁' : A₂ ⟶ V₂) (j₂' : B₂ ⟶ V₂)
    (v₁' : A₂ ⟶ U₂) (v₂' : B₂ ⟶ U₂)
    (dA : A₁ ⟶ A₂) (f₁ : A₁ ⟶ B₂) (dB : B₁ ⟶ B₂)
    (h11 : j₁ ≫ q₁ = 𝟙 A₁) (h12 : j₁ ≫ q₂ = 0) (h21 : j₂ ≫ q₁ = 0) (h22 : j₂ ≫ q₂ = 𝟙 B₁)
    (h11' : v₁' ≫ u₁' = 𝟙 A₂) (h12' : v₁' ≫ u₂' = 0)
    (h21' : v₂' ≫ u₁' = 0) (h22' : v₂' ≫ u₂' = 𝟙 B₂) :
    (u₁ ≫ j₁ + u₂ ≫ j₂) ≫ (q₁ ≫ (-dA) ≫ j₁' + (q₁ ≫ f₁ + q₂ ≫ dB) ≫ j₂') =
      (u₁ ≫ (-dA) ≫ v₁' + (u₁ ≫ f₁ + u₂ ≫ dB) ≫ v₂') ≫ (u₁' ≫ j₁' + u₂' ≫ j₂') := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.neg_comp,
    Preadditive.comp_neg, Category.assoc,
    reassoc_of% h11, reassoc_of% h12, reassoc_of% h21, reassoc_of% h22,
    reassoc_of% h11', reassoc_of% h12', reassoc_of% h21', reassoc_of% h22',
    zero_comp, comp_zero, add_zero, zero_add, neg_zero]

/-- Natural isomorphism `F(mapCone f) ≅ mapCone (F f)` for an additive functor `F`. -/
private noncomputable def mapConeFunctorIso {D : Type*} [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] {A B : CochainComplex C ℤ} (f : A ⟶ B) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (mapCone f) ≅
      mapCone ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  let Ff := (F.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n =>
      { hom := F.map (cFst f n) ≫ cInl Ff n + F.map (cSnd f n) ≫ cInr Ff n
        inv := cFst Ff n ≫ F.map (cInl f n) + cSnd Ff n ≫ F.map (cInr f n)
        hom_inv_id := biproj_iso_eq (F.map (cFst f n)) (F.map (cSnd f n))
          (cInl Ff n) (cInr Ff n) (cFst Ff n) (cSnd Ff n) (F.map (cInl f n)) (F.map (cInr f n))
          (cInl_cFst Ff n) (cInl_cSnd Ff n) (cInr_cFst Ff n) (cInr_cSnd Ff n)
          (by rw [← F.map_comp, ← F.map_comp, ← F.map_add, cTotal, F.map_id])
        inv_hom_id := biproj_iso_eq (cFst Ff n) (cSnd Ff n)
          (F.map (cInl f n)) (F.map (cInr f n)) (F.map (cFst f n)) (F.map (cSnd f n))
          (cInl Ff n) (cInr Ff n)
          ((F.map_comp _ _).symm.trans ((congrArg _ (cInl_cFst f n)).trans (F.map_id _)))
          ((F.map_comp _ _).symm.trans ((congrArg _ (cInl_cSnd f n)).trans (F.map_zero _ _)))
          ((F.map_comp _ _).symm.trans ((congrArg _ (cInr_cFst f n)).trans (F.map_zero _ _)))
          ((F.map_comp _ _).symm.trans ((congrArg _ (cInr_cSnd f n)).trans (F.map_id _)))
          (cTotal Ff n) })
    (fun i j hij => by
      subst hij
      have hdL : (mapCone Ff).d i (i + 1) =
          cFst Ff i ≫ (-F.map (A.d (i + 1) (i + 1 + 1))) ≫ cInl Ff (i + 1) +
            (cFst Ff i ≫ F.map (f.f (i + 1)) + cSnd Ff i ≫ F.map (B.d i (i + 1))) ≫
              cInr Ff (i + 1) := mapCone_d Ff i
      have hdR : F.map ((mapCone f).d i (i + 1)) =
          F.map (cFst f i) ≫ (-F.map (A.d (i + 1) (i + 1 + 1))) ≫ F.map (cInl f (i + 1)) +
            (F.map (cFst f i) ≫ F.map (f.f (i + 1)) +
              F.map (cSnd f i) ≫ F.map (B.d i (i + 1))) ≫ F.map (cInr f (i + 1)) := by
        rw [mapCone_d]; simp only [F.map_add, F.map_comp, F.map_neg]
      have hcomm := biproj_cone_comm
        (F.map (cFst f i)) (F.map (cSnd f i)) (cInl Ff i) (cInr Ff i) (cFst Ff i) (cSnd Ff i)
        (F.map (cFst f (i + 1))) (F.map (cSnd f (i + 1)))
        (cInl Ff (i + 1)) (cInr Ff (i + 1))
        (F.map (cInl f (i + 1))) (F.map (cInr f (i + 1)))
        (F.map (A.d (i + 1) (i + 1 + 1))) (F.map (f.f (i + 1))) (F.map (B.d i (i + 1)))
        (cInl_cFst Ff i) (cInl_cSnd Ff i) (cInr_cFst Ff i) (cInr_cSnd Ff i)
        ((F.map_comp _ _).symm.trans ((congrArg _ (cInl_cFst f _)).trans (F.map_id _)))
        ((F.map_comp _ _).symm.trans ((congrArg _ (cInl_cSnd f _)).trans (F.map_zero _ _)))
        ((F.map_comp _ _).symm.trans ((congrArg _ (cInr_cFst f _)).trans (F.map_zero _ _)))
        ((F.map_comp _ _).symm.trans ((congrArg _ (cInr_cSnd f _)).trans (F.map_id _)))
      exact (congrArg _ hdL).trans (hcomm.trans (congrArg (· ≫ _) hdR.symm)))

end Cone

section SheafMain

variable {X : Type u} [TopologicalSpace X] {k : Type u} [CommRing k]

private lemma cone_endPow_zero_of_flag {D : Type*} [Category* D] [Abelian D]
    {A B : CochainComplex D ℤ} (f : A ⟶ B) (n₀ n : ℤ) (N : (mapCone f).X n ⟶ (mapCone f).X n)
    (P : Finset.Icc n₀ n → D) (ι : ∀ p, P p ⟶ B.X n) (π : ∀ p, B.X n ⟶ P p)
    (hsum : ∑ p : Finset.Icc n₀ n, π p ≫ ι p = 𝟙 (B.X n))
    (hinl : cInl f n ≫ N = 0)
    (htop : ∀ p : Finset.Icc n₀ n, p.1 = n → ∃ α : P p ⟶ A.X (n + 1),
      ι p ≫ cInr f n ≫ N = α ≫ cInl f n)
    (hlow : ∀ (p : Finset.Icc n₀ n) (_ : p.1 < n),
      let p1 : Finset.Icc n₀ n :=
        ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp p.2).1; omega, by omega⟩⟩
      ∃ β : P p ⟶ P p1, ι p ≫ cInr f n ≫ N = β ≫ ι p1 ≫ cInr f n) :
    endPow N ((n - n₀).toNat + 2) = 0 := by
  have hinl_pow : ∀ r : ℕ, cInl f n ≫ endPow N (r + 1) = 0 := fun r => by
    simp only [endPow, ← Category.assoc, hinl, zero_comp]
  have hinr_pow : ∀ (r : ℕ) (p : Finset.Icc n₀ n), (n - p.1).toNat ≤ r →
      ι p ≫ cInr f n ≫ endPow N (r + 2) = 0 := by
    intro r
    induction r with
    | zero =>
      intro p hle
      obtain ⟨α, hα⟩ := htop p (by have := (Finset.mem_Icc.mp p.2).2; omega)
      change ι p ≫ cInr f n ≫ N ≫ endPow N 1 = 0
      rw [← Category.assoc (cInr f n), ← Category.assoc (ι p), hα,
        Category.assoc, hinl_pow 0, comp_zero]
    | succ r ih =>
      intro p hle
      by_cases hpn : p.1 = n
      · obtain ⟨α, hα⟩ := htop p hpn
        change ι p ≫ cInr f n ≫ N ≫ endPow N (r + 2) = 0
        rw [← Category.assoc (cInr f n), ← Category.assoc (ι p), hα,
          Category.assoc, hinl_pow (r + 1), comp_zero]
      · have hlt : p.1 < n := by have := (Finset.mem_Icc.mp p.2).2; omega
        let p1 : Finset.Icc n₀ n :=
          ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp p.2).1; omega, by omega⟩⟩
        obtain ⟨β, hβ⟩ := hlow p hlt
        have hle1 : (n - p1.1).toNat ≤ r := by
          have : p1.1 = p.1 + 1 := rfl; rw [this]; omega
        have hih := ih p1 hle1
        change ι p ≫ cInr f n ≫ N ≫ endPow N (r + 2) = 0
        rw [← Category.assoc (cInr f n), ← Category.assoc (ι p), hβ,
          Category.assoc, Category.assoc, hih, comp_zero]
  apply cone_ext_src f
  · exact (hinl_pow ((n - n₀).toNat + 1)).trans comp_zero.symm
  · rw [comp_zero, ← Category.id_comp (cInr f n ≫ _), ← hsum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hp := Finset.mem_Icc.mp p.2
    rw [Category.assoc, hinr_pow _ p (by omega), comp_zero]

private lemma godK_cancel_eq (A : Sh X k) (x : X) (r q' : ℕ) (hq : r = q' + 1) :
    ((stF x).map (eqToHom (by rw [hq]) : godC r A ⟶ godC (q' + 1) A) ≫
        godK q' A x ≫ (stF x).map (godD q' A) ≫
        (stF x).map (eqToHom (by rw [hq]) : godC (q' + 1) A ⟶ godC r A)) +
      ((stF x).map (eqToHom (by rw [hq]) : godC r A ⟶ godC (q' + 1) A) ≫
        (stF x).map (godD (q' + 1) A) ≫ godK (q' + 1) A x ≫
        (stF x).map (eqToHom (by rw [hq]) : godC (q' + 1) A ⟶ godC r A)) = 𝟙 _ := by
  subst hq
  rw [eqToHom_refl, (stF x).map_id, Category.id_comp, Category.comp_id, Category.id_comp,
    Category.comp_id]
  exact godK_godD_add q' A x

private lemma godRet_cancel_eq (A : Sh X k) (x : X) (r : ℕ) (hr : r = 0) :
    ((stF x).map (eqToHom (by rw [hr]) : godC r A ⟶ godC 0 A) ≫
        godRet A x ≫ (stF x).map (godEta A) ≫
        (stF x).map (eqToHom (by rw [hr]) : godC 0 A ⟶ godC r A)) +
      ((stF x).map (eqToHom (by rw [hr]) : godC r A ⟶ godC 0 A) ≫
        (stF x).map (godD 0 A) ≫ godK 0 A x ≫
        (stF x).map (eqToHom (by rw [hr]) : godC 0 A ⟶ godC r A)) = 𝟙 _ := by
  subst hr
  have h1 : (stF x).map (eqToHom (by rfl) : godC 0 A ⟶ godC 0 A) ≫
      godRet A x ≫ (stF x).map (godEta A) ≫
      (stF x).map (eqToHom (by rfl) : godC 0 A ⟶ godC 0 A) =
      godRet A x ≫ (stF x).map (godEta A) := by
    rw [eqToHom_refl, (stF x).map_id, Category.id_comp]
    exact congrArg _ ((congrArg (_ ≫ ·) ((stF x).map_id _)).trans (Category.comp_id _))
  have h2 : (stF x).map (eqToHom (by rfl) : godC 0 A ⟶ godC 0 A) ≫
      (stF x).map (godD 0 A) ≫ godK 0 A x ≫
      (stF x).map (eqToHom (by rfl) : godC 0 A ⟶ godC 0 A) =
      (stF x).map (godD 0 A) ≫ godK 0 A x := by
    rw [eqToHom_refl, (stF x).map_id, Category.id_comp, Category.comp_id]
  exact (congrArg₂ (· + ·) h1 h2).trans (godRet_add_godD_godK A x)

private lemma cancel_mid_exists {D : Type*} [Category* D] [Preadditive D] {U V Z : D}
    (w t₁ t₂ : U ⟶ Z) (a₁ a₂ : U ⟶ V) (b₁ b₂ : U ⟶ U) (u : V ⟶ Z) (v : U ⟶ Z)
    (hw : w = t₁ + t₂ - v) (h1 : t₁ = a₁ ≫ u + b₁ ≫ v) (h2 : t₂ = a₂ ≫ u + b₂ ≫ v)
    (hb : b₁ + b₂ = 𝟙 U) : ∃ α : U ⟶ V, w = α ≫ u :=
  ⟨a₁ + a₂, by
    rw [hw, h1, h2]
    calc (a₁ ≫ u + b₁ ≫ v) + (a₂ ≫ u + b₂ ≫ v) - v
        = (a₁ + a₂) ≫ u + (b₁ + b₂) ≫ v - v := by simp only [Preadditive.add_comp]; abel
      _ = (a₁ + a₂) ≫ u := by rw [hb, Category.id_comp, add_sub_cancel_right]⟩

private lemma godD_godK_cast (A : Sh X k) (x : X) (r s : ℕ) (hrs : r = s) :
    (stF x).map (godD r A) ≫ godK r A x =
      (stF x).map (eqToHom (by rw [hrs]) : godC r A ⟶ godC s A) ≫
        (stF x).map (godD s A) ≫ godK s A x ≫
        (stF x).map (eqToHom (by rw [hrs]) : godC s A ⟶ godC r A) := by
  subst hrs
  rw [eqToHom_refl, (stF x).map_id, Category.id_comp, Category.comp_id]

private noncomputable abbrev totStG (G : CochainComplex (Sh X k) ℤ) (x : X) :
    CochainComplex (ModuleCat.{u} k) ℤ where
  X n := (stF x).obj (G.X n)
  d i j := (stF x).map (G.d i j)
  shape i j hij := by rw [G.shape i j hij, Functor.map_zero]
  d_comp_d' i j m _ _ := by rw [← Functor.map_comp, G.d_comp_d, Functor.map_zero]

private noncomputable abbrev totStT (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (x : X) :
    CochainComplex (ModuleCat.{u} k) ℤ where
  X n := (stF x).obj (totObj n₀ G n)
  d i j := (stF x).map ((totComplex n₀ G).d i j)
  shape i j hij :=
    (congrArg (fun u => (stF x).map u) ((totComplex n₀ G).shape i j hij)).trans
      ((stF x).map_zero _ _)
  d_comp_d' i j m _ _ :=
    ((stF x).map_comp ((totComplex n₀ G).d i j) ((totComplex n₀ G).d j m)).symm.trans
      ((congrArg (fun u => (stF x).map u) ((totComplex n₀ G).d_comp_d i j m)).trans
        ((stF x).map_zero _ _))

private noncomputable abbrev totStF (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    (hG : ∀ n < n₀, IsZero (G.X n)) (x : X) : totStG G x ⟶ totStT n₀ G x where
  f n := (stF x).map ((totIota n₀ G hG).f n)
  comm' i j _ :=
    ((stF x).map_comp ((totIota n₀ G hG).f i) ((totComplex n₀ G).d i j)).symm.trans
      ((congrArg (fun u => (stF x).map u) ((totIota n₀ G hG).comm i j)).trans
        ((stF x).map_comp (G.d i j) ((totIota n₀ G hG).f j)))

private noncomputable def totHvTerm (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    (hG : ∀ n < n₀, IsZero (G.X n)) (x : X) (n : ℤ) (p : Finset.Icc n₀ (n + 1)) :
    (stF x).obj (godC (n + 1 - p.1).toNat (G.X p.1)) ⟶ (mapCone (totStF n₀ G hG x)).X n :=
  if hp : p.1 = n + 1 then
    (stF x).map (eqToHom (by rw [hp]; congr 1; omega) :
        godC (n + 1 - p.1).toNat (G.X p.1) ⟶ godC 0 (G.X (n + 1))) ≫
      godRet (G.X (n + 1)) x ≫ cInl (totStF n₀ G hG x) n
  else
    have hpI := Finset.mem_Icc.mp p.2
    let p' : Finset.Icc n₀ n := ⟨p.1, Finset.mem_Icc.mpr ⟨hpI.1, by omega⟩⟩
    zsign p.1 •
      ((stF x).map (eqToHom (by rw [show (n + 1 - p.1).toNat = (n - p.1).toNat + 1 by omega]) :
          godC (n + 1 - p.1).toNat (G.X p.1) ⟶ godC ((n - p.1).toNat + 1) (G.X p.1)) ≫
        godK (n - p.1).toNat (G.X p.1) x ≫
        (stF x).map (totIncl n₀ G n p') ≫ cInr (totStF n₀ G hG x) n)

private noncomputable def totHv (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    (hG : ∀ n < n₀, IsZero (G.X n)) (x : X) (n : ℤ) :
    (mapCone (totStF n₀ G hG x)).X (n + 1) ⟶ (mapCone (totStF n₀ G hG x)).X n :=
  cSnd (totStF n₀ G hG x) (n + 1) ≫
    ∑ p : Finset.Icc n₀ (n + 1), (stF x).map (totProj n₀ G (n + 1) p) ≫ totHvTerm n₀ G hG x n p

private lemma totIncl_hv (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    (hG : ∀ n < n₀, IsZero (G.X n)) (x : X) (n : ℤ) (p : Finset.Icc n₀ (n + 1)) :
    (stF x).map (totIncl n₀ G (n + 1) p) ≫ cInr (totStF n₀ G hG x) (n + 1) ≫ totHv n₀ G hG x n =
      totHvTerm n₀ G hG x n p := by
  dsimp only [totHv]
  rw [cInr_cSnd_assoc, Preadditive.comp_sum, Finset.sum_eq_single p]
  · rw [← Category.assoc, ← (stF x).map_comp, totIncl_totProj_self, (stF x).map_id,
      Category.id_comp]
  · intro q _ hqp
    rw [← Category.assoc, ← (stF x).map_comp, totIncl_totProj_ne _ _ _ hqp.symm,
      Functor.map_zero, zero_comp]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

private lemma totStT_d (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ) (x : X) (m : ℤ) :
    (totStT n₀ G x).d m (m + 1) = (stF x).map (totStep n₀ G m) := by
  change (stF x).map ((totComplex n₀ G).d m (m + 1)) = _
  dsimp only [totComplex]; rw [dif_pos rfl, eqToHom_refl, Category.comp_id]

private lemma totIota_hlow (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    (hG : ∀ n < n₀, IsZero (G.X n)) (x : X) (n : ℤ)
    (p : Finset.Icc n₀ n) (hlt : p.1 < n) :
    let f := totStF n₀ G hG x
    let p1 : Finset.Icc n₀ n :=
      ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp p.2).1; omega, by omega⟩⟩
    ∃ β : (stF x).obj (godC (n - p.1).toNat (G.X p.1)) ⟶
        (stF x).obj (godC (n - p1.1).toNat (G.X p1.1)),
      (stF x).map (totIncl n₀ G n p) ≫ cInr f n ≫
        ((eqToHom (by rw [show n - 1 + 1 = n by omega]) ≫ totHv n₀ G hG x (n - 1)) ≫
          (mapCone f).d (n - 1) n + (mapCone f).d n (n + 1) ≫ totHv n₀ G hG x n -
          𝟙 ((mapCone f).X n)) =
        β ≫ (stF x).map (totIncl n₀ G n p1) ≫ cInr f n := by
  intro f p1
  have hp0 : n₀ ≤ p.1 := (Finset.mem_Icc.mp p.2).1
  have hsign : zsign p.1 * zsign p.1 = 1 := zsign_mul_self p.1
  set q' : ℕ := (n - 1 - p.1).toNat
  have hq : (n - p.1).toNat = q' + 1 := by omega
  have hq1 : q' = (n - p1.1).toNat := by dsimp only [p1]; omega
  have hq2 : (n - p.1).toNat = (n - p1.1).toNat + 1 := by dsimp only [p1]; omega
  have hterm1 : (stF x).map (totIncl n₀ G n p) ≫ cInr f n ≫
      (eqToHom (by rw [show n - 1 + 1 = n by omega]) ≫ totHv n₀ G hG x (n - 1)) ≫
        (mapCone f).d (n - 1) n =
      (zsign p.1 •
        ((stF x).map (eqToHom (by rw [hq]) :
            godC (n - p.1).toNat (G.X p.1) ⟶ godC (q' + 1) (G.X p.1)) ≫
          godK q' (G.X p.1) x ≫
          (stF x).map (godCMap q' (G.d p.1 (p.1 + 1))) ≫
          (stF x).map (eqToHom (by rw [hq1]) :
            godC q' (G.X (p.1 + 1)) ⟶ godC (n - p1.1).toNat (G.X p1.1)))) ≫
        (stF x).map (totIncl n₀ G n p1) ≫ cInr f n +
      ((stF x).map (eqToHom (by rw [hq]) :
          godC (n - p.1).toNat (G.X p.1) ⟶ godC (q' + 1) (G.X p.1)) ≫
        godK q' (G.X p.1) x ≫ (stF x).map (godD q' (G.X p.1)) ≫
        (stF x).map (eqToHom (by rw [hq]) :
          godC (q' + 1) (G.X p.1) ⟶ godC (n - p.1).toNat (G.X p.1))) ≫
        (stF x).map (totIncl n₀ G n p) ≫ cInr f n := by
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, by omega⟩
    have hne : p.1 ≠ m + 1 := by omega
    have hq'eq : (m - p.1).toNat = q' := by omega
    let pm : Finset.Icc n₀ m := ⟨p.1, Finset.mem_Icc.mpr ⟨hp0, by omega⟩⟩
    have hcombo : ∀ (s r : ℕ) (hr : s = r)
        (hr1 : r = (m + 1 - p1.1).toNat) (hr0 : (m + 1 - p.1).toNat = r + 1),
        (stF x).map (eqToHom (by rw [hr0, hr]) :
            godC (m + 1 - p.1).toNat (G.X p.1) ⟶ godC (s + 1) (G.X p.1)) ≫
          godK s (G.X p.1) x ≫
          ((stF x).map (godCMap s (G.d p.1 (p.1 + 1))) ≫
              (stF x).map (eqToHom (by rw [hr, hr1]) :
                godC s (G.X (p.1 + 1)) ⟶ godC (m + 1 - p1.1).toNat (G.X p1.1)) ≫
              (stF x).map (totIncl n₀ G (m + 1) p1) +
            zsign p.1 •
              ((stF x).map (godD s (G.X p.1)) ≫
                (stF x).map (eqToHom (by rw [hr0, hr]) :
                  godC (s + 1) (G.X p.1) ⟶ godC (m + 1 - p.1).toNat (G.X p.1)) ≫
                (stF x).map (totIncl n₀ G (m + 1) p))) =
        (stF x).map (eqToHom (by rw [hr0]) :
            godC (m + 1 - p.1).toNat (G.X p.1) ⟶ godC (r + 1) (G.X p.1)) ≫
          godK r (G.X p.1) x ≫
          ((stF x).map (godCMap r (G.d p.1 (p.1 + 1))) ≫
              (stF x).map (eqToHom (by rw [hr1]) :
                godC r (G.X (p.1 + 1)) ⟶ godC (m + 1 - p1.1).toNat (G.X p1.1)) ≫
              (stF x).map (totIncl n₀ G (m + 1) p1) +
            zsign p.1 •
              ((stF x).map (godD r (G.X p.1)) ≫
                (stF x).map (eqToHom (by rw [hr0]) :
                  godC (r + 1) (G.X p.1) ⟶ godC (m + 1 - p.1).toNat (G.X p.1)) ≫
                (stF x).map (totIncl n₀ G (m + 1) p))) := fun s r hr _ _ => by subst hr; rfl
    have hs : (stF x).map (totIncl n₀ G m pm) ≫ (stF x).map (totStep n₀ G m) =
        (stF x).map (godCMap (m - p.1).toNat (G.d p.1 (p.1 + 1))) ≫
          (stF x).map (eqToHom (by rw [hq'eq, hq1]) :
            godC (m - p.1).toNat (G.X (p.1 + 1)) ⟶ godC (m + 1 - p1.1).toNat (G.X p1.1)) ≫
          (stF x).map (totIncl n₀ G (m + 1) p1) +
        zsign p.1 •
          ((stF x).map (godD (m - p.1).toNat (G.X p.1)) ≫
            (stF x).map (eqToHom (by rw [hq, hq'eq]) :
              godC ((m - p.1).toNat + 1) (G.X p.1) ⟶ godC (m + 1 - p.1).toNat (G.X p.1)) ≫
            (stF x).map (totIncl n₀ G (m + 1) p)) := by
      have h0 := ((stF x).map_comp (totIncl n₀ G m pm) (totStep n₀ G m)).symm.trans
        (congrArg (fun u => (stF x).map u) (totIncl_totStep n₀ G m pm))
      simpa only [Functor.map_add, Functor.map_zsmul, Functor.map_comp, Category.assoc] using h0
    have hsub : ∀ (r : ℤ) (hr : r = m),
        (eqToHom (by rw [hr]) : (mapCone f).X (m + 1) ⟶ (mapCone f).X (r + 1)) ≫
          totHv n₀ G hG x r ≫ (mapCone f).d r (m + 1) =
        totHv n₀ G hG x m ≫ (mapCone f).d m (m + 1) :=
      fun r hr => by subst hr; exact Category.id_comp _
    rw [Category.assoc (eqToHom _), hsub (m + 1 - 1) (by omega),
      ← Category.assoc (cInr f (m + 1)), ← Category.assoc, totIncl_hv]
    dsimp only [totHvTerm]; rw [dif_neg hne]
    simp only [Preadditive.zsmul_comp, Category.assoc]
    rw [cInr_mapCone_d f m, totStT_d n₀ G x m,
      ← Category.assoc ((stF x).map (totIncl n₀ G m pm)), hs]
    have hc1 := congrArg (fun u => zsign p.1 • (u ≫ cInr f (m + 1)))
      (hcombo (m - p.1).toNat q' hq'eq hq1 hq)
    simpa only [Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.add_comp,
      Preadditive.zsmul_comp, smul_add, smul_smul, hsign, one_zsmul, Category.assoc] using hc1
  have hterm2 : (stF x).map (totIncl n₀ G n p) ≫
      cInr f n ≫ (mapCone f).d n (n + 1) ≫ totHv n₀ G hG x n =
      (zsign (p.1 + 1) •
        ((stF x).map (godCMap (n - p.1).toNat (G.d p.1 (p.1 + 1))) ≫
          (stF x).map (eqToHom (by rw [hq2]) :
            godC (n - p.1).toNat (G.X (p.1 + 1)) ⟶ godC ((n - p1.1).toNat + 1) (G.X p1.1)) ≫
          godK (n - p1.1).toNat (G.X p1.1) x)) ≫
        (stF x).map (totIncl n₀ G n p1) ≫ cInr f n +
      ((stF x).map (eqToHom (by rw [hq]) :
          godC (n - p.1).toNat (G.X p.1) ⟶ godC (q' + 1) (G.X p.1)) ≫
        (stF x).map (godD (q' + 1) (G.X p.1)) ≫ godK (q' + 1) (G.X p.1) x ≫
        (stF x).map (eqToHom (by rw [hq]) :
          godC (q' + 1) (G.X p.1) ⟶ godC (n - p.1).toNat (G.X p.1))) ≫
        (stF x).map (totIncl n₀ G n p) ≫ cInr f n := by
    rw [← Category.assoc (cInr f n), cInr_mapCone_d f n, totStT_d n₀ G x n,
      Category.assoc, ← Category.assoc ((stF x).map (totIncl n₀ G n p)),
      ← (stF x).map_comp, totIncl_totStep]
    simp only [Functor.map_add, Functor.map_zsmul, Functor.map_comp, Preadditive.add_comp,
      Preadditive.zsmul_comp, Category.assoc]
    rw [totIncl_hv, totIncl_hv]
    have hneH : p.1 + 1 ≠ n + 1 := by omega
    have hneV : p.1 ≠ n + 1 := by omega
    dsimp only [totHvTerm]; rw [dif_neg hneH, dif_neg hneV]
    simp only [Preadditive.comp_zsmul, smul_smul, hsign, one_zsmul, ← (stF x).map_comp_assoc,
      eqToHom_trans]
    congr 1
    rw [(stF x).map_comp_assoc, eqToHom_refl, (stF x).map_id, Category.id_comp]
    have hmidV := congrArg (· ≫ (stF x).map (totIncl n₀ G n p) ≫ cInr f n)
      (godD_godK_cast (G.X p.1) x (n - p.1).toNat (q' + 1) hq)
    exact hmidV.trans (by simp only [Functor.map_comp, Category.assoc])
  exact cancel_mid_exists _ _ _ _ _ _ _ _ _
    (by simp only [Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id])
    hterm1 hterm2 (godK_cancel_eq (G.X p.1) x (n - p.1).toNat q' hq)

/-- The canonical map `totIota : G ⟶ totComplex n₀ G` is a pointwise homotopy equivalence. -/
private lemma totIota_isPointwiseEquiv (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    (hG : ∀ n < n₀, IsZero (G.X n)) (x : X) :
    IsIso (((stF x).mapHomotopyCategory (ComplexShape.up ℤ)).map
      ((HomotopyCategory.quotient (Sh X k) (ComplexShape.up ℤ)).map (totIota n₀ G hG))) := by
  let f := totStF n₀ G hG x
  change IsIso ((HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map f)
  let hvTerm := totHvTerm n₀ G hG x
  let hv := totHv n₀ G hG x
  have hIncl_hv := totIncl_hv n₀ G hG x
  have hstT_d := totStT_d n₀ G x
  have hIota_pos : ∀ (m : ℤ) (hm : n₀ ≤ m),
      f.f m = (stF x).map (godEta (G.X m)) ≫
        (stF x).map (eqToHom (by dsimp only [godC]; rw [show (m - m).toNat = 0 by omega]; rfl) :
          god0Obj (G.X m) ⟶ godC (m - m).toNat (G.X m)) ≫
        (stF x).map (totIncl n₀ G m ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩⟩) := fun m hm => by
    have hi : (totIota n₀ G hG).f m =
        godEta (G.X m) ≫
          (eqToHom (by dsimp only [godC]; rw [show (m - m).toNat = 0 by omega]; rfl) :
            god0Obj (G.X m) ⟶ godC (m - m).toNat (G.X m)) ≫
          totIncl n₀ G m ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩⟩ := dif_pos hm
    exact (congrArg (stF x).map hi).trans
      (((stF x).map_comp _ _).trans (congrArg _ ((stF x).map_comp _ _)))
  let h : ∀ i j : ℤ, (mapCone f).X i ⟶ (mapCone f).X j := fun i j =>
    if hij : j + 1 = i then eqToHom (by rw [hij]) ≫ hv j else 0
  apply isIso_of_cone_contractible f
  refine homotopyIdZeroOfNilpotent (mapCone f) h fun n => ?_
  set N : (mapCone f).X n ⟶ (mapCone f).X n :=
    h n (n - 1) ≫ (mapCone f).d (n - 1) n + (mapCone f).d n (n + 1) ≫ h (n + 1) n -
      𝟙 ((mapCone f).X n)
  have hinl_N : cInl f n ≫ N = 0 := by
    have h1 : cInl f n ≫ h n (n - 1) = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = n := ⟨n - 1, by omega⟩
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]; dsimp only [h]
      rw [dif_pos rfl, eqToHom_refl, Category.id_comp]; exact cInl_cSnd_assoc f (m + 1) _
    have h2 : cInl f (n + 1) ≫ h (n + 1) n = 0 := by
      dsimp only [h]; rw [dif_pos rfl, eqToHom_refl, Category.id_comp]
      exact cInl_cSnd_assoc f (n + 1) _
    by_cases hn0 : n₀ ≤ n + 1
    · have hmid : cInl f n ≫ (mapCone f).d n (n + 1) ≫ h (n + 1) n =
          f.f (n + 1) ≫ cInr f (n + 1) ≫ hv n := by
        rw [← Category.assoc, cInl_mapCone_d f n, Preadditive.add_comp, Category.assoc,
          (congrArg _ h2).trans comp_zero, zero_add, Category.assoc]
        exact congrArg (fun u => f.f (n + 1) ≫ cInr f (n + 1) ≫ u)
          ((dif_pos rfl).trans (Category.id_comp (hv n)))
      let ptop : Finset.Icc n₀ (n + 1) := ⟨n + 1, Finset.mem_Icc.mpr ⟨hn0, le_rfl⟩⟩
      let eA : god0Obj (G.X (n + 1)) ⟶ godC (n + 1 - (n + 1)).toNat (G.X (n + 1)) :=
        eqToHom (by dsimp only [godC]; rw [show (n + 1 - (n + 1)).toNat = 0 by omega]; rfl)
      let eB : godC (n + 1 - (n + 1)).toNat (G.X (n + 1)) ⟶ god0Obj (G.X (n + 1)) :=
        eqToHom (by dsimp only [godC]; rw [show (n + 1 - (n + 1)).toNat = 0 by omega]; rfl)
      have heAB : (stF x).map eA ≫ (stF x).map eB = 𝟙 _ := by
        rw [← (stF x).map_comp]; dsimp only [eA, eB]; rw [eqToHom_trans, eqToHom_refl,
          (stF x).map_id]
      have hvt : hvTerm n ptop = (stF x).map eB ≫ godRet (G.X (n + 1)) x ≫ cInl f n := dif_pos rfl
      have hret : (stF x).map (godEta (G.X (n + 1))) ≫ godRet (G.X (n + 1)) x ≫ cInl f n =
          cInl f n :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ cInl f n) (godEta_godRet (G.X (n + 1)) x)).trans (Category.id_comp _))
      have hmain : f.f (n + 1) ≫ cInr f (n + 1) ≫ hv n = cInl f n :=
        (congrArg (· ≫ cInr f (n + 1) ≫ hv n) (hIota_pos (n + 1) hn0)).trans (by
          change ((stF x).map (godEta (G.X (n + 1))) ≫ (stF x).map eA ≫
            (stF x).map (totIncl n₀ G (n + 1) ptop)) ≫ cInr f (n + 1) ≫ hv n = _
          dsimp only [hvTerm] at hvt
          rw [Category.assoc, Category.assoc, hIncl_hv n ptop, hvt,
            ← Category.assoc ((stF x).map eA), heAB, Category.id_comp]
          exact hret)
      have hN1 : cInl f n ≫ h n (n - 1) ≫ (mapCone f).d (n - 1) n = 0 :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (mapCone f).d (n - 1) n) h1).trans
          zero_comp)
      rw [Preadditive.comp_sub, Preadditive.comp_add, hN1, zero_add, Category.comp_id,
        hmid, hmain, sub_self]
    · exact ((stF x).map_isZero (hG (n + 1) (by omega))).eq_of_src _ _
  have htop_N : ∀ (p : Finset.Icc n₀ n), p.1 = n →
      ∃ α : (stF x).obj (godC (n - p.1).toNat (G.X p.1)) ⟶ (stF x).obj (G.X (n + 1)),
        (stF x).map (totIncl n₀ G n p) ≫ cInr f n ≫ N = α ≫ cInl f n := by
    intro ⟨pv, hpv⟩ hpn
    dsimp at hpn; subst hpn
    have hn0 : n₀ ≤ pv := (Finset.mem_Icc.mp hpv).1
    let e0 : godC (pv - pv).toNat (G.X pv) ⟶ godC 0 (G.X pv) := eqToHom (by congr 1; omega)
    let e0i : godC 0 (G.X pv) ⟶ godC (pv - pv).toNat (G.X pv) := eqToHom (by congr 1; omega)
    have hterm1 :
        (stF x).map (totIncl n₀ G pv ⟨pv, hpv⟩) ≫
          cInr f pv ≫ h pv (pv - 1) ≫ (mapCone f).d (pv - 1) pv =
        ((stF x).map e0 ≫ godRet (G.X pv) x ≫ (-(stF x).map (G.d pv (pv + 1)))) ≫ cInl f pv +
        ((stF x).map e0 ≫ godRet (G.X pv) x ≫ (stF x).map (godEta (G.X pv)) ≫ (stF x).map e0i) ≫
          (stF x).map (totIncl n₀ G pv ⟨pv, hpv⟩) ≫ cInr f pv := by
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, m + 1 = pv := ⟨pv - 1, by omega⟩
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub]
      have hh : h (m + 1) m = hv m := by
        dsimp only [h]; rw [dif_pos rfl, eqToHom_refl, Category.id_comp]
      rw [hh, ← Category.assoc (cInr f (m + 1)), ← Category.assoc, hIncl_hv]
      have hvt : hvTerm m ⟨m + 1, hpv⟩ =
          (stF x).map e0 ≫ godRet (G.X (m + 1)) x ≫ cInl f m := dif_pos rfl
      have hcd : cInl f m ≫ (mapCone f).d m (m + 1) =
          (-(stF x).map (G.d (m + 1) (m + 1 + 1))) ≫ cInl f (m + 1) +
            ((stF x).map (godEta (G.X (m + 1))) ≫
              (stF x).map e0i ≫ (stF x).map (totIncl n₀ G (m + 1) ⟨m + 1, hpv⟩)) ≫
              cInr f (m + 1) := by
        rw [cInl_mapCone_d f m, hIota_pos (m + 1) hn0]; rfl
      refine ((congrArg (· ≫ (mapCone f).d m (m + 1)) hvt).trans ?_)
      refine ((Category.assoc _ _ _).trans
        (congrArg ((stF x).map e0 ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (godRet (G.X (m + 1)) x ≫ ·) hcd).trans
              (Preadditive.comp_add _ _ _ _ _ _))))).trans
        ((Preadditive.comp_add _ _ _ _ _ _).trans ?_)
      simp only [Category.assoc]
      refine congrArg₂ (· + ·) (congrArg _ (Category.assoc _ _ _).symm) ?_
      exact congrArg _ ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    have hterm2 :
        (stF x).map (totIncl n₀ G pv ⟨pv, hpv⟩) ≫
          cInr f pv ≫ (mapCone f).d pv (pv + 1) ≫ h (pv + 1) pv =
        ((stF x).map (godCMap (pv - pv).toNat (G.d pv (pv + 1))) ≫
          (stF x).map (eqToHom (by congr 1; omega) :
            godC (pv - pv).toNat (G.X (pv + 1)) ⟶ godC 0 (G.X (pv + 1))) ≫
          godRet (G.X (pv + 1)) x) ≫ cInl f pv +
        ((stF x).map e0 ≫ (stF x).map (godD 0 (G.X pv)) ≫ godK 0 (G.X pv) x ≫ (stF x).map e0i) ≫
          (stF x).map (totIncl n₀ G pv ⟨pv, hpv⟩) ≫ cInr f pv := by
      have hh : h (pv + 1) pv = hv pv := by
        dsimp only [h]; rw [dif_pos rfl, eqToHom_refl, Category.id_comp]
      rw [hh, ← Category.assoc (cInr f pv), cInr_mapCone_d f pv, hstT_d pv,
        Category.assoc, ← Category.assoc ((stF x).map (totIncl n₀ G pv ⟨pv, hpv⟩)),
        ← (stF x).map_comp, totIncl_totStep]
      simp only [Functor.map_add, Functor.map_zsmul, Functor.map_comp, Preadditive.add_comp,
        Preadditive.zsmul_comp, Category.assoc]
      rw [hIncl_hv, hIncl_hv]
      have hne : pv ≠ pv + 1 := by omega
      dsimp only [totHvTerm]; rw [dif_pos rfl, dif_neg hne]
      simp only [Preadditive.comp_zsmul, smul_smul, zsign_mul_self, one_zsmul,
        ← (stF x).map_comp_assoc, eqToHom_trans]
      congr 1
      · rw [(stF x).map_comp_assoc]; exact congrArg _ (Category.assoc _ _ _).symm
      have hmid0 := congrArg (· ≫ (stF x).map (totIncl n₀ G pv ⟨pv, hpv⟩) ≫ cInr f pv)
        (godD_godK_cast (G.X pv) x (pv - pv).toNat 0 (by omega))
      rw [eqToHom_refl, Category.comp_id, (stF x).map_comp_assoc]
      exact hmid0.trans (by simp only [e0, e0i, Functor.map_comp, Category.assoc])
    exact cancel_mid_exists _ _ _ _ _ _ _ _ _
      (by simp only [N, Preadditive.comp_sub, Preadditive.comp_add, Category.comp_id])
      hterm1 hterm2 (godRet_cancel_eq (G.X pv) x (pv - pv).toNat (by omega))
  have hlow_N : ∀ (p : Finset.Icc n₀ n) (hlt : p.1 < n),
      let p1 : Finset.Icc n₀ n :=
        ⟨p.1 + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp p.2).1; omega, by omega⟩⟩
      ∃ β : (stF x).obj (godC (n - p.1).toNat (G.X p.1)) ⟶
          (stF x).obj (godC (n - p1.1).toNat (G.X p1.1)),
        (stF x).map (totIncl n₀ G n p) ≫ cInr f n ≫ N =
          β ≫ (stF x).map (totIncl n₀ G n p1) ≫ cInr f n := fun p hlt => by
    have hN : N = (eqToHom (by rw [show n - 1 + 1 = n by omega]) ≫ hv (n - 1)) ≫
        (mapCone f).d (n - 1) n + (mapCone f).d n (n + 1) ≫ hv n - 𝟙 ((mapCone f).X n) := by
      dsimp only [N, h]
      rw [dif_pos (by omega : n - 1 + 1 = n), dif_pos rfl, eqToHom_refl, Category.id_comp]
    rw [hN]; exact totIota_hlow n₀ G hG x n p hlt
  refine ⟨(n - n₀).toNat + 2,
    cone_endPow_zero_of_flag f n₀ n N
      (fun p => (stF x).obj (godC (n - p.1).toNat (G.X p.1)))
      (fun p => (stF x).map (totIncl n₀ G n p))
      (fun p => (stF x).map (totProj n₀ G n p))
      (by
        have hs := congrArg (fun u => (stF x).map u) (sum_totProj_totIncl n₀ G n)
        rw [Functor.map_sum, (stF x).map_id] at hs
        simpa only [Functor.map_comp] using hs)
      hinl_N htop_N hlow_N⟩

/-! ### `W`-locality of `skyProd` complexes and `totComplex` -/

private noncomputable def skyHomotopyRec {K E : CochainComplex (Sh X k) ℤ}
    (Hx : ∀ (x : X) (i j : ℤ), (stF x).obj (K.X i) ⟶ (stF x).obj (K.X j))
    (F : ℤ → X → ModuleCat.{u} k) (hEX : ∀ n : ℤ, E.X n = skyProd (F n)) (φ : K ⟶ E) :
    ∀ (_ : ℕ) (n : ℤ), K.X n ⟶ E.X (n - 1)
  | 0, _ => 0
  | r + 1, n =>
    homToSky (fun x =>
      Hx x n (n - 1) ≫
        skyToHom (E := F (n - 1))
          ((φ.f (n - 1) - skyHomotopyRec Hx F hEX φ r (n - 1) ≫ E.d (n - 1 - 1) (n - 1)) ≫
            eqToHom (hEX (n - 1))) x) ≫
      eqToHom (hEX (n - 1)).symm

/-- Any cochain map from a bounded-below stalkwise-contractible complex into a complex of
`skyProd` sheaves is null-homotopic. -/
private lemma nonempty_homotopy_zero_of_skyProd (K : CochainComplex (Sh X k) ℤ) (m₀ : ℤ)
    (hK : ∀ n < m₀, IsZero (K.X n))
    (hcontr : ∀ x : X,
      Nonempty (Homotopy (𝟙 (((stF x).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) 0))
    (F : ℤ → X → ModuleCat.{u} k) (E : CochainComplex (Sh X k) ℤ)
    (hEX : ∀ n : ℤ, E.X n = skyProd (F n)) (φ : K ⟶ E) :
    Nonempty (Homotopy φ 0) := by
  let Hx : ∀ (x : X) (i j : ℤ), (stF x).obj (K.X i) ⟶ (stF x).obj (K.X j) :=
    fun x i j => (Classical.choice (hcontr x)).hom i j
  have hHx : ∀ (x : X) (n : ℤ),
      Hx x n (n - 1) ≫ (stF x).map (K.d (n - 1) n) +
        (stF x).map (K.d n (n + 1)) ≫ Hx x (n + 1) n = 𝟙 ((stF x).obj (K.X n)) :=
    fun x n => homotopy_id_zero_comm (Classical.choice (hcontr x)) n
  have hstep_gen : ∀ (r : ℕ) (n : ℤ),
      K.d (n - 1) n ≫ (φ.f n - skyHomotopyRec Hx F hEX φ r n ≫ E.d (n - 1) n) = 0 →
      K.d n (n + 1) ≫ skyHomotopyRec Hx F hEX φ (r + 1) (n + 1) ≫
          (eqToHom (by congr 1; omega) : E.X (n + 1 - 1) ⟶ E.X n) =
        φ.f n - skyHomotopyRec Hx F hEX φ r n ≫ E.d (n - 1) n := by
    intro r n hψ
    have hrec : ∀ (m : ℤ) (hm : m = n),
        skyHomotopyRec Hx F hEX φ (r + 1) (n + 1) ≫
            (eqToHom (by congr 1; omega) : E.X (n + 1 - 1) ⟶ E.X n) =
          homToSky (fun x => Hx x (n + 1) m ≫
            skyToHom (E := F m)
              ((φ.f m - skyHomotopyRec Hx F hEX φ r m ≫ E.d (m - 1) m) ≫
                eqToHom (hEX m)) x) ≫
            eqToHom (hEX m).symm ≫ (eqToHom (by rw [hm]) : E.X m ⟶ E.X n) := by
      intro m hm
      change (homToSky (fun x => Hx x (n + 1) (n + 1 - 1) ≫ _) ≫ _) ≫ _ = _
      have he : n + 1 - 1 = m := by omega
      generalize_proofs pf1 pf2; revert pf1 pf2; rw [he]; intro _ _; simp [Category.assoc]
    rw [hrec n rfl, eqToHom_refl, Category.comp_id]
    apply (cancel_mono (eqToHom (hEX n))).mp
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    refine sky_hom_ext (E := F n) fun x => ?_
    rw [skyToHom_comp, skyToHom_homToSky, ← Category.assoc,
      eq_sub_iff_add_eq'.mpr (hHx x n), Preadditive.sub_comp, Category.id_comp,
      Category.assoc, ← skyToHom_comp, ← Category.assoc, hψ, zero_comp, skyToHom_zero,
      comp_zero, sub_zero]
  have hsNat : ∀ (r : ℕ) (n : ℤ), n = m₀ + r →
      skyHomotopyRec Hx F hEX φ r n ≫ E.d (n - 1) n +
        K.d n (n + 1) ≫ skyHomotopyRec Hx F hEX φ (r + 1) (n + 1) ≫
          (eqToHom (by congr 1; omega) : E.X (n + 1 - 1) ⟶ E.X n) = φ.f n := by
    intro r
    induction r with
    | zero =>
      intro n hn
      rw [hstep_gen 0 n ((hK (n - 1) (by omega)).eq_of_src _ _), add_sub_cancel]
    | succ r ih =>
      intro n hn
      have ih0 := ih (n - 1) (by push_cast at hn; omega)
      have he : n - 1 + 1 = n := by omega
      have ih0' : skyHomotopyRec Hx F hEX φ r (n - 1) ≫ E.d (n - 1 - 1) (n - 1) +
          K.d (n - 1) n ≫ skyHomotopyRec Hx F hEX φ (r + 1) n = φ.f (n - 1) := by
        rw [← ih0]; congr 1
        generalize_proofs pf; revert pf; rw [he]; intro; simp
      have hψ : K.d (n - 1) n ≫
          (φ.f n - skyHomotopyRec Hx F hEX φ (r + 1) n ≫ E.d (n - 1) n) = 0 := by
        rw [Preadditive.comp_sub, ← φ.comm (n - 1) n, ← ih0', Preadditive.add_comp,
          Category.assoc, E.d_comp_d, comp_zero, zero_add, Category.assoc, sub_self]
      rw [hstep_gen (r + 1) n hψ, add_sub_cancel]
  refine ⟨
    { hom := fun i j =>
        if h : m₀ ≤ i ∧ j + 1 = i then
          skyHomotopyRec Hx F hEX φ (i - m₀).toNat i ≫ eqToHom (by congr 1; omega)
        else 0
      zero := fun i j hij => dif_neg fun h => hij h.2
      comm := fun n => by
        by_cases hn : m₀ ≤ n
        · rw [HomologicalComplex.zero_f_apply, add_zero,
            dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
            prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega),
            dif_pos ⟨by omega, rfl⟩, dif_pos ⟨hn, by omega⟩, eqToHom_refl, Category.comp_id]
          have hr : (n + 1 - m₀).toNat = (n - m₀).toNat + 1 := by omega
          rw [hr, add_comm]
          exact (hsNat (n - m₀).toNat n (by omega)).symm
        · exact (hK n (by omega)).eq_of_src _ _ }⟩

/-- Simple degree-`+1` shifted cochain complex (preserving `skyProd` terms). -/
private noncomputable def shiftOne {D : Type*} [Category* D] [Abelian D]
    (E : CochainComplex D ℤ) : CochainComplex D ℤ where
  X n := E.X (n + 1)
  d i j := -E.d (i + 1) (j + 1)
  shape i j hij := by
    rw [E.shape (i + 1) (j + 1) (by change ¬ i + 1 + 1 = j + 1; change ¬ i + 1 = j at hij; omega),
      neg_zero]
  d_comp_d' _ _ _ _ _ := by simp

private lemma contractible_of_iso {D : Type*} [Category* D] [Abelian D]
    {K L : CochainComplex D ℤ} (e : K ≅ L) (Hc : Homotopy (𝟙 L) 0) :
    Nonempty (Homotopy (𝟙 K) 0) :=
  ⟨{ hom := fun i j => if j + 1 = i then e.hom.f i ≫ Hc.hom i j ≫ e.inv.f j else 0
     zero := fun i j hij => if_neg hij
     comm := fun n => by
       have hc := homotopy_id_zero_comm Hc n
       rw [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, add_zero,
         dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
         prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega),
         if_pos rfl, if_pos (by omega)]
       calc 𝟙 (K.X n) = e.hom.f n ≫ 𝟙 (L.X n) ≫ e.inv.f n := by
             rw [Category.id_comp, ← HomologicalComplex.comp_f, e.hom_inv_id,
               HomologicalComplex.id_f]
         _ = e.hom.f n ≫ (Hc.hom n (n - 1) ≫ L.d (n - 1) n +
               L.d n (n + 1) ≫ Hc.hom (n + 1) n) ≫ e.inv.f n := by rw [hc]
         _ = _ := by
             simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
             rw [← e.inv.comm (n - 1) n, ← Category.assoc (K.d n (n + 1)), ← e.hom.comm n (n + 1)]
             simp only [Category.assoc]; exact add_comm _ _ }⟩

private lemma cone_surj_of_homotopy {D : Type*} [Category* D] [Abelian D]
    {A B E : CochainComplex D ℤ} (f : A ⟶ B) (α : A ⟶ E) :
    ∃ φ : mapCone f ⟶ shiftOne E,
      ∀ _ : Homotopy φ 0, ∃ β : B ⟶ E, Nonempty (Homotopy α (f ≫ β)) := by
  let φ : mapCone f ⟶ shiftOne E :=
    { f := fun n => cFst f n ≫ α.f (n + 1)
      comm' := fun i j hij => by
        subst hij
        apply cone_ext_src f
        · change cInl f i ≫ (cFst f i ≫ α.f (i + 1)) ≫ (-E.d (i + 1) (i + 1 + 1)) =
            cInl f i ≫ (mapCone f).d i (i + 1) ≫ cFst f (i + 1) ≫ α.f (i + 1 + 1)
          rw [← Category.assoc (cInl f i) ((mapCone f).d i (i + 1)), cInl_mapCone_d]
          simp only [Preadditive.add_comp, Category.assoc, cInl_cFst_assoc, cInr_cFst_assoc,
            comp_zero, add_zero, Preadditive.comp_neg, Preadditive.neg_comp,
            α.comm (i + 1) (i + 1 + 1)]
        · change cInr f i ≫ (cFst f i ≫ α.f (i + 1)) ≫ (-E.d (i + 1) (i + 1 + 1)) =
            cInr f i ≫ (mapCone f).d i (i + 1) ≫ cFst f (i + 1) ≫ α.f (i + 1 + 1)
          rw [← Category.assoc (cInr f i) ((mapCone f).d i (i + 1)), cInr_mapCone_d]
          simp only [Category.assoc, cInr_cFst_assoc, comp_zero] }
  refine ⟨φ, fun H => ?_⟩
  let kH : ∀ n : ℤ, (mapCone f).X n ⟶ E.X (n - 1 + 1) := fun n => H.hom n (n - 1)
  let kH1 : ∀ n : ℤ, (mapCone f).X (n + 1) ⟶ E.X (n + 1) := fun n => H.hom (n + 1) n
  have hH : ∀ n : ℤ, cFst f n ≫ α.f (n + 1) =
      kH n ≫ (-E.d (n - 1 + 1) (n + 1)) + (mapCone f).d n (n + 1) ≫ kH1 n :=
    fun n => homotopy_zero_comm H n
  let ePrev : ∀ n : ℤ, E.X (n - 1 + 1) ⟶ E.X n := fun n => eqToHom (by congr 1; omega)
  have heD : ∀ n : ℤ, ePrev n ≫ E.d n (n + 1) = E.d (n - 1 + 1) (n + 1) :=
    fun _ => eqToHom_d (by omega)
  have hk1 : ∀ n : ℤ, kH (n + 1) ≫ ePrev (n + 1) = kH1 n := fun n => by
    have hsub : n + 1 - 1 = n := by omega
    dsimp only [kH, kH1, ePrev]
    have hgen : ∀ (m : ℤ) (hm : m = n),
        (H.hom (n + 1) m : (mapCone f).X (n + 1) ⟶ E.X (m + 1)) ≫
          (eqToHom (by rw [hm]) : E.X (m + 1) ⟶ E.X (n + 1)) = H.hom (n + 1) n :=
      fun m hm => by subst hm; exact Category.comp_id _
    exact hgen (n + 1 - 1) hsub
  let β : B ⟶ E :=
    { f := fun n => cInr f n ≫ kH n ≫ ePrev n
      comm' := fun i j hij => by
        subst hij
        have c := congrArg (cInr f i ≫ ·) (hH i)
        rw [cInr_cFst_assoc, Preadditive.comp_add,
          ← Category.assoc (cInr f i) ((mapCone f).d i (i + 1)), cInr_mapCone_d,
          Preadditive.comp_neg, Preadditive.comp_neg] at c
        change (cInr f i ≫ kH i ≫ ePrev i) ≫ E.d i (i + 1) =
          B.d i (i + 1) ≫ cInr f (i + 1) ≫ kH (i + 1) ≫ ePrev (i + 1)
        rw [Category.assoc, Category.assoc, heD i, hk1 i]
        simp only [Category.assoc] at c ⊢
        exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact (add_comm _ _).trans c.symm)).symm }
  refine ⟨β, ⟨
    { hom := fun i j => if hij : j + 1 = i then
        -((eqToHom (by rw [hij]) : A.X i ⟶ A.X (j + 1)) ≫ cInl f j ≫ kH j ≫ ePrev j)
      else 0
      zero := fun i j hij => dif_neg hij
      comm := fun m => by
        obtain ⟨n, rfl⟩ : ∃ n : ℤ, n + 1 = m := ⟨m - 1, by omega⟩
        have c := congrArg (cInl f n ≫ ·) (hH n)
        rw [cInl_cFst_assoc, Preadditive.comp_add,
          ← Category.assoc (cInl f n) ((mapCone f).d n (n + 1)), cInl_mapCone_d,
          Preadditive.add_comp, Preadditive.neg_comp, Preadditive.comp_neg,
          Preadditive.comp_neg] at c
        rw [HomologicalComplex.comp_f,
          dNext_eq _ (show (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
          dif_pos rfl, dif_pos rfl]
        dsimp only [β]
        simp only [eqToHom_refl, Category.id_comp, Preadditive.neg_comp, Preadditive.comp_neg,
          Category.assoc, hk1 n, heD n] at c ⊢
        rw [c]; abel }⟩⟩

private lemma cone_inj_of_homotopy {D : Type*} [Category* D] [Abelian D]
    {A B E : CochainComplex D ℤ} (f : A ⟶ B) (δ : B ⟶ E) (h : Homotopy (f ≫ δ) 0) :
    ∃ φ : mapCone f ⟶ E, ∀ _ : Homotopy φ 0, Nonempty (Homotopy δ 0) := by
  let φ : mapCone f ⟶ E :=
    { f := fun n => cFst f n ≫ h.hom (n + 1) n + cSnd f n ≫ δ.f n
      comm' := fun i j hij => by
        subst hij
        apply cone_ext_src f
        · have h1 := homotopy_zero_comm h (i + 1)
          rw [HomologicalComplex.comp_f, show i + 1 - 1 = i by omega] at h1
          change cInl f i ≫ (cFst f i ≫ h.hom (i + 1) i + cSnd f i ≫ δ.f i) ≫ E.d i (i + 1) =
            cInl f i ≫ (mapCone f).d i (i + 1) ≫
              (cFst f (i + 1) ≫ h.hom (i + 1 + 1) (i + 1) + cSnd f (i + 1) ≫ δ.f (i + 1))
          rw [← Category.assoc (cInl f i) ((mapCone f).d i (i + 1)), cInl_mapCone_d]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            cInl_cFst_assoc, cInl_cSnd_assoc, cInr_cFst_assoc, cInr_cSnd_assoc,
            comp_zero, add_zero, zero_add, Preadditive.neg_comp, neg_zero]
          rw [h1]; abel
        · change cInr f i ≫ (cFst f i ≫ h.hom (i + 1) i + cSnd f i ≫ δ.f i) ≫ E.d i (i + 1) =
            cInr f i ≫ (mapCone f).d i (i + 1) ≫
              (cFst f (i + 1) ≫ h.hom (i + 1 + 1) (i + 1) + cSnd f (i + 1) ≫ δ.f (i + 1))
          rw [← Category.assoc (cInr f i) ((mapCone f).d i (i + 1)), cInr_mapCone_d]
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
            cInr_cFst_assoc, cInr_cSnd_assoc, comp_zero, zero_add]
          exact δ.comm i (i + 1) }
  refine ⟨φ, fun H => ⟨
    { hom := fun i j => if j + 1 = i then cInr f i ≫ H.hom i j else 0
      zero := fun i j hij => if_neg hij
      comm := fun n => by
        have c := congrArg (cInr f n ≫ ·) (homotopy_zero_comm H n)
        have hL : cInr f n ≫ φ.f n = δ.f n := by
          simp only [φ, Preadditive.comp_add, cInr_cFst_assoc, cInr_cSnd_assoc, zero_add]
        rw [hL, Preadditive.comp_add, ← Category.assoc (cInr f n) ((mapCone f).d n (n + 1)),
          cInr_mapCone_d] at c
        rw [HomologicalComplex.zero_f_apply, add_zero,
          dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
          prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by change n - 1 + 1 = n; omega),
          if_pos rfl, if_pos (by omega), c]
        simp only [Category.assoc]; exact add_comm _ _ }⟩⟩

private lemma skyProd_isWLocal_aux (F : ℤ → X → ModuleCat.{u} k)
    (E : CochainComplex (Sh X k) ℤ) (hEX : ∀ n : ℤ, E.X n = skyProd (F n))
    {A B : CochainComplex (Sh X k) ℤ} (f : A ⟶ B)
    (mA : ℤ) (hmA : ∀ n < mA, IsZero (A.X n))
    (mB : ℤ) (hmB : ∀ n < mB, IsZero (B.X n))
    (hfw : ∀ x : X, IsIso ((HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map
      (((stF x).mapHomologicalComplex (ComplexShape.up ℤ)).map f))) :
    let Q := HomotopyCategory.quotient (Sh X k) (ComplexShape.up ℤ)
    Function.Bijective (fun u : Q.obj B ⟶ Q.obj E => Q.map f ≫ u) := by
  intro Q
  let m₀ : ℤ := min mA mB - 1
  have hcone_bdd : ∀ n < m₀, IsZero ((mapCone f).X n) := fun n hn =>
    isZero_mapCone f (hmA (n + 1) (by omega)) (hmB n (by omega))
  have hcone_contr : ∀ x : X,
      Nonempty (Homotopy
        (𝟙 (((stF x).mapHomologicalComplex (ComplexShape.up ℤ)).obj (mapCone f))) 0) := fun x => by
    obtain ⟨Hc⟩ := cone_contractible_of_isIso _ (hfw x)
    exact contractible_of_iso (mapConeFunctorIso (stF x) f) Hc
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    obtain ⟨β₁, rfl⟩ := Q.map_surjective u₁
    obtain ⟨β₂, rfl⟩ := Q.map_surjective u₂
    have h0 : Q.map (f ≫ (β₁ - β₂)) = Q.map 0 := by
      rw [Preadditive.comp_sub, Q.map_sub, Q.map_comp, Q.map_comp, Q.map_zero, sub_eq_zero]
      exact hu
    obtain ⟨φ, hφ⟩ := cone_inj_of_homotopy f (β₁ - β₂) (HomotopyCategory.homotopyOfEq _ _ h0)
    obtain ⟨H⟩ := nonempty_homotopy_zero_of_skyProd.{u} (mapCone f) m₀ hcone_bdd hcone_contr
      F E hEX φ
    obtain ⟨hδ⟩ := hφ H
    exact sub_eq_zero.mp (by
      rw [← Q.map_sub, ← Q.map_zero]
      exact HomotopyCategory.eq_of_homotopy _ _ hδ)
  · intro v
    obtain ⟨α, rfl⟩ := Q.map_surjective v
    obtain ⟨φ, hφ⟩ := cone_surj_of_homotopy f α
    obtain ⟨H⟩ := nonempty_homotopy_zero_of_skyProd.{u} (mapCone f) m₀ hcone_bdd hcone_contr
      (fun n => F (n + 1)) (shiftOne E) (fun n => hEX (n + 1)) φ
    obtain ⟨β, ⟨hα⟩⟩ := hφ H
    exact ⟨Q.map β, (Q.map_comp f β).symm.trans (HomotopyCategory.eq_of_homotopy _ _ hα).symm⟩

/-- Precomposition with any bounded-below pointwise homotopy equivalence into `totComplex n₀ G` is
bijective in the homotopy category. -/
private lemma totComplex_isWLocal (n₀ : ℤ) (G : CochainComplex (Sh X k) ℤ)
    {A B : KPlus X k} (w : A ⟶ B) (hw : pointwiseHomotopyEquiv X k w) :
    let Q := HomotopyCategory.quotient (Sh X k) (ComplexShape.up ℤ)
    Function.Bijective (fun u : B.obj ⟶ Q.obj (totComplex n₀ G) => w.hom ≫ u) := by
  intro Q
  obtain ⟨f, hf⟩ := Q.map_surjective w.hom
  obtain ⟨mA, hmA⟩ := A.property
  obtain ⟨mB, hmB⟩ := B.property
  have hEX : ∀ n : ℤ, (totComplex n₀ G).X n = skyProd (totFib n₀ G n) := fun _ => rfl
  have hbij : Function.Bijective (fun u : B.obj ⟶ Q.obj (totComplex n₀ G) => Q.map f ≫ u) :=
    skyProd_isWLocal_aux (totFib n₀ G) (totComplex n₀ G) hEX f mA hmA mB hmB (fun x => by
      have hx := hw x; rw [← hf] at hx; exact hx)
  rwa [hf] at hbij

end SheafMain

/-! ### General local-smallness criterion for localizations with right `W`-local replacements -/

private lemma locallySmall_of_rightLocal.{v}
    {C : Type v} [Category.{u} C] (W : MorphismProperty C)
    (hrep : ∀ B₀ : C, ∃ (R : C) (ι : B₀ ⟶ R),
      W ι ∧ ∀ {A B : C} (w : A ⟶ B), W w → Function.Bijective (fun u : B ⟶ R => w ≫ u)) :
    LocallySmall.{u} W.Localization := by
  refine ⟨fun A B => ?_⟩
  have : W.Q.EssSurj := Localization.essSurj W.Q W
  let B₀ : C := W.Q.objPreimage B
  let eB : W.Q.obj B₀ ≅ B := W.Q.objObjPreimageIso B
  obtain ⟨R, ι, hι, hloc⟩ := hrep B₀
  have hInv : W.op.IsInvertedBy (yoneda.obj R) := fun {_ _} w hw => by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hloc w.unop hw
  let F : W.Localizationᵒᵖ ⥤ Type u := Localization.lift (yoneda.obj R) hInv W.Q.op
  let eF : W.Q.op ⋙ F ≅ yoneda.obj R := Localization.fac (yoneda.obj R) hInv W.Q.op
  have : IsIso (W.Q.map ι) := Localization.inverts W.Q W ι hι
  let u₀ : F.obj (op (W.Q.obj B₀)) := eF.inv.app (op B₀) ι
  let G₁ : W.Localizationᵒᵖ ⥤ Type (max u v) :=
    { obj := fun Z => ULift.{v, u} (F.obj Z)
      map := fun f => TypeCat.ofHom fun s => ULift.up (F.map f s.down) }
  let G₂ : W.Localizationᵒᵖ ⥤ Type (max u v) := yoneda.obj (W.Q.obj B₀)
  let τ : W.Q.op ⋙ G₁ ⟶ W.Q.op ⋙ G₂ :=
    { app := fun Z => TypeCat.ofHom fun s =>
        W.Q.map (eF.hom.app Z s.down) ≫ inv (W.Q.map ι)
      naturality := fun {Z₁ Z₂} f => by
        ext s
        have hnat := ConcreteCategory.congr_hom (eF.hom.naturality f) s.down
        change W.Q.map (eF.hom.app Z₂ (F.map (W.Q.map f.unop).op s.down)) ≫ inv (W.Q.map ι) =
          W.Q.map f.unop ≫ W.Q.map (eF.hom.app Z₁ s.down) ≫ inv (W.Q.map ι)
        change eF.hom.app Z₂ (F.map (W.Q.map f.unop).op s.down) =
          f.unop ≫ eF.hom.app Z₁ s.down at hnat
        rw [hnat, W.Q.map_comp, Category.assoc] }
  let Ψ : G₁ ⟶ G₂ := Localization.liftNatTrans W.Q.op W.op (W.Q.op ⋙ G₁) (W.Q.op ⋙ G₂) G₁ G₂ τ
  have hΨ₀ : (Ψ.app (op (W.Q.obj B₀))).hom (ULift.up u₀) = 𝟙 (W.Q.obj B₀) := by
    have happ := Localization.liftNatTrans_app W.Q.op W.op (W.Q.op ⋙ G₁) (W.Q.op ⋙ G₂) G₁ G₂ τ
      (op B₀)
    have happ' : (Ψ.app (op (W.Q.obj B₀))).hom (ULift.up u₀) =
        W.Q.map (eF.hom.app (op B₀) u₀) ≫ inv (W.Q.map ι) := by
      simpa [Ψ, τ, Localization.Lifting.iso] using
        congrArg (fun φ : G₁.obj (op (W.Q.obj B₀)) ⟶ G₂.obj (op (W.Q.obj B₀)) =>
          φ.hom (ULift.up u₀)) happ
    have hinv : eF.hom.app (op B₀) u₀ = ι :=
      ConcreteCategory.congr_hom (eF.inv_hom_id_app (op B₀)) ι
    rw [happ', hinv, IsIso.hom_inv_id]
  let Φ : (A ⟶ B) → F.obj (op A) := fun α => F.map (α ≫ eB.inv).op u₀
  have hΦ_inj : Function.Injective Φ := by
    intro α₁ α₂ hα
    have hleft : ∀ α : A ⟶ B, (Ψ.app (op A)).hom (ULift.up (Φ α)) = α ≫ eB.inv := fun α => by
      have hnat := congrArg (fun φ : G₁.obj (op (W.Q.obj B₀)) ⟶ G₂.obj (op A) =>
        φ.hom (ULift.up u₀)) (Ψ.naturality (α ≫ eB.inv).op)
      change (Ψ.app (op A)).hom (ULift.up (Φ α)) =
        (α ≫ eB.inv) ≫ (Ψ.app (op (W.Q.obj B₀))).hom (ULift.up u₀) at hnat
      rw [hnat, hΨ₀, Category.comp_id]
    have h12 : α₁ ≫ eB.inv = α₂ ≫ eB.inv := by rw [← hleft α₁, ← hleft α₂, hα]
    exact (cancel_mono eB.inv).mp h12
  exact small_of_injective hΦ_inj

private lemma main_proof (X : Type u) [TopologicalSpace X] (k : Type u) [CommRing k] :
    LocallySmall.{u} (pointwiseHomotopyEquiv X k).Localization := by
  refine locallySmall_of_rightLocal (pointwiseHomotopyEquiv X k) fun B₀ => ?_
  obtain ⟨n₀, hn₀⟩ := B₀.property
  let Q := HomotopyCategory.quotient (Sh X k) (ComplexShape.up ℤ)
  let R : KPlus X k := ⟨Q.obj (totComplex n₀ B₀.obj.as), ⟨n₀, fun _ hn => isZero_totObj _ _ hn⟩⟩
  let ι : B₀ ⟶ R := ObjectProperty.homMk (Q.map (totIota n₀ B₀.obj.as hn₀))
  refine ⟨R, ι, totIota_isPointwiseEquiv n₀ B₀.obj.as hn₀, fun w hw => ?_⟩
  have hbij := totComplex_isWLocal n₀ B₀.obj.as w hw
  exact ⟨fun _ _ hu => InducedCategory.hom_ext (hbij.1 (congrArg (·.hom) hu)),
    fun v => let ⟨u, hu⟩ := hbij.2 v.hom;
      ⟨ObjectProperty.homMk u, InducedCategory.hom_ext hu⟩⟩

end Mo468408Proof

/-- Iversen's category `G⁺(X; k)`, the localization of `K⁺(X; k)` at pointwise homotopy
equivalences, is locally small for every topological space `X` and commutative ring `k`. -/
theorem OMA.solution : type_of% @OMA.S_mo_468408.main :=
  fun X _ k _ => Mo468408Proof.main_proof X k
