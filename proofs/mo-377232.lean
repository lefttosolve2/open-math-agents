import OMAStatements.S_mo_377232
import Mathlib

namespace Mo377232Proof

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace OMA.S_mo_377232

/-! ### Local trivializations, gluing of module morphisms, and cocycle line bundles -/

/-- Ring restriction `Γ(X, V) →+* Γ(X, U)` for `U ≤ V`. -/
private noncomputable abbrev resRing {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :
    Γ(X, V) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- Module section restriction `Γ(M, V) → Γ(M, U)` for `U ≤ V`. -/
private noncomputable abbrev resMod {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (h : U ≤ V) (m : Γ(M, V)) : Γ(M, U) :=
  M.presheaf.map (homOfLE h).op m

private lemma resRing_id {X : Scheme.{u}} (U : X.Opens) (r : Γ(X, U)) :
    resRing (le_refl U) r = r := by
  change (X.presheaf.map (𝟙 (op U))) r = r
  rw [X.presheaf.map_id]; rfl

private lemma resRing_comp {X : Scheme.{u}} {U V W : X.Opens} (h₁ : U ≤ V) (h₂ : V ≤ W)
    (r : Γ(X, W)) : resRing h₁ (resRing h₂ r) = resRing (h₁.trans h₂) r := by
  change (X.presheaf.map (homOfLE h₂).op ≫ X.presheaf.map (homOfLE h₁).op) r = _
  rw [← X.presheaf.map_comp]; rfl

private lemma resMod_id {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) (m : Γ(M, U)) :
    resMod M (le_refl U) m = m := by
  change (M.presheaf.map (𝟙 (op U))) m = m
  rw [M.presheaf.map_id]; rfl

private lemma resMod_comp {X : Scheme.{u}} (M : X.Modules) {U V W : X.Opens}
    (h₁ : U ≤ V) (h₂ : V ≤ W) (m : Γ(M, W)) :
    resMod M h₁ (resMod M h₂ m) = resMod M (h₁.trans h₂) m := by
  change (M.presheaf.map (homOfLE h₂).op ≫ M.presheaf.map (homOfLE h₁).op) m = _
  rw [← M.presheaf.map_comp]; rfl

private lemma resMod_add {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (a b : Γ(M, V)) : resMod M h (a + b) = resMod M h a + resMod M h b :=
  map_add (M.presheaf.map (homOfLE h).op).hom a b

private lemma resMod_zero {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : U ≤ V) :
    resMod M h 0 = 0 :=
  map_zero (M.presheaf.map (homOfLE h).op).hom

private lemma resMod_smul {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (h : U ≤ V)
    (r : Γ(X, V)) (m : Γ(M, V)) :
    resMod M h (r • m) = resRing h r • resMod M h m :=
  Scheme.Modules.map_smul M (homOfLE h) r m


private lemma hom_res {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {U V : X.Opens} (h : U ≤ V) (m : Γ(M, V)) :
    φ.app U (resMod M h m) = resMod N h (φ.app V m) := by
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf φ).naturality (homOfLE h).op) m
  exact hn

private lemma sectionHom_app_apply {X : Scheme.{u}} {L : X.Modules} (s : L.sections)
    (U : X.Opens) (r : Γ(X, U)) :
    (sectionHom s).app U r = r • (show Γ(L, U) from s.val (op U)) := rfl

private lemma unitHom_app_apply {X : Scheme.{u}} {M : X.Modules} (α : structModule X ⟶ M)
    (U : X.Opens) (r : Γ(X, U)) :
    α.app U r = r • α.app U (1 : Γ(X, U)) := by
  have h : (r : Γ(structModule X, U)) = r • (1 : Γ(X, U)) := (mul_one r).symm
  conv_lhs => rw [h]
  exact Scheme.Modules.Hom.app_smul α r (1 : Γ(X, U))

private noncomputable def pushApp {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    {Q : T.Modules} (α : M ⟶ (Scheme.Modules.pushforward f).obj Q)
    (U : X.Opens) (m : Γ(M, U)) : Γ(Q, f ⁻¹ᵁ U) :=
  α.app U m

private lemma pushApp_smul {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    {Q : T.Modules} (α : M ⟶ (Scheme.Modules.pushforward f).obj Q)
    (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)) :
    pushApp α U (r • m) = f.app U r • pushApp α U m :=
  Scheme.Modules.Hom.app_smul α r m

private lemma pushApp_res {T X : Scheme.{u}} {f : T ⟶ X} {M : X.Modules}
    {Q : T.Modules} (α : M ⟶ (Scheme.Modules.pushforward f).obj Q)
    {U V : X.Opens} (h : U ≤ V) (m : Γ(M, V)) :
    pushApp α U (resMod M h m) = resMod Q (fun _ hx => h hx) (pushApp α V m) :=
  hom_res α h m

private noncomputable def pbUnitApp {T X : Scheme.{u}} (f : T ⟶ X) (L : X.Modules)
    (U : X.Opens) (m : Γ(L, U)) : Γ((Scheme.Modules.pullback f).obj L, f ⁻¹ᵁ U) :=
  pushApp (f := f) (Q := (Scheme.Modules.pullback f).obj L)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L) U m

private lemma pbUnitApp_smul {T X : Scheme.{u}} (f : T ⟶ X) (L : X.Modules)
    (U : X.Opens) (r : Γ(X, U)) (m : Γ(L, U)) :
    pbUnitApp f L U (r • m) = f.app U r • pbUnitApp f L U m :=
  Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L) r m

private lemma pbUnitApp_res {T X : Scheme.{u}} (f : T ⟶ X) (L : X.Modules)
    {U V : X.Opens} (h : U ≤ V) (m : Γ(L, V)) :
    pbUnitApp f L U (resMod L h m) =
      resMod ((Scheme.Modules.pullback f).obj L) (fun _ hx => h hx) (pbUnitApp f L V m) :=
  hom_res ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L) h m

private lemma module_gluing {X : Scheme.{u}} (N : X.Modules)
    {ι : Type*} (V : ι → X.Opens) (W : X.Opens) (hVW : ∀ i, V i ≤ W) (hcov : W ≤ ⨆ i, V i)
    (sf : ∀ i, Γ(N, V i))
    (hcompat : ∀ i j,
      resMod N (inf_le_left : V i ⊓ V j ≤ V i) (sf i) =
      resMod N (inf_le_right : V i ⊓ V j ≤ V j) (sf j)) :
    ∃! s : Γ(N, W), ∀ i, resMod N (hVW i) s = sf i :=
  TopCat.Sheaf.existsUnique_gluing' ⟨N.presheaf, N.isSheaf⟩
    V W (fun i => homOfLE (hVW i)) hcov sf hcompat

private lemma module_section_ext {X : Scheme.{u}} (N : X.Modules)
    {ι : Type*} (V : ι → X.Opens) (W : X.Opens) (hcov : W ≤ ⨆ i, V i)
    {s₁ s₂ : Γ(N, W)}
    (h : ∀ i, resMod N (inf_le_left : W ⊓ V i ≤ W) s₁ =
      resMod N (inf_le_left : W ⊓ V i ≤ W) s₂) : s₁ = s₂ :=
  (module_gluing N (fun i => W ⊓ V i) W (fun _ => inf_le_left)
    (fun x hx => by
      rcases Opens.mem_iSup.mp (hcov hx) with ⟨i, hxi⟩
      exact Opens.mem_iSup.mpr ⟨i, hx, hxi⟩)
    (fun i => resMod N inf_le_left s₁)
    (fun _ _ => by rw [resMod_comp, resMod_comp])).unique
    (fun _ => rfl) (fun i => (h i).symm)

private noncomputable def glueModuleHom {X : Scheme.{u}} (M N : X.Modules)
    {ι : Type*} (U : ι → X.Opens) (hcov : ⊤ ≤ ⨆ i, U i)
    (fn : ∀ (i : ι) (W : X.Opens), W ≤ U i → (Γ(M, W) →ₗ[Γ(X, W)] Γ(N, W)))
    (hnat : ∀ (i : ι) {W' W : X.Opens} (hW' : W' ≤ W) (hW : W ≤ U i) (m : Γ(M, W)),
      fn i W' (hW'.trans hW) (resMod M hW' m) = resMod N hW' (fn i W hW m))
    (hcompat : ∀ (i j : ι) (W : X.Opens) (hWi : W ≤ U i) (hWj : W ≤ U j) (m : Γ(M, W)),
      fn i W hWi m = fn j W hWj m) :
    { φ : M ⟶ N // ∀ (i : ι) (W : X.Opens) (hW : W ≤ U i) (m : Γ(M, W)),
        φ.app W m = fn i W hW m } := by
  have hex : ∀ (W : X.Opens) (m : Γ(M, W)),
      ∃! n : Γ(N, W), ∀ i,
        resMod N (inf_le_left : W ⊓ U i ≤ W) n =
          fn i (W ⊓ U i) inf_le_right (resMod M inf_le_left m) := by
    intro W m
    refine module_gluing N (fun i => W ⊓ U i) W (fun _ => inf_le_left)
      (fun x hx => by
        rcases Opens.mem_iSup.mp (hcov trivial) with ⟨i, hxi⟩
        exact Opens.mem_iSup.mpr ⟨i, hx, hxi⟩) _ fun i j => ?_
    rw [← hnat i inf_le_left inf_le_right, ← hnat j inf_le_right inf_le_right,
      resMod_comp, resMod_comp]
    exact hcompat i j _ (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) _
  let g (W : X.Opens) (m : Γ(M, W)) : Γ(N, W) := (hex W m).choose
  have hg (W : X.Opens) (m : Γ(M, W)) (i : ι) :
      resMod N (inf_le_left : W ⊓ U i ≤ W) (g W m) =
        fn i (W ⊓ U i) inf_le_right (resMod M inf_le_left m) :=
    (hex W m).choose_spec.1 i
  have huniq (W : X.Opens) (m : Γ(M, W)) (n : Γ(N, W))
      (hn : ∀ i, resMod N (inf_le_left : W ⊓ U i ≤ W) n =
        fn i (W ⊓ U i) inf_le_right (resMod M inf_le_left m)) : g W m = n :=
    ((hex W m).choose_spec.2 n hn).symm
  have hadd (W : X.Opens) (a b : Γ(M, W)) : g W (a + b) = g W a + g W b :=
    huniq W (a + b) (g W a + g W b) fun i => by
      rw [resMod_add, hg W a i, hg W b i, resMod_add, map_add]
  have hsmul (W : X.Opens) (r : Γ(X, W)) (a : Γ(M, W)) : g W (r • a) = r • g W a :=
    huniq W (r • a) (r • g W a) fun i => by
      rw [resMod_smul, hg W a i, resMod_smul, map_smul]
  let φPre : M.presheaf ⟶ N.presheaf :=
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := g W.unop
          map_zero' := huniq W.unop 0 0 fun i => by rw [resMod_zero, resMod_zero, map_zero]
          map_add' := hadd W.unop }
      naturality := fun {W₁ W₂} k => by
        ext (m : Γ(M, W₁.unop))
        change g W₂.unop (resMod M (leOfHom k.unop) m) = resMod N (leOfHom k.unop) (g W₁.unop m)
        exact huniq W₂.unop (resMod M (leOfHom k.unop) m)
          (resMod N (leOfHom k.unop) (g W₁.unop m)) fun i => by
            have hle : W₂.unop ⊓ U i ≤ W₁.unop ⊓ U i := inf_le_inf_right _ (leOfHom k.unop)
            rw [resMod_comp, ← resMod_comp N hle inf_le_left, hg W₁.unop m i,
              ← hnat i hle inf_le_right, resMod_comp, resMod_comp] }
  refine ⟨⟨PresheafOfModules.homMk φPre fun W => hsmul W.unop⟩,
    fun i W hW m => huniq W m (fn i W hW m) fun j => by
      rw [← hnat i inf_le_left hW]
      exact hcompat i j _ (inf_le_left.trans hW) inf_le_right _⟩

private lemma hom_ext_on_cover {X : Scheme.{u}} {M N : X.Modules}
    {ι : Type*} (U : ι → X.Opens) (hcov : ⊤ ≤ ⨆ i, U i) {φ ψ : M ⟶ N}
    (h : ∀ (i : ι) (W : X.Opens), W ≤ U i → ∀ m : Γ(M, W), φ.app W m = ψ.app W m) :
    φ = ψ := by
  ext W m
  refine module_section_ext N U W (le_top.trans hcov) fun i => ?_
  rw [← hom_res φ inf_le_left, ← hom_res ψ inf_le_left, h i (W ⊓ U i) inf_le_right]

private lemma epi_of_local_cancel {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    {ι : Type*} (U : ι → X.Opens) (hcov : ⊤ ≤ ⨆ i, U i)
    (hloc : ∀ (i : ι) (Z : X.Modules) (α β : N ⟶ Z), φ ≫ α = φ ≫ β →
      ∀ (W : X.Opens), W ≤ U i → ∀ n : Γ(N, W), α.app W n = β.app W n) :
    Epi φ :=
  ⟨fun {Z} α β h => hom_ext_on_cover U hcov fun i => hloc i Z α β h⟩

/-- Canonical unit morphism `𝒪_X ⟶ f_* 𝒪_T` sending `1 ↦ 1`. -/
private noncomputable def unitToPushUnit {T X : Scheme.{u}} (f : T ⟶ X) :
    structModule X ⟶ (Scheme.Modules.pushforward f).obj (structModule T) :=
  ((Scheme.Modules.pushforward f).obj (structModule T)).unitHomEquiv.symm
    { val := fun U => (1 : Γ(T, f ⁻¹ᵁ U.unop))
      property := fun {U₁ U₂} k =>
        map_one (resRing (show f ⁻¹ᵁ U₂.unop ≤ f ⁻¹ᵁ U₁.unop from fun _ hx => leOfHom k.unop hx)) }

/-- Canonical isomorphism `f^* 𝒪_X ≅ 𝒪_T` for any scheme morphism `f : T ⟶ X`. -/
private noncomputable def pullUnitIso {T X : Scheme.{u}} (f : T ⟶ X) :
    (Scheme.Modules.pullback f).obj (structModule X) ≅ structModule T := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  let P := (Scheme.Modules.pullback f).obj (structModule X)
  let secEq (Q : T.Modules) : ((Scheme.Modules.pushforward f).obj Q).sections ≃ Q.sections :=
    { toFun := fun s =>
        { val := fun V => resMod Q (le_top : V.unop ≤ f ⁻¹ᵁ ⊤) (s.val (op ⊤))
          property := fun {_ _} k => resMod_comp Q (leOfHom k.unop) le_top _ }
      invFun := fun t =>
        { val := fun U => t.val (op (f ⁻¹ᵁ U.unop))
          property := fun {_ _} k => t.property (homOfLE fun _ hx => leOfHom k.unop hx).op }
      left_inv := fun s => Subtype.ext (funext fun U =>
        s.property (homOfLE (le_top : U.unop ≤ ⊤)).op)
      right_inv := fun t => Subtype.ext (funext fun V =>
        t.property (homOfLE (le_top : V.unop ≤ f ⁻¹ᵁ ⊤)).op) }
  let homEq (Q : T.Modules) : (P ⟶ Q) ≃ (structModule T ⟶ Q) :=
    (adj.homEquiv (structModule X) Q).trans <|
      (((Scheme.Modules.pushforward f).obj Q).unitHomEquiv).trans <|
      (secEq Q).trans Q.unitHomEquiv.symm
  have hnat : ∀ {Q₁ Q₂ : T.Modules} (α : P ⟶ Q₁) (β : Q₁ ⟶ Q₂),
      homEq Q₂ (α ≫ β) = homEq Q₁ α ≫ β := by
    intro Q₁ Q₂ α β
    apply Q₂.unitHomEquiv.injective
    ext V
    have hcomp : adj.homEquiv (structModule X) Q₂ (α ≫ β) =
        adj.homEquiv (structModule X) Q₁ α ≫ (Scheme.Modules.pushforward f).map β := by
      simp only [Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]
    change (Q₂.unitHomEquiv (Q₂.unitHomEquiv.symm (secEq Q₂
        (((Scheme.Modules.pushforward f).obj Q₂).unitHomEquiv
          (adj.homEquiv (structModule X) Q₂ (α ≫ β)))))).val V =
      (Q₂.unitHomEquiv (homEq Q₁ α ≫ β)).val V
    rw [Equiv.apply_symm_apply, hcomp]
    let s₁ := ((Scheme.Modules.pushforward f).obj Q₁).unitHomEquiv
      (adj.homEquiv (structModule X) Q₁ α)
    change resMod Q₂ le_top
        (β.app (f ⁻¹ᵁ ⊤) (s₁.val (op ⊤))) =
      (Q₂.unitHomEquiv (Q₁.unitHomEquiv.symm (secEq Q₁ s₁) ≫ β)).val V
    have h2 : (Q₂.unitHomEquiv (Q₁.unitHomEquiv.symm (secEq Q₁ s₁) ≫ β)).val V =
        β.app V.unop ((secEq Q₁ s₁).val V) := by
      change β.app V.unop ((sectionHom (secEq Q₁ s₁)).app V.unop (1 : Γ(T, V.unop))) = _
      rw [sectionHom_app_apply, one_smul]
    rw [h2]; exact (hom_res β (le_top : V.unop ≤ f ⁻¹ᵁ ⊤) _).symm
  refine
    { hom := (homEq (structModule T)).symm (𝟙 (structModule T))
      inv := homEq P (𝟙 P)
      hom_inv_id := (homEq P).injective (by
        rw [hnat, Equiv.apply_symm_apply, Category.id_comp])
      inv_hom_id := by
        rw [← hnat, Category.id_comp, Equiv.apply_symm_apply] }

/-- Concrete local trivialization of an `𝒪_X`-module `L` on an open `U : X.Opens`. -/
private structure LocalTriv {X : Scheme.{u}} (L : X.Modules) (U : X.Opens) where
  gen : Γ(L, U)
  coord : ∀ {W : X.Opens}, W ≤ U → (Γ(L, W) →ₗ[Γ(X, W)] Γ(X, W))
  coord_gen : ∀ {W : X.Opens} (hW : W ≤ U), coord hW (resMod L hW gen) = 1
  smul_coord : ∀ {W : X.Opens} (hW : W ≤ U) (m : Γ(L, W)),
    coord hW m • resMod L hW gen = m

private lemma LocalTriv.coord_gen_self {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) : t.coord le_rfl t.gen = 1 := by
  have h := t.coord_gen (le_refl U)
  rwa [resMod_id] at h

private lemma LocalTriv.smul_coord_self {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) (m : Γ(L, U)) : t.coord le_rfl m • t.gen = m := by
  have h := t.smul_coord (le_refl U) m
  rwa [resMod_id] at h

private lemma LocalTriv.coord_smul_gen {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) {W : X.Opens} (hW : W ≤ U) (r : Γ(X, W)) :
    t.coord hW (r • resMod L hW t.gen) = r := by
  rw [map_smul, t.coord_gen hW, smul_eq_mul, mul_one]

private lemma LocalTriv.coord_res {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) {W' W : X.Opens} (hW' : W' ≤ W) (hW : W ≤ U) (m : Γ(L, W)) :
    t.coord (hW'.trans hW) (resMod L hW' m) = resRing hW' (t.coord hW m) := by
  conv_lhs => rw [← t.smul_coord hW m, resMod_smul, resMod_comp, t.coord_smul_gen]

private noncomputable def LocalTriv.res {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (t : LocalTriv L U) (h : V ≤ U) : LocalTriv L V where
  gen := resMod L h t.gen
  coord hW := t.coord (hW.trans h)
  coord_gen hW := by rw [resMod_comp]; exact t.coord_gen (hW.trans h)
  smul_coord hW m := by rw [resMod_comp]; exact t.smul_coord (hW.trans h) m

private noncomputable def LocalTriv.scale {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) (u : (Γ(X, U))ˣ) : LocalTriv L U where
  gen := u.val • t.gen
  coord {W} hW := resRing hW u.inv • t.coord hW
  coord_gen {W} hW := by
    change resRing hW u.inv * t.coord hW (resMod L hW (u.val • t.gen)) = 1
    rw [resMod_smul, map_smul, t.coord_gen hW, smul_eq_mul, mul_one, ← map_mul, u.inv_val, map_one]
  smul_coord {W} hW m := by
    change (resRing hW u.inv * t.coord hW m) • resMod L hW (u.val • t.gen) = m
    rw [resMod_smul, smul_smul, mul_assoc, mul_comm (t.coord hW m), ← mul_assoc, ← map_mul,
      u.inv_val, map_one, one_mul, t.smul_coord hW m]

private noncomputable def LocalTriv.ofIso {X : Scheme.{u}} {L₁ L₂ : X.Modules} {U : X.Opens}
    (t : LocalTriv L₁ U) (e : L₁ ≅ L₂) : LocalTriv L₂ U where
  gen := e.hom.app U t.gen
  coord {W} hW :=
    { toFun := fun m => t.coord hW (e.inv.app W m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r m => by rw [Scheme.Modules.Hom.app_smul, map_smul]; rfl }
  coord_gen {W} hW := by
    dsimp
    rw [← hom_res e.hom hW]
    have h := ConcreteCategory.congr_hom
      (congrArg (fun k : L₁ ⟶ L₁ => k.app W) e.hom_inv_id) (resMod L₁ hW t.gen)
    change e.inv.app W (e.hom.app W (resMod L₁ hW t.gen)) = resMod L₁ hW t.gen at h
    rw [h, t.coord_gen hW]
  smul_coord {W} hW m := by
    dsimp
    rw [← hom_res e.hom hW, ← Scheme.Modules.Hom.app_smul, t.smul_coord hW]
    have h := ConcreteCategory.congr_hom (congrArg (fun k : L₂ ⟶ L₂ => k.app W) e.inv_hom_id) m
    exact h

/-- Global canonical trivialization of `structModule X` on any open `U`. -/
private noncomputable def unitLocalTriv (X : Scheme.{u}) (U : X.Opens) :
    LocalTriv (structModule X) U where
  gen := (1 : Γ(X, U))
  coord {W} _ := LinearMap.id
  coord_gen {W} hW := map_one (resRing hW)
  smul_coord {W} hW m := by
    let r : Γ(X, W) := m
    change r * resRing hW 1 = r
    rw [map_one, mul_one]

/-- Transition unit `u ∈ Γ(X, U)ˣ` between `t₁, t₂ : LocalTriv L U`: `t₁.gen = u • t₂.gen`. -/
private noncomputable def LocalTriv.transUnit {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t₁ t₂ : LocalTriv L U) : (Γ(X, U))ˣ where
  val := t₂.coord le_rfl t₁.gen
  inv := t₁.coord le_rfl t₂.gen
  val_inv := by
    have h := congrArg (t₂.coord le_rfl) (t₁.smul_coord_self t₂.gen)
    rw [map_smul, smul_eq_mul, t₂.coord_gen_self, mul_comm] at h
    exact h
  inv_val := by
    have h := congrArg (t₁.coord le_rfl) (t₂.smul_coord_self t₁.gen)
    rw [map_smul, smul_eq_mul, t₁.coord_gen_self, mul_comm] at h
    exact h

private lemma LocalTriv.gen_eq_transUnit {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t₁ t₂ : LocalTriv L U) :
    t₁.gen = (t₁.transUnit t₂).val • t₂.gen :=
  (t₂.smul_coord_self t₁.gen).symm

private lemma LocalTriv.coord_eq_transUnit {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t₁ t₂ : LocalTriv L U) {W : X.Opens} (hW : W ≤ U) (m : Γ(L, W)) :
    t₂.coord hW m = resRing hW (t₁.transUnit t₂).val * t₁.coord hW m := by
  have h1 := congrArg (t₂.coord hW) (t₁.smul_coord hW m).symm
  rw [map_smul, smul_eq_mul, t₂.coord_res hW le_rfl, mul_comm] at h1
  exact h1

private lemma LocalTriv.transUnit_refl {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) : t.transUnit t = 1 :=
  Units.ext t.coord_gen_self

private lemma LocalTriv.transUnit_trans {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t₁ t₂ t₃ : LocalTriv L U) :
    (t₁.transUnit t₃).val = (t₂.transUnit t₃).val * (t₁.transUnit t₂).val := by
  have h := t₂.coord_eq_transUnit t₃ le_rfl t₁.gen
  rw [resRing_id] at h
  exact h

private lemma LocalTriv.res_refl {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) : t.res le_rfl = t := by
  cases t; simp only [LocalTriv.res, resMod_id]

private lemma LocalTriv.res_res {X : Scheme.{u}} {L : X.Modules} {U V W : X.Opens}
    (t : LocalTriv L U) (h₁ : V ≤ U) (h₂ : W ≤ V) :
    (t.res h₁).res h₂ = t.res (h₂.trans h₁) := by
  cases t; simp only [LocalTriv.res, resMod_comp]

private lemma LocalTriv.transUnit_res {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (t₁ t₂ : LocalTriv L U) (h : V ≤ U) :
    ((t₁.res h).transUnit (t₂.res h)).val = resRing h (t₁.transUnit t₂).val :=
  t₂.coord_res h le_rfl t₁.gen

private lemma LocalTriv.transUnit_cocycle {X : Scheme.{u}} {L : X.Modules}
    {O₁ O₂ O₃ V : X.Opens} (t₁ : LocalTriv L O₁) (t₂ : LocalTriv L O₂) (t₃ : LocalTriv L O₃)
    (h₁ : V ≤ O₁) (h₂ : V ≤ O₂) (h₃ : V ≤ O₃) :
    resRing (le_inf h₂ h₃) ((t₂.res inf_le_left).transUnit (t₃.res inf_le_right)).val *
      resRing (le_inf h₁ h₂) ((t₁.res inf_le_left).transUnit (t₂.res inf_le_right)).val =
    resRing (le_inf h₁ h₃) ((t₁.res inf_le_left).transUnit (t₃.res inf_le_right)).val := by
  rw [← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res]
  simp only [LocalTriv.res_res]
  exact (LocalTriv.transUnit_trans (t₁.res h₁) (t₂.res h₂) (t₃.res h₃)).symm

private lemma LocalTriv.transUnit_cocycle_rev {X : Scheme.{u}} {L : X.Modules}
    {O₁ O₂ O₃ V : X.Opens} (t₁ : LocalTriv L O₁) (t₂ : LocalTriv L O₂) (t₃ : LocalTriv L O₃)
    (h₁ : V ≤ O₁) (h₂ : V ≤ O₂) (h₃ : V ≤ O₃) :
    resRing (le_inf h₂ h₃) ((t₃.res inf_le_right).transUnit (t₂.res inf_le_left)).val *
      resRing (le_inf h₁ h₂) ((t₂.res inf_le_right).transUnit (t₁.res inf_le_left)).val =
    resRing (le_inf h₁ h₃) ((t₃.res inf_le_right).transUnit (t₁.res inf_le_left)).val := by
  rw [← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res, mul_comm]
  simp only [LocalTriv.res_res]
  exact (LocalTriv.transUnit_trans (t₃.res h₃) (t₂.res h₂) (t₁.res h₁)).symm

private lemma image_le_open {X : Scheme.{u}} (U : X.Opens) (V : (U : Scheme.{u}).Opens) :
    U.ι ''ᵁ V ≤ U := by
  rintro x ⟨y, -, rfl⟩; exact y.2

private noncomputable def LocalTriv.toRestrictIso {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) : L.restrict U.ι ≅ structModule (U : Scheme.{u}) := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V => ?_) ?_)
  · let fHom (m : Γ(L.restrict U.ι, V.unop)) : Γ((U : Scheme.{u}), V.unop) :=
      (U.ι.appIso V.unop).hom
        (t.coord (image_le_open U V.unop) ((L.restrictAppIso U.ι V.unop).hom m))
    let fInv (r : Γ((U : Scheme.{u}), V.unop)) : Γ(L.restrict U.ι, V.unop) :=
      (L.restrictAppIso U.ι V.unop).inv
        ((U.ι.appIso V.unop).inv r • resMod L (image_le_open U V.unop) t.gen)
    refine ModuleCat.isoMk
      { hom := AddCommGrpCat.ofHom
          { toFun := fHom
            map_zero' := by
              have h1 : (L.restrictAppIso U.ι V.unop).hom 0 = 0 := map_zero _
              exact (congrArg (fun x => (U.ι.appIso V.unop).hom (t.coord _ x)) h1).trans
                ((congrArg (U.ι.appIso V.unop).hom (LinearMap.map_zero _)).trans (map_zero _))
            map_add' := fun a b => by
              have h1 : (L.restrictAppIso U.ι V.unop).hom (a + b) =
                  (L.restrictAppIso U.ι V.unop).hom a + (L.restrictAppIso U.ι V.unop).hom b :=
                map_add _ a b
              dsimp only [fHom]; rw [h1, LinearMap.map_add]; exact map_add _ _ _ }
        inv := AddCommGrpCat.ofHom
          { toFun := fInv
            map_zero' := by
              have h1 : (U.ι.appIso V.unop).inv 0 = 0 := map_zero _
              exact (congrArg (fun x => (L.restrictAppIso U.ι V.unop).inv (x • _)) h1).trans
                ((congrArg (L.restrictAppIso U.ι V.unop).inv (zero_smul _ _)).trans (map_zero _))
            map_add' := fun a b => by
              have h1 : (U.ι.appIso V.unop).inv (a + b) =
                  (U.ι.appIso V.unop).inv a + (U.ι.appIso V.unop).inv b := map_add _ a b
              dsimp only [fInv]; rw [h1, add_smul]; exact map_add _ _ _ }
        hom_inv_id := by
          ext (m : Γ(L.restrict U.ι, V.unop))
          change fInv (fHom m) = m
          dsimp [fInv, fHom]
          rw [Iso.hom_inv_id_apply, t.smul_coord, Iso.hom_inv_id_apply]
        inv_hom_id := by
          ext (r : Γ((U : Scheme.{u}), V.unop))
          change fHom (fInv r) = r
          dsimp [fHom, fInv]
          rw [Iso.inv_hom_id_apply, t.coord_smul_gen, Iso.inv_hom_id_apply] } ?_
    intro (r : Γ((U : Scheme.{u}), V.unop))
    ext (m : Γ(L.restrict U.ι, V.unop))
    symm
    change fHom (r • m) = r * fHom m
    dsimp [fHom]
    rw [Scheme.Modules.smul_restrictAppIso_hom_apply,
      map_smul, smul_eq_mul, map_mul, Iso.inv_hom_id_apply]
  · intro V₁ V₂ i
    ext (m : Γ(L.restrict U.ι, V₁.unop))
    change (U.ι.appIso V₂.unop).hom
        (t.coord _ ((L.restrictAppIso U.ι V₂.unop).hom ((L.restrict U.ι).presheaf.map i m))) =
      ((U : Scheme.{u}).presheaf.map i)
        ((U.ι.appIso V₁.unop).hom (t.coord _ ((L.restrictAppIso U.ι V₁.unop).hom m)))
    rw [Scheme.Modules.map_restrictAppIso_hom_apply,
      t.coord_res (U.ι.image_mono (leOfHom i.unop)) (image_le_open U V₁.unop)]
    exact ConcreteCategory.congr_hom (Scheme.Hom.appIso_hom_naturality U.ι i) _

private lemma image_preimage_eq {X : Scheme.{u}} (U : X.Opens) {W : X.Opens} (hW : W ≤ U) :
    U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
  ext x; simp only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, and_iff_right_iff_imp]
  exact fun hx => hW hx

private noncomputable def LocalTriv.ofRestrictIso {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (e : L.restrict U.ι ≅ structModule (U : Scheme.{u})) : LocalTriv L U := by
  let appEq (W : X.Opens) (hW : W ≤ U) : Γ(L.restrict U.ι, U.ι ⁻¹ᵁ W) ≅ Γ(L, W) :=
    L.restrictAppIso U.ι (U.ι ⁻¹ᵁ W) ≪≫ L.presheaf.mapIso (eqToIso (image_preimage_eq U hW).symm).op
  let ringEq (W : X.Opens) (hW : W ≤ U) : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W) ≅ Γ(X, W) :=
    (U.ι.appIso (U.ι ⁻¹ᵁ W)).symm ≪≫ X.presheaf.mapIso (eqToIso (image_preimage_eq U hW).symm).op
  have hsmul : ∀ {W : X.Opens} (hW : W ≤ U) (r : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W))
      (x : Γ(L.restrict U.ι, U.ι ⁻¹ᵁ W)),
      (appEq W hW).hom (r • x) = (ringEq W hW).hom r • (appEq W hW).hom x := by
    intro W hW r x
    simp only [appEq, ringEq, Iso.trans_hom, Iso.symm_hom, ConcreteCategory.comp_apply,
      Scheme.Modules.smul_restrictAppIso_hom_apply]
    exact Scheme.Modules.map_smul L (eqToHom (image_preimage_eq U hW).symm)
      ((U.ι.appIso (U.ι ⁻¹ᵁ W)).inv r) ((L.restrictAppIso U.ι (U.ι ⁻¹ᵁ W)).hom x)
  have hresL : ∀ {W : X.Opens} (hW : W ≤ U) (x : Γ(L.restrict U.ι, U.ι ⁻¹ᵁ U)),
      resMod L hW ((appEq U le_rfl).hom x) =
        (appEq W hW).hom
          (resMod (L.restrict U.ι) (show U.ι ⁻¹ᵁ W ≤ U.ι ⁻¹ᵁ U from fun _ hx => hW hx) x) := by
    intro W hW x
    simp only [appEq, Iso.trans_hom, ConcreteCategory.comp_apply, resMod,
      Scheme.Modules.map_restrictAppIso_hom_apply]
    change (L.presheaf.map _ ≫ L.presheaf.map _) _ = (L.presheaf.map _ ≫ L.presheaf.map _) _
    rw [← L.presheaf.map_comp, ← L.presheaf.map_comp]; rfl
  refine
    { gen := (appEq U le_rfl).hom (e.inv.app (U.ι ⁻¹ᵁ U) (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U)))
      coord := fun {W} hW =>
        { toFun := fun m => (ringEq W hW).hom (e.hom.app (U.ι ⁻¹ᵁ W) ((appEq W hW).inv m))
          map_add' := fun a b => by
            have h1 : (appEq W hW).inv (a + b) = (appEq W hW).inv a + (appEq W hW).inv b :=
              map_add _ a b
            have h2 : e.hom.app (U.ι ⁻¹ᵁ W) ((appEq W hW).inv a + (appEq W hW).inv b) =
                e.hom.app (U.ι ⁻¹ᵁ W) ((appEq W hW).inv a) +
                  e.hom.app (U.ι ⁻¹ᵁ W) ((appEq W hW).inv b) := map_add _ _ _
            rw [h1, h2]; exact map_add _ _ _
          map_smul' := fun r m => by
            have hinv : (appEq W hW).inv (r • m) = (ringEq W hW).inv r • (appEq W hW).inv m :=
              (ConcreteCategory.bijective_of_isIso (appEq W hW).hom).1 (by
                rw [Iso.inv_hom_id_apply, hsmul hW, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply])
            dsimp
            rw [hinv, Scheme.Modules.Hom.app_smul]
            let s0 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W) := e.hom.app (U.ι ⁻¹ᵁ W) ((appEq W hW).inv m)
            change (ringEq W hW).hom.hom ((ringEq W hW).inv r * s0) = r * (ringEq W hW).hom s0
            rw [RingHom.map_mul]
            change (ringEq W hW).hom ((ringEq W hW).inv r) * (ringEq W hW).hom s0 = _
            rw [Iso.inv_hom_id_apply] }
      coord_gen := fun {W} hW => by
        dsimp
        have hle : U.ι ⁻¹ᵁ W ≤ U.ι ⁻¹ᵁ U := fun _ hx => hW hx
        rw [hresL hW, Iso.hom_inv_id_apply]
        have hnat := hom_res e.inv hle (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U))
        rw [← hnat]
        have hone : resMod (structModule (U : Scheme.{u})) hle
            (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U)) =
            (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W)) := map_one (resRing hle)
        rw [hone]
        have hid := ConcreteCategory.congr_hom
          (congrArg (fun k : structModule (U : Scheme.{u}) ⟶ structModule (U : Scheme.{u}) =>
            k.app (U.ι ⁻¹ᵁ W)) e.inv_hom_id)
          (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W))
        exact (congrArg (ringEq W hW).hom hid).trans (map_one (ringEq W hW).hom.hom)
      smul_coord := fun {W} hW m => by
        dsimp
        have hle : U.ι ⁻¹ᵁ W ≤ U.ι ⁻¹ᵁ U := fun _ hx => hW hx
        let s0 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W) := e.hom.app (U.ι ⁻¹ᵁ W) ((appEq W hW).inv m)
        rw [hresL hW, ← hsmul hW s0]
        have hnat := hom_res e.inv hle (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U))
        rw [← hnat]
        have hone : resMod (structModule (U : Scheme.{u})) hle
            (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U)) =
            (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W)) := map_one (resRing hle)
        have hsm : s0 • e.inv.app (U.ι ⁻¹ᵁ W) (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W)) =
            e.inv.app (U.ι ⁻¹ᵁ W) s0 := by
          let oneU : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ W) := 1
          have h0 := (Scheme.Modules.Hom.app_smul e.inv s0 oneU).symm
          exact h0.trans (congrArg (e.inv.app (U.ι ⁻¹ᵁ W)) (mul_one s0))
        rw [hone, hsm]
        have hid := ConcreteCategory.congr_hom
          (congrArg (fun k : L.restrict U.ι ⟶ L.restrict U.ι => k.app (U.ι ⁻¹ᵁ W)) e.hom_inv_id)
          ((appEq W hW).inv m)
        change e.inv.app (U.ι ⁻¹ᵁ W) (e.hom.app (U.ι ⁻¹ᵁ W) _) = (appEq W hW).inv m at hid
        rw [hid]; exact (appEq W hW).inv_hom_id_apply m }

private lemma isLineBundle_iff_localTriv {X : Scheme.{u}} (L : X.Modules) :
    IsLineBundle L ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (LocalTriv L U) :=
  ⟨fun h x => by rcases h x with ⟨U, hx, ⟨e⟩⟩; exact ⟨U, hx, ⟨LocalTriv.ofRestrictIso e⟩⟩,
   fun h x => by rcases h x with ⟨U, hx, ⟨t⟩⟩; exact ⟨U, hx, ⟨t.toRestrictIso⟩⟩⟩

/-- Pullback of `t : LocalTriv L U` along `f : T ⟶ X`. -/
private lemma LocalTriv.exists_pullback {T X : Scheme.{u}} (f : T ⟶ X)
    {L : X.Modules} {U : X.Opens} (t : LocalTriv L U) :
    ∃ t' : LocalTriv ((Scheme.Modules.pullback f).obj L) (f ⁻¹ᵁ U),
      t'.gen = pbUnitApp f L U t.gen := by
  let V : T.Opens := f ⁻¹ᵁ U
  have hrng : Set.range (V.ι ≫ f) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨y, rfl⟩; exact y.2
  let fU : (V : Scheme.{u}) ⟶ (U : Scheme.{u}) := IsOpenImmersion.lift U.ι (V.ι ≫ f) hrng
  have hcomm : V.ι ≫ f = fU ≫ U.ι := (IsOpenImmersion.lift_fac U.ι (V.ι ≫ f) hrng).symm
  let eIso : ((Scheme.Modules.pullback f).obj L).restrict V.ι ≅ structModule (V : Scheme.{u}) :=
    (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _ ≪≫
      (Scheme.Modules.pullbackComp V.ι f).app L ≪≫
      (Scheme.Modules.pullbackCongr hcomm).app L ≪≫
      (Scheme.Modules.pullbackComp fU U.ι).symm.app L ≪≫
      (Scheme.Modules.pullback fU).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app L ≪≫ t.toRestrictIso) ≪≫
      pullUnitIso fU
  let t₀ := LocalTriv.ofRestrictIso eIso
  let ηL : Γ((Scheme.Modules.pullback f).obj L, V) := pbUnitApp f L U t.gen
  have hunit : IsUnit (t₀.coord le_rfl ηL) := by
    let θ : L ⟶ (Scheme.Modules.pushforward U.ι).obj
        ((Scheme.Modules.pushforward fU).obj (structModule (V : Scheme.{u}))) :=
      (Scheme.Modules.restrictAdjunction U.ι).homEquiv L _
        (t.toRestrictIso.hom ≫ unitToPushUnit fU)
    let θ' : L ⟶ (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pushforward V.ι).obj (structModule (V : Scheme.{u}))) :=
      θ ≫ (Scheme.Modules.pushforwardComp fU U.ι).inv.app _ ≫
        (Scheme.Modules.pushforwardCongr hcomm.symm).hom.app _ ≫
        (Scheme.Modules.pushforwardComp V.ι f).hom.app _
    let ψ : (Scheme.Modules.pullback f).obj L ⟶
        (Scheme.Modules.pushforward V.ι).obj (structModule (V : Scheme.{u})) :=
      ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L _).symm θ'
    have hψ_η : pushApp ψ V ηL = (1 : Γ((V : Scheme.{u}), V.ι ⁻¹ᵁ V)) := by
      have hadj : pushApp (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv L _) ψ)
          U t.gen = pushApp ψ V ηL := rfl
      rw [← hadj, Equiv.apply_symm_apply]
      have h1 : t.toRestrictIso.hom.app (U.ι ⁻¹ᵁ U)
          (pushApp (Q := L.restrict U.ι)
            ((Scheme.Modules.restrictAdjunction U.ι).unit.app L) U t.gen) =
          (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U)) := by
        have hru : (L.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).hom
            (pushApp (Q := L.restrict U.ι)
              ((Scheme.Modules.restrictAdjunction U.ι).unit.app L) U t.gen) =
            resMod L (image_le_open U (U.ι ⁻¹ᵁ U)) t.gen := by
          dsimp [pushApp]
          exact ConcreteCategory.congr_hom
            (L.restrictAdjunction_unit_app_app U.ι U) t.gen
        change (U.ι.appIso (U.ι ⁻¹ᵁ U)).hom
          (t.coord (image_le_open U (U.ι ⁻¹ᵁ U))
            ((L.restrictAppIso U.ι (U.ι ⁻¹ᵁ U)).hom
              (pushApp (Q := L.restrict U.ι)
                ((Scheme.Modules.restrictAdjunction U.ι).unit.app L) U t.gen))) =
          (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U))
        rw [hru, t.coord_gen]; exact map_one (U.ι.appIso (U.ι ⁻¹ᵁ U)).hom.hom
      have hθ : pushApp θ U t.gen =
          pushApp (unitToPushUnit fU) (U.ι ⁻¹ᵁ U)
            (t.toRestrictIso.hom.app (U.ι ⁻¹ᵁ U)
              (pushApp (Q := L.restrict U.ι)
                ((Scheme.Modules.restrictAdjunction U.ι).unit.app L) U t.gen)) := rfl
      have hθ1 : pushApp θ U t.gen = (1 : Γ((V : Scheme.{u}), fU ⁻¹ᵁ (U.ι ⁻¹ᵁ U))) := by
        rw [hθ, h1]
        have hu : pushApp (unitToPushUnit fU) (U.ι ⁻¹ᵁ U) (1 : Γ((U : Scheme.{u}), U.ι ⁻¹ᵁ U)) =
            fU.app (U.ι ⁻¹ᵁ U) 1 * (1 : Γ((V : Scheme.{u}), fU ⁻¹ᵁ (U.ι ⁻¹ᵁ U))) := rfl
        rw [hu, map_one, mul_one]
      have hθ' : pushApp θ' U t.gen =
          (V : Scheme.{u}).presheaf.map
            (eqToHom (by rw [← Scheme.Hom.comp_preimage, hcomm, Scheme.Hom.comp_preimage])).op
            (pushApp θ U t.gen) := rfl
      rw [hθ', hθ1]
      exact map_one ((V : Scheme.{u}).presheaf.map _).hom
    let v₀ : Γ((V : Scheme.{u}), V.ι ⁻¹ᵁ V) := pushApp ψ V t₀.gen
    let ringV : Γ((V : Scheme.{u}), V.ι ⁻¹ᵁ V) ≅ Γ(T, V) :=
      (V.ι.appIso (V.ι ⁻¹ᵁ V)).symm ≪≫
        T.presheaf.mapIso (eqToIso (image_preimage_eq V le_rfl).symm).op
    have hsm := t₀.smul_coord_self ηL
    have hψ := congrArg (fun z => ringV.hom (pushApp ψ V z)) hsm
    rw [pushApp_smul, hψ_η] at hψ
    have hmul : ringV.hom (V.ι.app V (t₀.coord le_rfl ηL) • v₀) =
        t₀.coord le_rfl ηL * ringV.hom v₀ := by
      let r0 : Γ((V : Scheme.{u}), V.ι ⁻¹ᵁ V) := V.ι.app V (t₀.coord le_rfl ηL)
      change ringV.hom.hom (r0 * v₀) = _
      rw [RingHom.map_mul]
      change ringV.hom r0 * ringV.hom v₀ = _
      congr 1
      change resRing (X := T) (le_of_eq (image_preimage_eq V le_rfl).symm)
        ((V.ι.appIso (V.ι ⁻¹ᵁ V)).inv r0) = _
      dsimp only [r0]
      have happ : (V.ι.appIso (V.ι ⁻¹ᵁ V)).inv (V.ι.app V (t₀.coord le_rfl ηL)) =
          resRing (X := T)
            (show V.ι ''ᵁ V.ι ⁻¹ᵁ V ≤ V from Set.image_preimage_subset V.ι.base V.1)
            (t₀.coord le_rfl ηL) :=
        ConcreteCategory.congr_hom (Scheme.Hom.app_appIso_inv V.ι V) (t₀.coord le_rfl ηL)
      rw [happ, resRing_comp, resRing_id]
    have hψ' : ringV.hom (V.ι.app V (t₀.coord le_rfl ηL) • v₀) =
        ringV.hom (1 : Γ((V : Scheme.{u}), V.ι ⁻¹ᵁ V)) := hψ
    rw [hmul, show ringV.hom (1 : Γ((V : Scheme.{u}), V.ι ⁻¹ᵁ V)) = 1 from
      map_one ringV.hom.hom] at hψ'
    exact IsUnit.of_mul_eq_one (ringV.hom v₀) hψ'
  exact ⟨t₀.scale hunit.unit, t₀.smul_coord_self ηL⟩

private noncomputable def LocalTriv.pullback {T X : Scheme.{u}} (f : T ⟶ X)
    {L : X.Modules} {U : X.Opens} (t : LocalTriv L U) :
    { t' : LocalTriv ((Scheme.Modules.pullback f).obj L) (f ⁻¹ᵁ U) //
        t'.gen = pbUnitApp f L U t.gen } :=
  ⟨(t.exists_pullback f).choose, (t.exists_pullback f).choose_spec⟩

private lemma LocalTriv.pullback_transUnit {T X : Scheme.{u}} (f : T ⟶ X)
    {L : X.Modules} {U : X.Opens} (t₁ t₂ : LocalTriv L U) :
    ((t₁.pullback f).1.transUnit (t₂.pullback f).1).val =
      f.app U (t₁.transUnit t₂).val := by
  let p₁ := (t₁.pullback f).1
  let p₂ := (t₂.pullback f).1
  have h1 : p₁.gen = f.app U (t₁.transUnit t₂).val • p₂.gen := by
    rw [(t₁.pullback f).2, (t₂.pullback f).2, t₁.gen_eq_transUnit t₂]
    exact pbUnitApp_smul f L U _ _
  have h2 := congrArg (p₂.coord le_rfl) h1
  rw [map_smul, smul_eq_mul, p₂.coord_gen_self, mul_one] at h2
  exact h2

private lemma isLineBundle_pullback {T X : Scheme.{u}} (f : T ⟶ X) {L : X.Modules}
    (hL : IsLineBundle L) : IsLineBundle ((Scheme.Modules.pullback f).obj L) := by
  rw [isLineBundle_iff_localTriv]
  intro t
  rcases (isLineBundle_iff_localTriv L).mp hL (f.base t) with ⟨U, hU, ⟨tL⟩⟩
  exact ⟨f ⁻¹ᵁ U, hU, ⟨(tL.pullback f).1⟩⟩

/-- Line bundle built from a Čech 1-cocycle `{V i, c i j ∈ Γ(X, V i ⊓ V j)ˣ}` in `Type u`. -/
private structure Cocycle (X : Scheme.{u}) (ι : Type u) where
  V : ι → X.Opens
  cov : ⊤ ≤ ⨆ i, V i
  c : ∀ i j : ι, (Γ(X, V i ⊓ V j))ˣ
  refl : ∀ i : ι, (c i i).val = 1
  trans : ∀ (i j k : ι) {W : X.Opens} (hWi : W ≤ V i) (hWj : W ≤ V j) (hWk : W ≤ V k),
    resRing (le_inf hWj hWk) (c j k).val * resRing (le_inf hWi hWj) (c i j).val =
      resRing (le_inf hWi hWk) (c i k).val

private def CocycleSec {X : Scheme.{u}} {ι : Type u} (C : Cocycle X ι) (W : X.Opens) : Type u :=
  { s : ∀ i : ι, Γ(X, W ⊓ C.V i) //
      ∀ (i j : ι),
        resRing (inf_le_inf_left W inf_le_right : W ⊓ (C.V i ⊓ C.V j) ≤ W ⊓ C.V j) (s j) =
        resRing (inf_le_right : W ⊓ (C.V i ⊓ C.V j) ≤ C.V i ⊓ C.V j) (C.c i j).val *
          resRing (inf_le_inf_left W inf_le_left : W ⊓ (C.V i ⊓ C.V j) ≤ W ⊓ C.V i) (s i) }

private noncomputable instance instAddCommGroupCocycleSec {X : Scheme.{u}} {ι : Type u}
    (C : Cocycle X ι) (W : X.Opens) : AddCommGroup (CocycleSec C W) where
  add a b := ⟨fun i => a.1 i + b.1 i, fun i j => by
    simp only [map_add, a.2 i j, b.2 i j, mul_add]⟩
  zero := ⟨fun _ => 0, fun _ _ => by simp only [map_zero, mul_zero]⟩
  neg a := ⟨fun i => -a.1 i, fun i j => by simp only [map_neg, a.2 i j, mul_neg]⟩
  sub a b := ⟨fun i => a.1 i - b.1 i, fun i j => by
    simp only [map_sub, a.2 i j, b.2 i j, mul_sub]⟩
  nsmul n a := ⟨fun i => n • a.1 i, fun i j => by
    simp only [map_nsmul, a.2 i j, mul_smul_comm]⟩
  zsmul n a := ⟨fun i => n • a.1 i, fun i j => by
    simp only [map_zsmul, a.2 i j, mul_smul_comm]⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => add_assoc _ _ _)
  zero_add _ := Subtype.ext (funext fun _ => zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => add_zero _)
  add_comm _ _ := Subtype.ext (funext fun _ => add_comm _ _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (funext fun _ => sub_eq_add_neg _ _)
  nsmul_zero _ := Subtype.ext (funext fun _ => zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (funext fun _ => succ_nsmul _ _)
  zsmul_zero' _ := Subtype.ext (funext fun _ => zero_zsmul _)
  zsmul_succ' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Subtype.ext (funext fun _ => SubNegMonoid.zsmul_neg' _ _)

private noncomputable instance instModuleCocycleSec {X : Scheme.{u}} {ι : Type u}
    (C : Cocycle X ι) (W : X.Opens) : Module Γ(X, W) (CocycleSec C W) where
  smul r a := ⟨fun i => resRing inf_le_left r * a.1 i, fun i j => by
    simp only [map_mul, resRing_comp, a.2 i j]; ring⟩
  one_smul a := Subtype.ext (funext fun i => by
    change resRing inf_le_left 1 * a.1 i = a.1 i; rw [map_one, one_mul])
  mul_smul r s a := Subtype.ext (funext fun i => by
    change resRing inf_le_left (r * s) * a.1 i =
      resRing inf_le_left r * (resRing inf_le_left s * a.1 i)
    rw [map_mul, mul_assoc])
  smul_zero _ := Subtype.ext (funext fun _ => mul_zero _)
  smul_add _ _ _ := Subtype.ext (funext fun _ => mul_add _ _ _)
  add_smul r s a := Subtype.ext (funext fun i => by
    change resRing inf_le_left (r + s) * a.1 i =
      resRing inf_le_left r * a.1 i + resRing inf_le_left s * a.1 i
    rw [map_add, add_mul])
  zero_smul a := Subtype.ext (funext fun i => by
    change resRing inf_le_left 0 * a.1 i = 0; rw [map_zero, zero_mul])

private noncomputable instance instModuleCocycleSecRing {X : Scheme.{u}} {ι : Type u}
    (C : Cocycle X ι) (W : (X.Opens)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj W) (CocycleSec C W.unop) :=
  inferInstanceAs (Module Γ(X, W.unop) (CocycleSec C W.unop))

private noncomputable def cocycleResMap {X : Scheme.{u}} {ι : Type u} (C : Cocycle X ι)
    {W₁ W₂ : (X.Opens)ᵒᵖ} (k : W₁ ⟶ W₂) :
    ModuleCat.of (X.ringCatSheaf.obj.obj W₁) (CocycleSec C W₁.unop) ⟶
      (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map k).hom).obj
        (ModuleCat.of (X.ringCatSheaf.obj.obj W₂) (CocycleSec C W₂.unop)) := by
  let M₁ := ModuleCat.of (X.ringCatSheaf.obj.obj W₁) (CocycleSec C W₁.unop)
  let M₂ := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map k).hom).obj
    (ModuleCat.of (X.ringCatSheaf.obj.obj W₂) (CocycleSec C W₂.unop))
  let fn (a : CocycleSec C W₁.unop) : CocycleSec C W₂.unop :=
    ⟨fun i => resRing (inf_le_inf_right (C.V i) (leOfHom k.unop)) (a.1 i), fun i j => by
      have h := congrArg (resRing (inf_le_inf_right (C.V i ⊓ C.V j) (leOfHom k.unop))) (a.2 i j)
      simp only [map_mul, resRing_comp] at h ⊢; exact h⟩
  refine ModuleCat.ofHom (X := M₁) (Y := M₂)
    { toFun := fn
      map_add' := fun a b => Subtype.ext (funext fun i => map_add _ _ _)
      map_smul' := fun r (a : CocycleSec C W₁.unop) =>
        Subtype.ext (funext fun i => by
          let r' : Γ(X, W₁.unop) := r
          change resRing _ (resRing inf_le_left r' * a.1 i) =
            resRing inf_le_left (resRing (leOfHom k.unop) r') * resRing _ (a.1 i)
          rw [map_mul, resRing_comp, resRing_comp]) }

private noncomputable def cocycleMod {X : Scheme.{u}} {ι : Type u} (C : Cocycle X ι) :
    X.Modules where
  val :=
    { obj := fun W => ModuleCat.of (X.ringCatSheaf.obj.obj W) (CocycleSec C W.unop)
      map := fun k => cocycleResMap C k
      map_id := fun W => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        exact Subtype.ext (funext fun i => resRing_id _ (a.1 i))
      map_comp := fun k₁ k₂ => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
        exact Subtype.ext (funext fun i => (resRing_comp _ _ (a.1 i)).symm) }
  isSheaf := by
    refine (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab.{u}) _).mpr ?_
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types]
    intro J U sf hcompat
    let W : X.Opens := ⨆ α, U α
    have hcomp_i : ∀ i : ι,
        ∃! si : Γ(X, W ⊓ C.V i), ∀ α : J,
          resRing (inf_le_inf_right (C.V i) (le_iSup U α)) si = (sf α).1 i := by
      intro i
      refine module_gluing (structModule X) (fun α => U α ⊓ C.V i) (W ⊓ C.V i)
        (fun α => inf_le_inf_right _ (le_iSup U α))
        (fun x hx => by
          rcases Opens.mem_iSup.mp hx.1 with ⟨α, hxα⟩
          exact Opens.mem_iSup.mpr ⟨α, hxα, hx.2⟩)
        (fun α => (sf α).1 i) fun α β => ?_
      have h := congrFun (congrArg Subtype.val (hcompat α β)) i
      change resRing (inf_le_inf_right (C.V i) (inf_le_left : U α ⊓ U β ≤ U α)) ((sf α).1 i) =
        resRing (inf_le_inf_right (C.V i) (inf_le_right : U α ⊓ U β ≤ U β)) ((sf β).1 i) at h
      have heq : (U α ⊓ C.V i) ⊓ (U β ⊓ C.V i) ≤ (U α ⊓ U β) ⊓ C.V i :=
        fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩
      have ha := congrArg (resRing heq) h
      simp only [resRing_comp] at ha
      exact ha
    let s : CocycleSec C W :=
      ⟨fun i => (hcomp_i i).choose, fun i j => by
        refine module_section_ext (structModule X) U (W ⊓ (C.V i ⊓ C.V j))
          inf_le_left fun α => ?_
        change resRing _ (resRing _ _) = resRing _ (resRing _ _ * resRing _ _)
        simp only [map_mul, resRing_comp]
        have hi := (hcomp_i i).choose_spec.1 α
        have hj := (hcomp_i j).choose_spec.1 α
        have hle_j : (W ⊓ (C.V i ⊓ C.V j)) ⊓ U α ≤ U α ⊓ C.V j := fun _ hx => ⟨hx.2, hx.1.2.2⟩
        have hle_i : (W ⊓ (C.V i ⊓ C.V j)) ⊓ U α ≤ U α ⊓ C.V i := fun _ hx => ⟨hx.2, hx.1.2.1⟩
        have hle_ij : (W ⊓ (C.V i ⊓ C.V j)) ⊓ U α ≤ U α ⊓ (C.V i ⊓ C.V j) :=
          fun _ hx => ⟨hx.2, hx.1.2⟩
        rw [← resRing_comp hle_j (inf_le_inf_right _ (le_iSup U α)), hj,
          ← resRing_comp hle_i (inf_le_inf_right _ (le_iSup U α)), hi]
        have hα := congrArg (resRing hle_ij) ((sf α).2 i j)
        simp only [map_mul, resRing_comp] at hα
        exact hα⟩
    refine ⟨s, fun α => Subtype.ext (funext fun i => (hcomp_i i).choose_spec.1 α),
      fun t ht => Subtype.ext (funext fun i => (hcomp_i i).choose_spec.2 (t.1 i) fun α =>
        congrFun (congrArg Subtype.val (ht α)) i)⟩

private noncomputable def cocycleTriv {X : Scheme.{u}} {ι : Type u} (C : Cocycle X ι) (k : ι) :
    LocalTriv (cocycleMod C) (C.V k) where
  gen := (⟨fun i => (C.c k i).val,
    fun i j => (C.trans k i j inf_le_left (inf_le_right.trans inf_le_left)
      (inf_le_right.trans inf_le_right)).symm⟩ : CocycleSec C (C.V k))
  coord {W} hW :=
    { toFun := fun a => resRing (le_inf le_rfl hW) ((show CocycleSec C W from a).1 k)
      map_add' := fun a b => map_add _ _ _
      map_smul' := fun r a => by
        let a' : CocycleSec C W := a
        change resRing _ (resRing inf_le_left r * a'.1 k) = r * resRing _ (a'.1 k)
        rw [map_mul, resRing_comp, resRing_id] }
  coord_gen {W} hW := by
    change resRing _ (resRing _ (C.c k k).val) = 1
    rw [C.refl k, map_one, map_one]
  smul_coord {W} hW a := Subtype.ext (funext fun i => by
    let a' : CocycleSec C W := a
    change resRing inf_le_left (resRing (le_inf le_rfl hW) (a'.1 k)) *
      resRing _ (C.c k i).val = a'.1 i
    simp only [resRing_comp]
    have h := congrArg (resRing (le_inf inf_le_left (le_inf (inf_le_left.trans hW) inf_le_right)))
      (a'.2 k i)
    simp only [map_mul, resRing_comp] at h
    have ha : resRing (le_inf inf_le_left inf_le_right) (a'.1 i) = a'.1 i := resRing_id _ _
    rw [← ha, h]; ring)

private lemma isLineBundle_cocycleMod {X : Scheme.{u}} {ι : Type u} (C : Cocycle X ι) :
    IsLineBundle (cocycleMod C) := by
  rw [isLineBundle_iff_localTriv]
  intro x
  rcases Opens.mem_iSup.mp (C.cov trivial) with ⟨k, hxk⟩
  exact ⟨C.V k, hxk, ⟨cocycleTriv C k⟩⟩

private lemma cocycleTriv_transUnit {X : Scheme.{u}} {ι : Type u} (C : Cocycle X ι) (i j : ι) :
    (((cocycleTriv C i).res (inf_le_left : C.V i ⊓ C.V j ≤ C.V i)).transUnit
      ((cocycleTriv C j).res (inf_le_right : C.V i ⊓ C.V j ≤ C.V j))).val =
    (C.c i j).val := by
  dsimp [LocalTriv.transUnit, LocalTriv.res, cocycleTriv]
  change resRing _ (resRing _ (C.c i j).val) = (C.c i j).val
  rw [resRing_comp, resRing_id]

/-- Build an isomorphism `M ≅ N` from matching local trivializations on an open cover. -/
private noncomputable def isoOfMatchingTriv {X : Scheme.{u}} {M N : X.Modules}
    {ι : Type*} (V : ι → X.Opens) (hcov : ⊤ ≤ ⨆ i, V i)
    (tM : ∀ i, LocalTriv M (V i)) (tN : ∀ i, LocalTriv N (V i))
    (htrans : ∀ i j,
      (((tM i).res (inf_le_left : V i ⊓ V j ≤ V i)).transUnit ((tM j).res inf_le_right)).val =
      (((tN i).res (inf_le_left : V i ⊓ V j ≤ V i)).transUnit ((tN j).res inf_le_right)).val) :
    { α : M ≅ N // ∀ i, α.hom.app (V i) (tM i).gen = (tN i).gen } := by
  let mkSide (A B : X.Modules) (tA : ∀ i, LocalTriv A (V i)) (tB : ∀ i, LocalTriv B (V i))
      (ht : ∀ i j,
        (((tA i).res (inf_le_left : V i ⊓ V j ≤ V i)).transUnit ((tA j).res inf_le_right)).val =
        (((tB i).res (inf_le_left : V i ⊓ V j ≤ V i)).transUnit ((tB j).res inf_le_right)).val) :=
    glueModuleHom A B V hcov
      (fun i W hW =>
        { toFun := fun m => (tA i).coord hW m • resMod B hW (tB i).gen
          map_add' := fun a b => by rw [map_add, add_smul]
          map_smul' := fun r a => by rw [map_smul, smul_eq_mul, mul_smul]; rfl })
      (fun i {W' W} hW' hW m => by
        dsimp; rw [resMod_smul, resMod_comp, (tA i).coord_res hW' hW])
      (fun i j W hWi hWj m => by
        dsimp
        have hA : (tA j).coord hWj m =
            resRing (le_inf hWi hWj)
              (((tA i).res inf_le_left).transUnit ((tA j).res inf_le_right)).val *
            (tA i).coord hWi m :=
          ((tA i).res (inf_le_left : V i ⊓ V j ≤ V i)).coord_eq_transUnit
            ((tA j).res inf_le_right) (le_inf hWi hWj) m
        have hB : resMod B hWi (tB i).gen =
            resRing (le_inf hWi hWj)
              (((tB i).res inf_le_left).transUnit ((tB j).res inf_le_right)).val •
            resMod B hWj (tB j).gen := by
          have hg := ((tB i).res (inf_le_left : V i ⊓ V j ≤ V i)).gen_eq_transUnit
            ((tB j).res inf_le_right)
          have hr := congrArg (resMod B (le_inf hWi hWj)) hg
          simpa only [LocalTriv.res, resMod_smul, resMod_comp] using hr
        rw [hA, ht i j, hB, smul_smul, mul_comm])
  let fh := mkSide M N tM tN htrans
  let fi := mkSide N M tN tM fun i j => (htrans i j).symm
  refine ⟨{ hom := fh.1, inv := fi.1
            hom_inv_id := hom_ext_on_cover V hcov fun i W hW m => by
              change fi.1.app W (fh.1.app W m) = m
              rw [fh.2 i W hW, fi.2 i W hW]
              dsimp; rw [(tN i).coord_smul_gen hW, (tM i).smul_coord hW]
            inv_hom_id := hom_ext_on_cover V hcov fun i W hW n => by
              change fh.1.app W (fi.1.app W n) = n
              rw [fi.2 i W hW, fh.2 i W hW]
              dsimp; rw [(tM i).coord_smul_gen hW, (tN i).smul_coord hW] },
    fun i => by
      rw [fh.2 i (V i) le_rfl]; dsimp
      rw [(tM i).coord_gen_self, one_smul, resMod_id]⟩

/-! ### Effective Cartier divisor local algebra and local Koszul coordinates -/

private noncomputable def secCoord {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) (s : L.sections) : Γ(X, U) :=
  t.coord le_rfl (s.val (op U))

private noncomputable def homCoord {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t : LocalTriv L U) (σ : structModule X ⟶ L) : Γ(X, U) :=
  t.coord le_rfl (σ.app U (1 : Γ(X, U)))

private lemma secCoord_res {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (t : LocalTriv L U) (h : V ≤ U) (s : L.sections) :
    secCoord (t.res h) s = resRing h (secCoord t s) := by
  exact (congrArg (t.coord h) (s.property (homOfLE h).op).symm).trans (t.coord_res h le_rfl _)

private lemma homCoord_res {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (t : LocalTriv L U) (h : V ≤ U) (σ : structModule X ⟶ L) :
    homCoord (t.res h) σ = resRing h (homCoord t σ) := by
  have h1 : σ.app V (1 : Γ(X, V)) = resMod L h (σ.app U (1 : Γ(X, U))) :=
    (congrArg (σ.app V) (map_one (resRing h)).symm).trans (hom_res σ h (1 : Γ(X, U)))
  exact (congrArg (t.coord h) h1).trans (t.coord_res h le_rfl _)

private lemma secCoord_change {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t₁ t₂ : LocalTriv L U) (s : L.sections) :
    secCoord t₂ s = (t₁.transUnit t₂).val * secCoord t₁ s := by
  have h := t₁.coord_eq_transUnit t₂ le_rfl (s.val (op U))
  rwa [resRing_id] at h

private lemma homCoord_change {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (t₁ t₂ : LocalTriv L U) (σ : structModule X ⟶ L) :
    homCoord t₂ σ = (t₁.transUnit t₂).val * homCoord t₁ σ := by
  have h := t₁.coord_eq_transUnit t₂ le_rfl (σ.app U (1 : Γ(X, U)))
  rwa [resRing_id] at h

private lemma cartier_local_exact {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {U : X.Opens} (tD : LocalTriv D.lineBundle U) :
    (∀ r : Γ(X, U), r * homCoord tD D.canonicalHom = 0 → r = 0) ∧
    (∀ r : Γ(X, U), D.ι.app U r = 0 ↔ ∃ q : Γ(X, U), r = q * homCoord tD D.canonicalHom) := by
  let fU := homCoord tD D.canonicalHom
  have hcan : ∀ r : Γ(X, U), D.canonicalHom.app U r = (r * fU) • tD.gen := fun r => by
    rw [unitHom_app_apply, ← tD.smul_coord_self (D.canonicalHom.app U (1 : Γ(X, U))),
      smul_smul]; rfl
  let η := (Scheme.Modules.pullbackPushforwardAdjunction D.ι).unit.app D.lineBundle
  have hcompU : D.canonicalHom.app U ≫ η.app U = 0 := by
    change (D.canonicalHom ≫ η).app U = 0; rw [D.comp_unit_zero]; rfl
  have hlimP := isLimitForkMapOfIsLimit (Scheme.Modules.toPresheaf X)
    D.comp_unit_zero D.shortExact.fIsKernel
  have hcompP : (Scheme.Modules.toPresheaf X).map D.canonicalHom ≫
      (Scheme.Modules.toPresheaf X).map η = 0 := by
    rw [← Functor.map_comp, D.comp_unit_zero, Functor.map_zero]
  have hlimU : IsLimit (KernelFork.ofι (D.canonicalHom.app U) hcompU) :=
    IsLimit.ofIsoLimit
      (isLimitForkMapOfIsLimit ((evaluation (X.Opens)ᵒᵖ Ab.{u}).obj (op U)) hcompP hlimP)
      (Fork.ext (Iso.refl _) (Category.id_comp _))
  have hinj : Function.Injective (D.canonicalHom.app U) :=
    (AddCommGrpCat.mono_iff_injective _).mp (mono_of_isLimit_fork hlimU)
  have hnz : ∀ r : Γ(X, U), r * fU = 0 → r = 0 := fun r hr =>
    hinj (by rw [hcan, hr, zero_smul]; exact (map_zero (D.canonicalHom.app U).hom).symm)
  let tDV := tD.pullback D.ι
  have hη : ∀ r : Γ(X, U), pbUnitApp D.ι D.lineBundle U (r • tD.gen) =
      D.ι.app U r • tDV.1.gen := fun r => by
    rw [tDV.2]; exact pbUnitApp_smul D.ι D.lineBundle U r tD.gen
  refine ⟨hnz, fun r => ⟨fun hr0 => ?_, ?_⟩⟩
  · have h0 : η.app U (r • tD.gen) = 0 := by
      change pbUnitApp D.ι D.lineBundle U (r • tD.gen) = 0; rw [hη, hr0, zero_smul]
    let g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ D.lineBundle.presheaf.obj (op U) :=
      AddCommGrpCat.ofHom
        { toFun := fun n => n.down • (r • tD.gen)
          map_zero' := zero_zsmul _
          map_add' := fun a b => add_zsmul _ a.down b.down }
    have hg0 : g ≫ η.app U = 0 := by
      ext x
      change η.app U (x.down • (r • tD.gen)) = 0
      rw [map_zsmul, h0, smul_zero]
    let lPair := KernelFork.IsLimit.lift' hlimU g hg0
    let l := lPair.1
    have hl : l ≫ D.canonicalHom.app U = g := lPair.2
    refine ⟨l ⟨1⟩, ?_⟩
    have hl' := ConcreteCategory.congr_hom hl ⟨1⟩
    change D.canonicalHom.app U (l ⟨1⟩) = (1 : ℤ) • (r • tD.gen) at hl'
    rw [one_zsmul, hcan (l ⟨1⟩)] at hl'
    have hc := congrArg (tD.coord le_rfl) hl'
    rw [map_smul, map_smul, tD.coord_gen_self, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hc
    exact hc.symm
  · rintro ⟨q, rfl⟩
    have h0 : pbUnitApp D.ι D.lineBundle U ((q * fU) • tD.gen) = 0 := by
      rw [← hcan]; exact ConcreteCategory.congr_hom hcompU q
    rw [hη] at h0
    have hc := congrArg (tDV.1.coord le_rfl) h0
    rw [LinearMap.map_zero, map_smul, tDV.1.coord_gen_self, smul_eq_mul, mul_one] at hc
    exact hc

private noncomputable def phiUnit {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    {U : X.Opens} (tL : LocalTriv L U) (tL' : LocalTriv L' U) :
    (Γ(D.divisor, D.ι ⁻¹ᵁ U))ˣ :=
  ((tL.pullback D.ι).1.ofIso φ).transUnit (tL'.pullback D.ι).1

private lemma phiUnit_res {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    {U V : X.Opens} (h : V ≤ U) (tL : LocalTriv L U) (tL' : LocalTriv L' U) :
    (phiUnit D φ (tL.res h) (tL'.res h)).val =
      resRing (show D.ι ⁻¹ᵁ V ≤ D.ι ⁻¹ᵁ U from fun _ hx => h hx)
        (phiUnit D φ tL tL').val := by
  let hD : D.ι ⁻¹ᵁ V ≤ D.ι ⁻¹ᵁ U := fun _ hx => h hx
  have hg1 : ((tL.res h).pullback D.ι).1.gen = resMod _ hD (tL.pullback D.ι).1.gen := by
    rw [((tL.res h).pullback D.ι).2, (tL.pullback D.ι).2]
    exact pbUnitApp_res D.ι L h tL.gen
  have hg2 : ((tL'.res h).pullback D.ι).1.gen = resMod _ hD (tL'.pullback D.ι).1.gen := by
    rw [((tL'.res h).pullback D.ι).2, (tL'.pullback D.ι).2]
    exact pbUnitApp_res D.ι L' h tL'.gen
  have hφ : φ.hom.app (D.ι ⁻¹ᵁ V) ((tL.res h).pullback D.ι).1.gen =
      resRing hD (phiUnit D φ tL tL').val • ((tL'.res h).pullback D.ι).1.gen := by
    have hhr : φ.hom.app (D.ι ⁻¹ᵁ V)
        (resMod (restrictToDivisor D L) hD (tL.pullback D.ι).1.gen) =
        resMod (restrictToDivisor D L') hD (φ.hom.app (D.ι ⁻¹ᵁ U) (tL.pullback D.ι).1.gen) :=
      hom_res φ.hom hD (tL.pullback D.ι).1.gen
    have h0 : φ.hom.app (D.ι ⁻¹ᵁ U) (tL.pullback D.ι).1.gen =
        (phiUnit D φ tL tL').val • (tL'.pullback D.ι).1.gen :=
      ((tL.pullback D.ι).1.ofIso φ).gen_eq_transUnit (tL'.pullback D.ι).1
    have hrs : resMod (restrictToDivisor D L') hD
        ((phiUnit D φ tL tL').val • (tL'.pullback D.ι).1.gen) =
        resRing hD (phiUnit D φ tL tL').val •
          resMod (restrictToDivisor D L') hD (tL'.pullback D.ι).1.gen :=
      resMod_smul (restrictToDivisor D L') hD _ _
    exact (congrArg (φ.hom.app (D.ι ⁻¹ᵁ V)) hg1).trans
      (hhr.trans ((congrArg (resMod (restrictToDivisor D L') hD) h0).trans
        (hrs.trans (congrArg _ hg2.symm))))
  have hc := congrArg (((tL'.res h).pullback D.ι).1.coord le_rfl) hφ
  rw [map_smul, ((tL'.res h).pullback D.ι).1.coord_gen_self, smul_eq_mul, mul_one] at hc
  exact hc

private lemma phiUnit_lifts {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (s : L.sections) (s' : L'.sections)
    (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
    {U : X.Opens} (hAff : IsAffineOpen U)
    (tL : LocalTriv L U) (tL' : LocalTriv L' U) (tD : LocalTriv D.lineBundle U) :
    ∃ a a' h b : Γ(X, U),
      D.ι.app U a = (phiUnit D φ tL tL').val ∧
      a * a' + h * homCoord tD D.canonicalHom = 1 ∧
      secCoord tL' s' = a * secCoord tL s + b * homCoord tD D.canonicalHom := by
  have : IsClosedImmersion D.ι := D.isClosedImmersion
  have hsurj : Function.Surjective (D.ι.app U) := Scheme.Hom.app_surjective D.ι U hAff
  let u := phiUnit D φ tL tL'
  obtain ⟨a, ha⟩ := hsurj u.val
  obtain ⟨a', ha'⟩ := hsurj u.inv
  rcases cartier_local_exact D tD with ⟨-, hker⟩
  obtain ⟨h, hh⟩ := (hker (1 - a * a')).mp (by
    rw [map_sub, map_one, map_mul, ha, ha', u.val_inv, sub_self])
  have hsec : D.ι.app U (secCoord tL' s' - a * secCoord tL s) = 0 := by
    let adj := Scheme.Modules.pullbackPushforwardAdjunction D.ι
    have happ : φ.hom.app (D.ι ⁻¹ᵁ U)
        (pbUnitApp D.ι L U ((sectionHom s).app U (1 : Γ(X, U)))) =
        pbUnitApp D.ι L' U ((sectionHom s').app U (1 : Γ(X, U))) := by
      have h1 := congrArg (adj.homEquiv (structModule X) (restrictToDivisor D L')) hφ
      have hl : adj.homEquiv (structModule X) (restrictToDivisor D L')
          (restrictSection D s ≫ φ.hom) =
          sectionHom s ≫ adj.unit.app L ≫ (Scheme.Modules.pushforward D.ι).map φ.hom := by
        rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
        exact congrArg (· ≫ (Scheme.Modules.pushforward D.ι).map φ.hom)
          (adj.unit.naturality (sectionHom s)).symm
      have hr : adj.homEquiv (structModule X) (restrictToDivisor D L') (restrictSection D s') =
          sectionHom s' ≫ adj.unit.app L' := by
        rw [Adjunction.homEquiv_unit]; exact (adj.unit.naturality (sectionHom s')).symm
      rw [hl, hr] at h1
      exact ConcreteCategory.congr_hom
        (congrArg (fun k : structModule X ⟶
            (Scheme.Modules.pushforward D.ι).obj (restrictToDivisor D L') => k.app U) h1)
        (1 : Γ(X, U))
    rw [sectionHom_app_apply, sectionHom_app_apply, one_smul, one_smul,
      ← tL.smul_coord_self (s.val (op U)), ← tL'.smul_coord_self (s'.val (op U)),
      pbUnitApp_smul, pbUnitApp_smul,
      ← (tL.pullback D.ι).2, ← (tL'.pullback D.ι).2] at happ
    have hsmφ : φ.hom.app (D.ι ⁻¹ᵁ U)
        (D.ι.app U (tL.coord le_rfl (s.val (op U))) • (tL.pullback D.ι).1.gen) =
        D.ι.app U (tL.coord le_rfl (s.val (op U))) •
          φ.hom.app (D.ι ⁻¹ᵁ U) (tL.pullback D.ι).1.gen :=
      Scheme.Modules.Hom.app_smul φ.hom _ _
    rw [hsmφ] at happ
    have hφg : φ.hom.app (D.ι ⁻¹ᵁ U) (tL.pullback D.ι).1.gen =
        u.val • (tL'.pullback D.ι).1.gen :=
      ((tL.pullback D.ι).1.ofIso φ).gen_eq_transUnit (tL'.pullback D.ι).1
    have happ' : (D.ι.app U (tL.coord le_rfl (s.val (op U))) * u.val) •
        (tL'.pullback D.ι).1.gen =
        D.ι.app U (tL'.coord le_rfl (s'.val (op U))) • (tL'.pullback D.ι).1.gen := by
      have hmul : D.ι.app U (tL.coord le_rfl (s.val (op U))) •
          (u.val • (tL'.pullback D.ι).1.gen) =
          (D.ι.app U (tL.coord le_rfl (s.val (op U))) * u.val) • (tL'.pullback D.ι).1.gen :=
        smul_smul _ _ _
      exact hmul.symm.trans ((congrArg _ hφg.symm).trans happ)
    have hc := congrArg ((tL'.pullback D.ι).1.coord le_rfl) happ'
    rw [map_smul, map_smul, (tL'.pullback D.ι).1.coord_gen_self,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hc
    change D.ι.app U (secCoord tL' s' - a * secCoord tL s) = 0
    rw [map_sub, map_mul, ha, mul_comm u.val]
    exact sub_eq_zero.mpr hc.symm
  obtain ⟨b, hb⟩ := (hker _).mp hsec
  exact ⟨a, a', h, b, ha, by linear_combination -hh, by linear_combination hb⟩

private lemma phiUnit_lift_unique {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (s : L.sections) (s' : L'.sections)
    (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    {U : X.Opens} (tL : LocalTriv L U) (tL' : LocalTriv L' U) (tD : LocalTriv D.lineBundle U)
    {a₁ b₁ a₂ b₂ : Γ(X, U)}
    (ha₁ : D.ι.app U a₁ = (phiUnit D φ tL tL').val)
    (hb₁ : secCoord tL' s' = a₁ * secCoord tL s + b₁ * homCoord tD D.canonicalHom)
    (ha₂ : D.ι.app U a₂ = (phiUnit D φ tL tL').val)
    (hb₂ : secCoord tL' s' = a₂ * secCoord tL s + b₂ * homCoord tD D.canonicalHom) :
    ∃ c : Γ(X, U), a₂ = a₁ + c * homCoord tD D.canonicalHom ∧ b₂ = b₁ - c * secCoord tL s := by
  rcases cartier_local_exact D tD with ⟨hnz, hker⟩
  obtain ⟨c, hc⟩ := (hker (a₂ - a₁)).mp (by rw [map_sub, ha₂, ha₁, sub_self])
  have ha : a₂ = a₁ + c * homCoord tD D.canonicalHom := by linear_combination hc
  refine ⟨c, ha, ?_⟩
  have hdiff : (b₂ - (b₁ - c * secCoord tL s)) * homCoord tD D.canonicalHom = 0 := by
    have heq := hb₁.symm.trans hb₂
    rw [ha] at heq; linear_combination -heq
  linear_combination hnz _ hdiff

private lemma phiUnit_change_triv {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    {U : X.Opens} (tL₁ tL₂ : LocalTriv L U) (tL'₁ tL'₂ : LocalTriv L' U) :
    (phiUnit D φ tL₂ tL'₂).val =
      D.ι.app U (tL'₁.transUnit tL'₂).val *
        (phiUnit D φ tL₁ tL'₁).val *
        D.ι.app U (tL₂.transUnit tL₁).val := by
  dsimp [phiUnit]
  have h1 := LocalTriv.transUnit_trans
    ((tL₂.pullback D.ι).1.ofIso φ) ((tL₁.pullback D.ι).1.ofIso φ) (tL'₂.pullback D.ι).1
  have h2 := LocalTriv.transUnit_trans
    ((tL₁.pullback D.ι).1.ofIso φ) (tL'₁.pullback D.ι).1 (tL'₂.pullback D.ι).1
  have h3 : (((tL₂.pullback D.ι).1.ofIso φ).transUnit ((tL₁.pullback D.ι).1.ofIso φ)).val =
      D.ι.app U (tL₂.transUnit tL₁).val := by
    rw [← LocalTriv.pullback_transUnit D.ι tL₂ tL₁]
    change (tL₁.pullback D.ι).1.coord le_rfl
        (φ.inv.app (D.ι ⁻¹ᵁ U) (φ.hom.app (D.ι ⁻¹ᵁ U) (tL₂.pullback D.ι).1.gen)) =
      (tL₁.pullback D.ι).1.coord le_rfl (tL₂.pullback D.ι).1.gen
    have hg := ConcreteCategory.congr_hom
      (congrArg (fun k : restrictToDivisor D L ⟶ restrictToDivisor D L => k.app (D.ι ⁻¹ᵁ U))
        φ.hom_inv_id) (tL₂.pullback D.ι).1.gen
    exact congrArg ((tL₁.pullback D.ι).1.coord le_rfl) hg
  have h4 := LocalTriv.pullback_transUnit D.ι tL'₁ tL'₂
  exact h1.trans (by rw [h2, h3]; change ((((tL'₁.pullback D.ι).1.transUnit
    (tL'₂.pullback D.ι).1).val * _) * _) = _; rw [h4])

private lemma phiUnit_refl {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {U : X.Opens} (tL : LocalTriv L U) :
    (phiUnit D (Iso.refl (restrictToDivisor D L)) tL tL).val = 1 :=
  (tL.pullback D.ι).1.coord_gen_self

private lemma phiUnit_comp {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L₁ L₂ L₃ : X.Modules}
    (φ₁ : restrictToDivisor D L₁ ≅ restrictToDivisor D L₂)
    (φ₂ : restrictToDivisor D L₂ ≅ restrictToDivisor D L₃)
    {U : X.Opens} (t₁ : LocalTriv L₁ U) (t₂ : LocalTriv L₂ U) (t₃ : LocalTriv L₃ U) :
    (phiUnit D (φ₁ ≪≫ φ₂) t₁ t₃).val =
      (phiUnit D φ₂ t₂ t₃).val * (phiUnit D φ₁ t₁ t₂).val := by
  have hg1 : φ₁.hom.app (D.ι ⁻¹ᵁ U) (t₁.pullback D.ι).1.gen =
      (phiUnit D φ₁ t₁ t₂).val • (t₂.pullback D.ι).1.gen :=
    ((t₁.pullback D.ι).1.ofIso φ₁).gen_eq_transUnit (t₂.pullback D.ι).1
  have hg2 : φ₂.hom.app (D.ι ⁻¹ᵁ U) (t₂.pullback D.ι).1.gen =
      (phiUnit D φ₂ t₂ t₃).val • (t₃.pullback D.ι).1.gen :=
    ((t₂.pullback D.ι).1.ofIso φ₂).gen_eq_transUnit (t₃.pullback D.ι).1
  change (t₃.pullback D.ι).1.coord le_rfl
    (φ₂.hom.app (D.ι ⁻¹ᵁ U) (φ₁.hom.app (D.ι ⁻¹ᵁ U) (t₁.pullback D.ι).1.gen)) = _
  have hsm2 : φ₂.hom.app (D.ι ⁻¹ᵁ U) ((phiUnit D φ₁ t₁ t₂).val • (t₂.pullback D.ι).1.gen) =
      (phiUnit D φ₁ t₁ t₂).val • φ₂.hom.app (D.ι ⁻¹ᵁ U) (t₂.pullback D.ι).1.gen :=
    Scheme.Modules.Hom.app_smul φ₂.hom _ _
  have hchain : φ₂.hom.app (D.ι ⁻¹ᵁ U) (φ₁.hom.app (D.ι ⁻¹ᵁ U) (t₁.pullback D.ι).1.gen) =
      ((phiUnit D φ₁ t₁ t₂).val * (phiUnit D φ₂ t₂ t₃).val) • (t₃.pullback D.ι).1.gen :=
    (congrArg (φ₂.hom.app (D.ι ⁻¹ᵁ U)) hg1).trans
      (hsm2.trans ((congrArg _ hg2).trans (smul_smul _ _ _)))
  rw [hchain, map_smul, (t₃.pullback D.ι).1.coord_gen_self, smul_eq_mul, mul_one, mul_comm]

private lemma exists_affine_triv3 {X : Scheme.{u}} {L₁ L₂ L₃ : X.Modules}
    (h₁ : IsLineBundle L₁) (h₂ : IsLineBundle L₂) (h₃ : IsLineBundle L₃) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      Nonempty (LocalTriv L₁ U) ∧ Nonempty (LocalTriv L₂ U) ∧ Nonempty (LocalTriv L₃ U) := by
  rcases (isLineBundle_iff_localTriv L₁).mp h₁ x with ⟨U₁, hx₁, ⟨t₁⟩⟩
  rcases (isLineBundle_iff_localTriv L₂).mp h₂ x with ⟨U₂, hx₂, ⟨t₂⟩⟩
  rcases (isLineBundle_iff_localTriv L₃).mp h₃ x with ⟨U₃, hx₃, ⟨t₃⟩⟩
  obtain ⟨U, hAff, hxU, hle⟩ :=
    Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show x ∈ (U₁ ⊓ U₂) ⊓ U₃ from ⟨⟨hx₁, hx₂⟩, hx₃⟩)
  exact ⟨U, hxU, hAff,
    ⟨t₁.res (hle.trans (inf_le_left.trans inf_le_left))⟩,
    ⟨t₂.res (hle.trans (inf_le_left.trans inf_le_right))⟩,
    ⟨t₃.res (hle.trans inf_le_right)⟩⟩

private noncomputable def quotAdj1 {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) :
    L ⟶ (Scheme.Modules.pushforward f).obj Q :=
  biprod.inl ≫ cokernel.π (biprod.lift (sectionHom s) D.canonicalHom) ≫
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (koszulCoker D L s) Q q

private noncomputable def quotAdj2 {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) :
    D.lineBundle ⟶ (Scheme.Modules.pushforward f).obj Q :=
  biprod.inr ≫ cokernel.π (biprod.lift (sectionHom s) D.canonicalHom) ≫
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (koszulCoker D L s) Q q

private lemma quotAdj_rel {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) :
    sectionHom s ≫ quotAdj1 D q + D.canonicalHom ≫ quotAdj2 D q = 0 := by
  have h : biprod.lift (sectionHom s) D.canonicalHom ≫
      (cokernel.π (biprod.lift (sectionHom s) D.canonicalHom) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (koszulCoker D L s) Q q) = 0 := by
    have hc : biprod.lift (sectionHom s) D.canonicalHom ≫
        cokernel.π (biprod.lift (sectionHom s) D.canonicalHom) = 0 := cokernel.condition _
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc).trans Limits.zero_comp)
  have hid : 𝟙 (L ⊞ D.lineBundle) = biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr :=
    biprod.total.symm
  calc sectionHom s ≫ quotAdj1 D q + D.canonicalHom ≫ quotAdj2 D q
      = biprod.lift (sectionHom s) D.canonicalHom ≫
          (biprod.fst ≫ biprod.inl + biprod.snd ≫ biprod.inr) ≫
          (cokernel.π _ ≫
            (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (koszulCoker D L s) Q q) := by
        simp only [quotAdj1, quotAdj2, Preadditive.add_comp, Preadditive.comp_add,
          biprod.lift_fst_assoc, biprod.lift_snd_assoc, Category.assoc]
    _ = 0 := by rw [← hid, Category.id_comp, h]

private noncomputable def mkKoszulQuot {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (a₁ : L ⟶ (Scheme.Modules.pushforward f).obj Q)
    (a₂ : D.lineBundle ⟶ (Scheme.Modules.pushforward f).obj Q)
    (hrel : sectionHom s ≫ a₁ + D.canonicalHom ≫ a₂ = 0) :
    (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (koszulCoker D L s) Q).symm
    (cokernel.desc (biprod.lift (sectionHom s) D.canonicalHom) (biprod.desc a₁ a₂)
      (by simp [biprod.lift_desc, hrel]))

private lemma quotAdj1_mk {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (a₁ : L ⟶ (Scheme.Modules.pushforward f).obj Q)
    (a₂ : D.lineBundle ⟶ (Scheme.Modules.pushforward f).obj Q)
    (hrel : sectionHom s ≫ a₁ + D.canonicalHom ≫ a₂ = 0) :
    quotAdj1 D (mkKoszulQuot D a₁ a₂ hrel) = a₁ := by
  unfold quotAdj1 mkKoszulQuot
  have he := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (koszulCoker D L s) Q).apply_symm_apply
    (cokernel.desc (biprod.lift (sectionHom s) D.canonicalHom) (biprod.desc a₁ a₂)
      (by simp [biprod.lift_desc, hrel]))
  rw [he, cokernel.π_desc, biprod.inl_desc]

private lemma quotAdj2_mk {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (a₁ : L ⟶ (Scheme.Modules.pushforward f).obj Q)
    (a₂ : D.lineBundle ⟶ (Scheme.Modules.pushforward f).obj Q)
    (hrel : sectionHom s ≫ a₁ + D.canonicalHom ≫ a₂ = 0) :
    quotAdj2 D (mkKoszulQuot D a₁ a₂ hrel) = a₂ := by
  unfold quotAdj2 mkKoszulQuot
  have he := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (koszulCoker D L s) Q).apply_symm_apply
    (cokernel.desc (biprod.lift (sectionHom s) D.canonicalHom) (biprod.desc a₁ a₂)
      (by simp [biprod.lift_desc, hrel]))
  rw [he, cokernel.π_desc, biprod.inr_desc]

private lemma koszulQuot_ext {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    {q₁ q₂ : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q}
    (h₁ : quotAdj1 D q₁ = quotAdj1 D q₂) (h₂ : quotAdj2 D q₁ = quotAdj2 D q₂) :
    q₁ = q₂ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (koszulCoker D L s) Q).injective
  apply (cancel_epi (cokernel.π (biprod.lift (sectionHom s) D.canonicalHom))).mp
  exact biprod.hom_ext' _ _ h₁ h₂

private lemma quotAdj_comp {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q₁ Q₂ : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q₁) (α : Q₁ ⟶ Q₂) :
    quotAdj1 D (q ≫ α) = quotAdj1 D q ≫ (Scheme.Modules.pushforward f).map α ∧
    quotAdj2 D (q ≫ α) = quotAdj2 D q ≫ (Scheme.Modules.pushforward f).map α :=
  ⟨by simp only [quotAdj1, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]; rfl,
   by simp only [quotAdj2, Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc]; rfl⟩

private noncomputable def pullRing {X T : Scheme.{u}} (f : T ⟶ X) {U : X.Opens} {W : T.Opens}
    (hW : W ≤ f ⁻¹ᵁ U) : Γ(X, U) →+* Γ(T, W) :=
  (resRing hW).comp (f.app U).hom

private lemma pullRing_res {X T : Scheme.{u}} (f : T ⟶ X) {U' U : X.Opens} (hU : U' ≤ U)
    {W' W : T.Opens} (hW' : W' ≤ W) (hW : W ≤ f ⁻¹ᵁ U) (hW'U' : W' ≤ f ⁻¹ᵁ U') (r : Γ(X, U)) :
    pullRing f hW'U' (resRing hU r) = resRing hW' (pullRing f hW r) := by
  dsimp [pullRing]
  have hnat := ConcreteCategory.congr_hom (f.naturality (homOfLE hU).op) r
  change f.app U' (resRing hU r) =
    resRing (show f ⁻¹ᵁ U' ≤ f ⁻¹ᵁ U from fun _ hx => hU hx) (f.app U r) at hnat
  rw [hnat, resRing_comp, resRing_comp]

private noncomputable def locP1 {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    {U : X.Opens} (tL : LocalTriv L U) {W : T.Opens} (hW : W ≤ f ⁻¹ᵁ U) (tQ : LocalTriv Q W) :
    Γ(T, W) :=
  tQ.coord le_rfl (resMod Q hW (pushApp (quotAdj1 D q) U tL.gen))

private noncomputable def locP2 {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    {U : X.Opens} (tD : LocalTriv D.lineBundle U) {W : T.Opens} (hW : W ≤ f ⁻¹ᵁ U)
    (tQ : LocalTriv Q W) : Γ(T, W) :=
  tQ.coord le_rfl (resMod Q hW (pushApp (quotAdj2 D q) U tD.gen))

private lemma locP1_res {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    {U' U : X.Opens} (hU : U' ≤ U) (tL : LocalTriv L U)
    {W' W : T.Opens} (hW' : W' ≤ W) (hW : W ≤ f ⁻¹ᵁ U) (hW'U' : W' ≤ f ⁻¹ᵁ U')
    (tQ : LocalTriv Q W) :
    locP1 D q (tL.res hU) hW'U' (tQ.res hW') = resRing hW' (locP1 D q tL hW tQ) := by
  dsimp [locP1, LocalTriv.res]
  rw [pushApp_res (quotAdj1 D q) hU, ← tQ.coord_res hW' le_rfl]
  exact congrArg (tQ.coord hW') ((resMod_comp Q hW'U' (fun _ hx => hU hx) _).trans
    (resMod_comp Q hW' hW _).symm)

private lemma locP2_res {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    {U' U : X.Opens} (hU : U' ≤ U) (tD : LocalTriv D.lineBundle U)
    {W' W : T.Opens} (hW' : W' ≤ W) (hW : W ≤ f ⁻¹ᵁ U) (hW'U' : W' ≤ f ⁻¹ᵁ U')
    (tQ : LocalTriv Q W) :
    locP2 D q (tD.res hU) hW'U' (tQ.res hW') = resRing hW' (locP2 D q tD hW tQ) := by
  dsimp [locP2, LocalTriv.res]
  rw [pushApp_res (quotAdj2 D q) hU, ← tQ.coord_res hW' le_rfl]
  exact congrArg (tQ.coord hW') ((resMod_comp Q hW'U' (fun _ hx => hU hx) _).trans
    (resMod_comp Q hW' hW _).symm)

private lemma locP1_change {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    {U : X.Opens} (tL₁ tL₂ : LocalTriv L U) {W : T.Opens} (hW : W ≤ f ⁻¹ᵁ U)
    (tQ₁ tQ₂ : LocalTriv Q W) :
    locP1 D q tL₂ hW tQ₂ =
      (tQ₁.transUnit tQ₂).val * pullRing f hW (tL₂.transUnit tL₁).val * locP1 D q tL₁ hW tQ₁ := by
  dsimp [locP1]
  rw [tL₂.gen_eq_transUnit tL₁, pushApp_smul, resMod_smul, map_smul, smul_eq_mul,
    tQ₁.coord_eq_transUnit tQ₂ le_rfl, resRing_id]; dsimp [pullRing]; ring

private lemma locP2_change {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    {U : X.Opens} (tD₁ tD₂ : LocalTriv D.lineBundle U) {W : T.Opens} (hW : W ≤ f ⁻¹ᵁ U)
    (tQ₁ tQ₂ : LocalTriv Q W) :
    locP2 D q tD₂ hW tQ₂ =
      (tQ₁.transUnit tQ₂).val * pullRing f hW (tD₂.transUnit tD₁).val * locP2 D q tD₁ hW tQ₁ := by
  dsimp [locP2]
  rw [tD₂.gen_eq_transUnit tD₁, pushApp_smul, resMod_smul, map_smul, smul_eq_mul,
    tQ₁.coord_eq_transUnit tQ₂ le_rfl, resRing_id]; dsimp [pullRing]; ring

private lemma locP_ofIso {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q₁ Q₂ : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q₁) (α : Q₁ ≅ Q₂)
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    {W : T.Opens} (hW : W ≤ f ⁻¹ᵁ U) (tQ : LocalTriv Q₁ W) :
    locP1 D (q ≫ α.hom) tL hW (tQ.ofIso α) = locP1 D q tL hW tQ ∧
    locP2 D (q ≫ α.hom) tD hW (tQ.ofIso α) = locP2 D q tD hW tQ := by
  rcases quotAdj_comp D q α.hom with ⟨h1, h2⟩
  have cancel (x : Γ(Q₁, f ⁻¹ᵁ U)) :
      α.inv.app W (resMod Q₂ hW (α.hom.app (f ⁻¹ᵁ U) x)) = resMod Q₁ hW x := by
    rw [← hom_res α.hom hW]
    exact ConcreteCategory.congr_hom (congrArg (fun k : Q₁ ⟶ Q₁ => k.app W) α.hom_inv_id) _
  exact ⟨by dsimp [locP1, LocalTriv.ofIso]; rw [h1]; exact congrArg (tQ.coord le_rfl) (cancel _),
         by dsimp [locP2, LocalTriv.ofIso]; rw [h2]; exact congrArg (tQ.coord le_rfl) (cancel _)⟩

private lemma locP_rel {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f : T ⟶ X} {Q : T.Modules}
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    {W : T.Opens} (hW : W ≤ f ⁻¹ᵁ U) (tQ : LocalTriv Q W) :
    pullRing f hW (secCoord tL s) * locP1 D q tL hW tQ +
      pullRing f hW (homCoord tD D.canonicalHom) * locP2 D q tD hW tQ = 0 := by
  have hr := ConcreteCategory.congr_hom
    (congrArg (fun k : structModule X ⟶ (Scheme.Modules.pushforward f).obj Q => k.app U)
      (quotAdj_rel D q)) (1 : Γ(X, U))
  change pushApp (quotAdj1 D q) U ((sectionHom s).app U (1 : Γ(X, U))) +
    pushApp (quotAdj2 D q) U (D.canonicalHom.app U (1 : Γ(X, U))) = 0 at hr
  rw [sectionHom_app_apply, one_smul,
    ← tL.smul_coord_self (s.val (op U)),
    ← tD.smul_coord_self (D.canonicalHom.app U (1 : Γ(X, U))),
    pushApp_smul, pushApp_smul] at hr
  have hres := congrArg (fun z : Γ(Q, f ⁻¹ᵁ U) => tQ.coord le_rfl (resMod Q hW z)) hr
  rw [resMod_zero, LinearMap.map_zero, resMod_add, map_add, resMod_smul, resMod_smul,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hres
  exact hres

private lemma koszulQuot_eq_of_locP {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) {s : L.sections} {f : T ⟶ X}
    {Q : T.Modules} (hQ : IsLineBundle Q)
    {q₁ q₂ : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q}
    (h1 : ∀ (U : X.Opens) (tL : LocalTriv L U) (_ : LocalTriv D.lineBundle U)
      (W : T.Opens) (hW : W ≤ f ⁻¹ᵁ U) (tQ : LocalTriv Q W),
      locP1 D q₁ tL hW tQ = locP1 D q₂ tL hW tQ)
    (h2 : ∀ (U : X.Opens) (_ : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
      (W : T.Opens) (hW : W ≤ f ⁻¹ᵁ U) (tQ : LocalTriv Q W),
      locP2 D q₁ tD hW tQ = locP2 D q₂ tD hW tQ) : q₁ = q₂ := by
  have cov : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Nonempty (LocalTriv L U) ∧ Nonempty (LocalTriv D.lineBundle U) := fun x => by
    rcases (isLineBundle_iff_localTriv L).mp hL x with ⟨U₁, h₁, ⟨tL⟩⟩
    rcases (isLineBundle_iff_localTriv D.lineBundle).mp D.isLineBundle x with ⟨U₂, h₂, ⟨tD⟩⟩
    exact ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, ⟨tL.res inf_le_left⟩, ⟨tD.res inf_le_right⟩⟩
  choose U hxU htL htD using cov
  have covQ : ∀ t : T, ∃ V : T.Opens, t ∈ V ∧ Nonempty (LocalTriv Q V) :=
    (isLineBundle_iff_localTriv Q).mp hQ
  choose V htV htQ using covQ
  refine koszulQuot_ext D
    (hom_ext_on_cover U (fun x _ => Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x U' hU' m => ?_)
    (hom_ext_on_cover U (fun x _ => Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x U' hU' m => ?_)
  · let tL := (htL x).some.res hU'
    let tD := (htD x).some.res hU'
    change pushApp (quotAdj1 D q₁) U' m = pushApp (quotAdj1 D q₂) U' m
    rw [← tL.smul_coord_self m, pushApp_smul, pushApp_smul]; congr 1
    refine module_section_ext Q V (f ⁻¹ᵁ U') (fun t _ => Opens.mem_iSup.mpr ⟨t, htV t⟩) fun t => ?_
    let tQ := (htQ t).some.res (inf_le_right : f ⁻¹ᵁ U' ⊓ V t ≤ V t)
    rw [← tQ.smul_coord_self (resMod Q inf_le_left (pushApp (quotAdj1 D q₁) U' tL.gen)),
      ← tQ.smul_coord_self (resMod Q inf_le_left (pushApp (quotAdj1 D q₂) U' tL.gen))]
    exact congrArg (· • tQ.gen) (h1 U' tL tD _ inf_le_left tQ)
  · let tL := (htL x).some.res hU'
    let tD := (htD x).some.res hU'
    change pushApp (quotAdj2 D q₁) U' m = pushApp (quotAdj2 D q₂) U' m
    rw [← tD.smul_coord_self m, pushApp_smul, pushApp_smul]; congr 1
    refine module_section_ext Q V (f ⁻¹ᵁ U') (fun t _ => Opens.mem_iSup.mpr ⟨t, htV t⟩) fun t => ?_
    let tQ := (htQ t).some.res (inf_le_right : f ⁻¹ᵁ U' ⊓ V t ≤ V t)
    rw [← tQ.smul_coord_self (resMod Q inf_le_left (pushApp (quotAdj2 D q₁) U' tD.gen)),
      ← tQ.smul_coord_self (resMod Q inf_le_left (pushApp (quotAdj2 D q₂) U' tD.gen))]
    exact congrArg (· • tQ.gen) (h2 U' tL tD _ inf_le_left tQ)

private lemma locP_pullback {X Y T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {π : Y ⟶ X} {O1 : Y.Modules}
    (q : (Scheme.Modules.pullback π).obj (koszulCoker D L s) ⟶ O1)
    {f : T ⟶ X} (g : T ⟶ Y) (h : g ≫ π = f)
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    {W : Y.Opens} (hW : W ≤ π ⁻¹ᵁ U) (tO : LocalTriv O1 W) :
    have hWg : g ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := by subst h; exact fun _ hx => hW hx
    locP1 D (pullbackQuotHom q g h) tL hWg (tO.pullback g).1 =
      g.app W (locP1 D q tL hW tO) ∧
    locP2 D (pullbackQuotHom q g h) tD hWg (tO.pullback g).1 =
      g.app W (locP2 D q tD hW tO) := by
  subst h
  have hWg : g ⁻¹ᵁ W ≤ (g ≫ π) ⁻¹ᵁ U := fun _ hx => hW hx
  let E := koszulCoker D L s
  have hadj : (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ π)).homEquiv E _
      (pullbackQuotHom q g rfl) =
      ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv E O1 q) ≫
        (Scheme.Modules.pushforward π).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app O1) ≫
        (Scheme.Modules.pushforwardComp g π).hom.app ((Scheme.Modules.pullback g).obj O1) := by
    dsimp [pullbackQuotHom]
    have hcg : (Scheme.Modules.pullbackCongr (rfl : g ≫ π = g ≫ π)).hom.app E = 𝟙 _ := rfl
    rw [hcg, Category.id_comp]
    let adjComp := (Scheme.Modules.pullbackPushforwardAdjunction π).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g)
    have hconj := Scheme.Modules.conjugateEquiv_pullbackComp_inv g π
    have huE := unit_conjugateEquiv adjComp
      (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ π))
      (Scheme.Modules.pullbackComp g π).inv E
    rw [hconj] at huE
    have huE' : (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ π)).unit.app E ≫
        (Scheme.Modules.pushforward (g ≫ π)).map ((Scheme.Modules.pullbackComp g π).inv.app E) =
        (Scheme.Modules.pullbackPushforwardAdjunction π).unit.app E ≫
          (Scheme.Modules.pushforward π).map
            ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
              ((Scheme.Modules.pullback π).obj E)) ≫
          (Scheme.Modules.pushforwardComp g π).hom.app
            ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback π).obj E)) := by
      dsimp [adjComp] at huE
      rw [Adjunction.comp_unit_app, Category.assoc] at huE
      exact huE.symm
    have hnat : (Scheme.Modules.pushforward π).map
          ((Scheme.Modules.pushforward g).map ((Scheme.Modules.pullback g).map q)) ≫
        (Scheme.Modules.pushforwardComp g π).hom.app ((Scheme.Modules.pullback g).obj O1) =
        (Scheme.Modules.pushforwardComp g π).hom.app
          ((Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback π).obj E)) ≫
        (Scheme.Modules.pushforward (g ≫ π)).map ((Scheme.Modules.pullback g).map q) :=
      (Scheme.Modules.pushforwardComp g π).hom.naturality ((Scheme.Modules.pullback g).map q)
    have hun : (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
          ((Scheme.Modules.pullback π).obj E) ≫
        (Scheme.Modules.pushforward g).map ((Scheme.Modules.pullback g).map q) =
        q ≫ (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app O1 :=
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality q).symm
    simp only [Adjunction.homEquiv_unit, Functor.map_comp]
    rw [← Category.assoc, huE', Category.assoc, Category.assoc, ← hnat]
    simp only [← Category.assoc]; congr 1
    rw [Category.assoc, ← Functor.map_comp, hun, Functor.map_comp, Category.assoc]
  let ηO := (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app O1
  have evalSide {M : X.Modules} (a : M ⟶ (Scheme.Modules.pushforward π).obj O1)
      (a' : M ⟶ (Scheme.Modules.pushforward (g ≫ π)).obj ((Scheme.Modules.pullback g).obj O1))
      (ha : a' = a ≫ (Scheme.Modules.pushforward π).map ηO ≫
        (Scheme.Modules.pushforwardComp g π).hom.app ((Scheme.Modules.pullback g).obj O1))
      (tM : LocalTriv M U) :
      (tO.pullback g).1.coord le_rfl
        (resMod ((Scheme.Modules.pullback g).obj O1) hWg (pushApp a' U tM.gen)) =
      g.app W (tO.coord le_rfl (resMod O1 hW (pushApp a U tM.gen))) := by
    have happ : pushApp a' U tM.gen = pbUnitApp g O1 (π ⁻¹ᵁ U) (pushApp a U tM.gen) := by
      rw [ha]; rfl
    have hpb : resMod ((Scheme.Modules.pullback g).obj O1) hWg
        (pbUnitApp g O1 (π ⁻¹ᵁ U) (pushApp a U tM.gen)) =
        pbUnitApp g O1 W (resMod O1 hW (pushApp a U tM.gen)) :=
      (pbUnitApp_res g O1 hW (pushApp a U tM.gen)).symm
    let r0 := tO.coord le_rfl (resMod O1 hW (pushApp a U tM.gen))
    have hsm : resMod O1 hW (pushApp a U tM.gen) = r0 • tO.gen := (tO.smul_coord_self _).symm
    have hpb2 : pbUnitApp g O1 W (r0 • tO.gen) = g.app W r0 • (tO.pullback g).1.gen :=
      (pbUnitApp_smul g O1 W r0 tO.gen).trans (congrArg _ (tO.pullback g).2.symm)
    conv_lhs => rw [happ, hpb, hsm]
    rw [hpb2, map_smul, (tO.pullback g).1.coord_gen_self, smul_eq_mul, mul_one]
  have hcg0 : (Scheme.Modules.pullbackCongr (rfl : g ≫ π = g ≫ π)).hom.app E = 𝟙 _ := rfl
  have hadj' : (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ π)).homEquiv
      (koszulCoker D L s) ((Scheme.Modules.pullback g).obj O1) (pullbackQuotHom q g rfl) =
      (Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv (koszulCoker D L s) O1 q ≫
        (Scheme.Modules.pushforward π).map ηO ≫
        (Scheme.Modules.pushforwardComp g π).hom.app ((Scheme.Modules.pullback g).obj O1) := by
    have hqeq : pullbackQuotHom q g rfl =
        (Scheme.Modules.pullbackComp g π).inv.app E ≫ (Scheme.Modules.pullback g).map q := by
      dsimp [pullbackQuotHom]; rw [hcg0, Category.id_comp]
    rw [hqeq]; exact hadj
  exact ⟨evalSide (quotAdj1 D q) (quotAdj1 D (pullbackQuotHom q g rfl))
           (by dsimp only [quotAdj1]; rw [hadj']; exact (Category.assoc _ _ _).symm) tL,
         evalSide (quotAdj2 D q) (quotAdj2 D (pullbackQuotHom q g rfl))
           (by dsimp only [quotAdj2]; rw [hadj']; exact (Category.assoc _ _ _).symm) tD⟩

private lemma locP_pullbackCongr {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} {s : L.sections} {f₁ f₂ : T ⟶ X} (hf : f₁ = f₂) {Q : T.Modules}
    (q : (Scheme.Modules.pullback f₁).obj (koszulCoker D L s) ⟶ Q)
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    {W : T.Opens} (h₁ : W ≤ f₁ ⁻¹ᵁ U) (h₂ : W ≤ f₂ ⁻¹ᵁ U) (tQ : LocalTriv Q W) :
    locP1 D ((Scheme.Modules.pullbackCongr hf.symm).hom.app _ ≫ q) tL h₂ tQ =
      locP1 D q tL h₁ tQ ∧
    locP2 D ((Scheme.Modules.pullbackCongr hf.symm).hom.app _ ≫ q) tD h₂ tQ =
      locP2 D q tD h₁ tQ := by
  subst hf
  change locP1 D (𝟙 _ ≫ q) tL h₂ tQ = _ ∧ locP2 D (𝟙 _ ≫ q) tD h₂ tQ = _
  rw [Category.id_comp]; exact ⟨rfl, rfl⟩

private lemma epi_pullbackQuotHom {X Y T : Scheme.{u}} {E : X.Modules} {π : Y ⟶ X}
    {O1 : Y.Modules} (q : (Scheme.Modules.pullback π).obj E ⟶ O1) [Epi q]
    {f : T ⟶ X} (g : T ⟶ Y) (h : g ≫ π = f) :
    Epi (pullbackQuotHom q g h) := by
  unfold pullbackQuotHom
  have h1 : Epi ((Scheme.Modules.pullbackCongr h.symm).hom.app E) := inferInstance
  have h2 : Epi ((Scheme.Modules.pullbackComp g π).inv.app E) := inferInstance
  have h3 : Epi ((Scheme.Modules.pullback g).map q) := inferInstance
  exact epi_comp _ _

private lemma epi_koszulQuot_iff {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) {s : L.sections} {f : T ⟶ X}
    {Q : T.Modules} (hQ : IsLineBundle Q)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) :
    Epi q ↔
      ∀ (U : X.Opens) (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
        (W : T.Opens), IsAffineOpen W → ∀ (hW : W ≤ f ⁻¹ᵁ U) (tQ : LocalTriv Q W),
        ∃ c₁ c₂ : Γ(T, W), c₁ * locP1 D q tL hW tQ + c₂ * locP2 D q tD hW tQ = 1 := by
  constructor
  · intro hEpi U tL tD W hAff hW tQ
    by_contra hne
    have hItop : Ideal.span ({locP1 D q tL hW tQ, locP2 D q tD hW tQ} : Set Γ(T, W)) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_pair] at htop
      rcases htop with ⟨c₁, c₂, hc⟩
      exact hne ⟨c₁, c₂, hc⟩
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hItop
    have hp1 : locP1 D q tL hW tQ ∈ 𝔪 := hle (Ideal.subset_span (Set.mem_insert _ _))
    have hp2 : locP2 D q tD hW tQ ∈ 𝔪 :=
      hle (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have : 𝔪.IsMaximal := h𝔪
    let K := Γ(T, W) ⧸ 𝔪
    let _ : Field K := Ideal.Quotient.field 𝔪
    let mkR : Γ(T, W) ⟶ CommRingCat.of K := CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)
    let S : Scheme.{u} := Spec (CommRingCat.of K)
    have hSubS : Subsingleton S := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    let g : S ⟶ T := Spec.map mkR ≫ hAff.fromSpec
    have hrange : ∀ z : S, g.base z ∈ W := fun z => ((Spec.map mkR ≫ hAff.isoSpec.inv).base z).2
    have hWg : (⊤ : S.Opens) ≤ g ⁻¹ᵁ W := fun z _ => hrange z
    have hWgU : (⊤ : S.Opens) ≤ (g ≫ f) ⁻¹ᵁ U := fun z _ => hW (hrange z)
    have hgapp : ∀ r : Γ(T, W),
        resRing hWg (g.app W r) = (Scheme.ΓSpecIso (CommRingCat.of K)).inv (mkR r) := fun r => by
      have heqop : (eqToHom (by rw [hAff.fromSpec_preimage_self])).op =
          (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ W ≤ ⊤)).op := Subsingleton.elim _ _
      have hf := ConcreteCategory.congr_hom hAff.fromSpec_app_self r
      rw [heqop] at hf
      have h1 : g.app W r = (Spec.map mkR).app (hAff.fromSpec ⁻¹ᵁ W)
          ((Spec Γ(T, W)).presheaf.map (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ W ≤ ⊤)).op
            ((Scheme.ΓSpecIso Γ(T, W)).inv r)) :=
        (ConcreteCategory.congr_hom (Scheme.Hom.comp_app (Spec.map mkR) hAff.fromSpec W) r).trans
          (congrArg ((Spec.map mkR).app _) hf)
      have h2 : (Spec.map mkR).app (hAff.fromSpec ⁻¹ᵁ W)
          ((Spec Γ(T, W)).presheaf.map (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ W ≤ ⊤)).op
            ((Scheme.ΓSpecIso Γ(T, W)).inv r)) =
          resRing (fun _ _ => trivial :
            (Spec.map mkR) ⁻¹ᵁ hAff.fromSpec ⁻¹ᵁ W ≤ (Spec.map mkR) ⁻¹ᵁ ⊤)
            ((Spec.map mkR).app ⊤ ((Scheme.ΓSpecIso Γ(T, W)).inv r)) :=
        ConcreteCategory.congr_hom
          ((Spec.map mkR).naturality (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ W ≤ ⊤)).op) _
      have hWg' : (⊤ : S.Opens) ≤ (Spec.map mkR) ⁻¹ᵁ hAff.fromSpec ⁻¹ᵁ W := hWg
      change resRing hWg' (g.app W r) = _
      rw [h1, h2]
      exact (resRing_comp hWg'
        (show (Spec.map mkR) ⁻¹ᵁ hAff.fromSpec ⁻¹ᵁ W ≤ (Spec.map mkR) ⁻¹ᵁ ⊤ from
          fun _ _ => trivial)
        ((Spec.map mkR).app ⊤ ((Scheme.ΓSpecIso Γ(T, W)).inv r))).symm.trans
        ((resRing_id (⊤ : S.Opens) ((Spec.map mkR).appTop ((Scheme.ΓSpecIso Γ(T, W)).inv r))).trans
          (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality mkR).symm r))
    have hqK_epi : Epi (pullbackQuotHom q g rfl) := epi_pullbackQuotHom q g rfl
    let QK := (Scheme.Modules.pullback g).obj Q
    let tK : LocalTriv QK ⊤ := (tQ.pullback g).1.res hWg
    rcases locP_pullback D q g rfl tL tD hW tQ with ⟨hl1, hl2⟩
    have h01 : locP1 D (pullbackQuotHom q g rfl) tL hWgU tK = 0 := by
      have hr := locP1_res D (pullbackQuotHom q g rfl) le_rfl tL hWg (fun _ hx => hW hx) hWgU
        (tQ.pullback g).1
      simp only [LocalTriv.res_refl] at hr
      refine hr.trans ?_
      rw [hl1, hgapp,
        show mkR (locP1 D q tL hW tQ) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp1, map_zero]
    have h02 : locP2 D (pullbackQuotHom q g rfl) tD hWgU tK = 0 := by
      have hr := locP2_res D (pullbackQuotHom q g rfl) le_rfl tD hWg (fun _ hx => hW hx) hWgU
        (tQ.pullback g).1
      simp only [LocalTriv.res_refl] at hr
      refine hr.trans ?_
      rw [hl2, hgapp,
        show mkR (locP2 D q tD hW tQ) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp2, map_zero]
    have zeroOnPt {M : X.Modules} (a : M ⟶ (Scheme.Modules.pushforward (g ≫ f)).obj QK)
        (tM : LocalTriv M U) (h0 : tK.coord le_rfl (resMod QK hWgU (pushApp a U tM.gen)) = 0) :
        a = 0 := by
      ext V m
      change pushApp a V m = 0
      by_cases hneV : ((g ≫ f) ⁻¹ᵁ V : Set S).Nonempty
      · rcases hneV with ⟨z₀, hz₀⟩
        have hVt : (g ≫ f) ⁻¹ᵁ V = ⊤ :=
          top_le_iff.mp fun z _ => by rwa [Subsingleton.elim z z₀]
        have hVU : (g ≫ f) ⁻¹ᵁ (V ⊓ U) = ⊤ :=
          top_le_iff.mp fun z _ => ⟨by rwa [Subsingleton.elim z z₀], hW (hrange z)⟩
        have hgen0 : resMod QK hWgU (pushApp a U tM.gen) = 0 := by
          rw [← tK.smul_coord_self (resMod QK hWgU (pushApp a U tM.gen)), h0, zero_smul]
        have h2 : pushApp a (V ⊓ U) (resMod M inf_le_left m) = 0 := by
          rw [← (tM.res (inf_le_right : V ⊓ U ≤ U)).smul_coord_self (resMod M inf_le_left m),
            pushApp_smul]
          change _ • pushApp a (V ⊓ U) (resMod M inf_le_right tM.gen) = 0
          rw [pushApp_res a inf_le_right,
            ← resMod_comp QK (le_top : (g ≫ f) ⁻¹ᵁ (V ⊓ U) ≤ ⊤) hWgU, hgen0,
            resMod_zero, smul_zero]
        have h1 : resMod QK (fun _ hx => hx.1 : (g ≫ f) ⁻¹ᵁ (V ⊓ U) ≤ (g ≫ f) ⁻¹ᵁ V)
            (pushApp a V m) = 0 := by
          rw [← pushApp_res a inf_le_left, h2]
        have heq : (g ≫ f) ⁻¹ᵁ V ≤ (g ≫ f) ⁻¹ᵁ (V ⊓ U) := by rw [hVU]; exact le_top
        rw [← resMod_id QK _ (pushApp a V m),
          ← resMod_comp QK heq (fun _ hx => hx.1), h1, resMod_zero]
      · refine module_section_ext QK (fun _ : PEmpty.{u + 1} => ⊥) ((g ≫ f) ⁻¹ᵁ V)
          (fun z hz => (hneV ⟨z, hz⟩).elim) fun e => e.elim
    have hqK0 : pullbackQuotHom q g rfl = 0 :=
      koszulQuot_ext D (zeroOnPt _ tL h01) (zeroOnPt _ tD h02)
    have hid0 : 𝟙 QK = 0 :=
      (cancel_epi (pullbackQuotHom q g rfl)).mp (by rw [hqK0, zero_comp, zero_comp])
    have hgen0 : tK.gen = 0 :=
      ConcreteCategory.congr_hom (congrArg (fun k : QK ⟶ QK => k.app ⊤) hid0) tK.gen
    have h10 : (1 : Γ(S, ⊤)) = 0 := by
      have hc := tK.coord_gen_self; rw [hgen0, LinearMap.map_zero] at hc; exact hc.symm
    exact one_ne_zero (α := K) (by
      have hk := congrArg (Scheme.ΓSpecIso (CommRingCat.of K)).hom h10
      rwa [map_one, map_zero] at hk)
  · intro hspan
    have hcov : ∀ t : T, ∃ (U : X.Opens) (_ : Nonempty (LocalTriv L U))
        (_ : Nonempty (LocalTriv D.lineBundle U)) (W : T.Opens),
        t ∈ W ∧ IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ U ∧ Nonempty (LocalTriv Q W) := fun t => by
      rcases (isLineBundle_iff_localTriv L).mp hL (f.base t) with ⟨U₁, h1, ⟨tL⟩⟩
      rcases (isLineBundle_iff_localTriv D.lineBundle).mp D.isLineBundle (f.base t) with
        ⟨U₂, h2, ⟨tD⟩⟩
      rcases (isLineBundle_iff_localTriv Q).mp hQ t with ⟨V, htV, ⟨tQ⟩⟩
      obtain ⟨W, hAff, htW, hle⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
        (show t ∈ V ⊓ f ⁻¹ᵁ (U₁ ⊓ U₂) from ⟨htV, h1, h2⟩)
      exact ⟨U₁ ⊓ U₂, ⟨tL.res inf_le_left⟩, ⟨tD.res inf_le_right⟩, W, htW, hAff,
        hle.trans inf_le_right, ⟨tQ.res (hle.trans inf_le_left)⟩⟩
    choose U htL htD W htW hAff hWU htQ using hcov
    refine epi_of_local_cancel q W
      (fun t _ => Opens.mem_iSup.mpr ⟨t, htW t⟩) fun t Z α β hαβ W' hW' n => ?_
    let tL := (htL t).some
    let tD := (htD t).some
    let tQ := (htQ t).some
    obtain ⟨c₁, c₂, hc⟩ := hspan (U t) tL tD (W t) (hAff t) (hWU t) tQ
    rcases quotAdj_comp D q α with ⟨ha1, ha2⟩
    rcases quotAdj_comp D q β with ⟨hb1, hb2⟩
    have eqOn {M : X.Modules}
        (qa : M ⟶ (Scheme.Modules.pushforward f).obj Q)
        (hα : qa ≫ (Scheme.Modules.pushforward f).map α =
          qa ≫ (Scheme.Modules.pushforward f).map β) (m : Γ(M, U t)) :
        α.app (W t) (resMod Q (hWU t) (pushApp qa (U t) m)) =
          β.app (W t) (resMod Q (hWU t) (pushApp qa (U t) m)) := by
      rw [hom_res α (hWU t), hom_res β (hWU t)]
      exact congrArg (resMod Z (hWU t)) (ConcreteCategory.congr_hom
        (congrArg (fun k : M ⟶ (Scheme.Modules.pushforward f).obj Z => k.app (U t)) hα) m)
    have he1 := eqOn (quotAdj1 D q) (by rw [← ha1, ← hb1, hαβ]) tL.gen
    have he2 := eqOn (quotAdj2 D q) (by rw [← ha2, ← hb2, hαβ]) tD.gen
    have hgen_eq : tQ.gen =
        c₁ • resMod Q (hWU t) (pushApp (quotAdj1 D q) (U t) tL.gen) +
        c₂ • resMod Q (hWU t) (pushApp (quotAdj2 D q) (U t) tD.gen) := by
      rw [← tQ.smul_coord_self (resMod Q (hWU t) (pushApp (quotAdj1 D q) (U t) tL.gen)),
        ← tQ.smul_coord_self (resMod Q (hWU t) (pushApp (quotAdj2 D q) (U t) tD.gen)),
        smul_smul, smul_smul, ← add_smul]
      dsimp only [locP1, locP2] at hc
      rw [hc, one_smul]
    have hgen_αβ : α.app (W t) tQ.gen = β.app (W t) tQ.gen := by
      rw [hgen_eq, map_add, map_add, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
        Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, he1, he2]
    rw [← tQ.smul_coord hW' n, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      hom_res α hW', hom_res β hW', hgen_αβ]

/-! ### Canonical divisor-restriction twist of Koszul line-bundle quotients -/

/-- Pullback of `pullbackQuotHom` along `𝟙 Y` and along `g₁ ≫ g₂`, up to canonical isomorphism. -/
private lemma pullbackQuotHom_id_iso {X Y : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) {s : L.sections}
    {π : Y ⟶ X} {O1 : Y.Modules} (hO : IsLineBundle O1)
    (q : (Scheme.Modules.pullback π).obj (koszulCoker D L s) ⟶ O1) :
    ∃ α : (Scheme.Modules.pullback (𝟙 Y)).obj O1 ≅ O1,
      pullbackQuotHom q (𝟙 Y) (Category.id_comp π) ≫ α.hom = q := by
  refine ⟨(Scheme.Modules.pullbackId Y).app O1, ?_⟩
  let α := (Scheme.Modules.pullbackId Y).app O1
  have hunit : ∀ (W : Y.Opens) (m : Γ(O1, W)),
      α.hom.app W (pbUnitApp (𝟙 Y) O1 W m) =
        m := fun W m => by
    have hconj := Scheme.Modules.conjugateEquiv_pullbackId_hom Y
    have hu := unit_conjugateEquiv Adjunction.id
      (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 Y)) (Scheme.Modules.pullbackId Y).hom O1
    rw [hconj] at hu
    exact (ConcreteCategory.congr_hom (congrArg (fun k : O1 ⟶ O1 => k.app W) hu) m).symm
  refine koszulQuot_eq_of_locP D hL hO (fun U tL tD W hW tO => ?_) (fun U tL tD W hW tO => ?_)
  · let τ1 : LocalTriv O1 W := (tO.pullback (𝟙 Y)).1.ofIso α
    have htEq : (τ1.transUnit tO).val = 1 := by
      change tO.coord le_rfl (α.hom.app W (tO.pullback (𝟙 Y)).1.gen) = 1
      rw [(tO.pullback (𝟙 Y)).2, hunit, tO.coord_gen_self]
    rw [locP1_change D (pullbackQuotHom q (𝟙 Y) (Category.id_comp π) ≫ α.hom)
          tL tL hW τ1 tO,
      htEq, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul]
    exact ((locP_ofIso D _ α tL tD hW (tO.pullback (𝟙 Y)).1).1).trans
      (((locP_pullback D q (𝟙 Y) (Category.id_comp π) tL tD hW tO).1).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.id_app W) _))
  · let τ1 : LocalTriv O1 W := (tO.pullback (𝟙 Y)).1.ofIso α
    have htEq : (τ1.transUnit tO).val = 1 := by
      change tO.coord le_rfl (α.hom.app W (tO.pullback (𝟙 Y)).1.gen) = 1
      rw [(tO.pullback (𝟙 Y)).2, hunit, tO.coord_gen_self]
    rw [locP2_change D (pullbackQuotHom q (𝟙 Y) (Category.id_comp π) ≫ α.hom)
          tD tD hW τ1 tO,
      htEq, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul]
    exact ((locP_ofIso D _ α tL tD hW (tO.pullback (𝟙 Y)).1).2).trans
      (((locP_pullback D q (𝟙 Y) (Category.id_comp π) tL tD hW tO).2).trans
        (ConcreteCategory.congr_hom (Scheme.Hom.id_app W) _))

private lemma pullbackQuotHom_comp_iso {X Y₁ Y₂ Y₃ : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (_ : IsLineBundle L) {s : L.sections}
    {π₃ : Y₃ ⟶ X} {O3 : Y₃.Modules} (_ : IsLineBundle O3)
    (q : (Scheme.Modules.pullback π₃).obj (koszulCoker D L s) ⟶ O3)
    {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X} (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃)
    (h₂ : g₂ ≫ π₃ = f₂) (h₁ : g₁ ≫ f₂ = f₁) :
    ∃ α : (Scheme.Modules.pullback (g₁ ≫ g₂)).obj O3 ≅
        (Scheme.Modules.pullback g₁).obj ((Scheme.Modules.pullback g₂).obj O3),
      pullbackQuotHom q (g₁ ≫ g₂) (by rw [Category.assoc, h₂, h₁]) ≫ α.hom =
        pullbackQuotHom (pullbackQuotHom q g₂ h₂) g₁ h₁ := by
  subst h₂; subst h₁
  refine ⟨(Scheme.Modules.pullbackComp g₁ g₂).symm.app O3, ?_⟩
  let E := koszulCoker D L s
  dsimp [pullbackQuotHom]
  have hnat := (Scheme.Modules.pullbackComp g₁ g₂).inv.naturality q
  dsimp at hnat
  simp only [Functor.map_comp, Category.assoc]
  rw [hnat]
  have hcg2 : (Scheme.Modules.pullbackCongr (rfl : g₂ ≫ π₃ = g₂ ≫ π₃)).hom.app E = 𝟙 _ := rfl
  have hcg1 : (Scheme.Modules.pullbackCongr (rfl : g₁ ≫ g₂ ≫ π₃ = g₁ ≫ g₂ ≫ π₃)).hom.app E =
      𝟙 _ := rfl
  rw [hcg2, hcg1, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  have hassoc := congrArg (fun η => η.app E) (Scheme.Modules.pseudofunctor_associativity g₁ g₂ π₃)
  dsimp at hassoc
  rw [Category.id_comp] at hassoc
  have hassoc' : (Scheme.Modules.pullbackComp g₁ (g₂ ≫ π₃)).inv.app E ≫
      (Scheme.Modules.pullback g₁).map ((Scheme.Modules.pullbackComp g₂ π₃).inv.app E) =
      (Scheme.Modules.pullbackCongr (Category.assoc g₁ g₂ π₃).symm).hom.app E ≫
        (Scheme.Modules.pullbackComp (g₁ ≫ g₂) π₃).inv.app E ≫
        (Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback π₃).obj E) := by
    have h1 := hassoc =≫ (Scheme.Modules.pullbackComp (g₁ ≫ g₂) π₃).inv.app E
    simp only [Category.assoc, Iso.hom_inv_id_app] at h1
    have h2 := h1 =≫
      (Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback π₃).obj E)
    have hidE : (𝟙 ((Scheme.Modules.pullback π₃ ⋙ Scheme.Modules.pullback (g₁ ≫ g₂)).obj E) ≫
        (Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback π₃).obj E)) =
        (Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback π₃).obj E) :=
      Category.id_comp _
    simp only [Category.assoc] at h2
    have hkill : (Scheme.Modules.pullbackComp g₁ g₂).hom.app ((Scheme.Modules.pullback π₃).obj E) ≫
        (𝟙 ((Scheme.Modules.pullback π₃ ⋙ Scheme.Modules.pullback (g₁ ≫ g₂)).obj E) ≫
          (Scheme.Modules.pullbackComp g₁ g₂).inv.app ((Scheme.Modules.pullback π₃).obj E)) =
        𝟙 _ := by rw [hidE]; exact Iso.hom_inv_id_app _ _
    have h3 := h2
    simp only [hkill] at h3
    exact (congrArg ((Scheme.Modules.pullbackComp g₁ (g₂ ≫ π₃)).inv.app E ≫ ·)
      (Category.comp_id _).symm).trans h3
  rw [← Category.assoc ((Scheme.Modules.pullbackComp (g₁ ≫ g₂) π₃).inv.app E),
    ← Category.assoc ((Scheme.Modules.pullbackCongr _).hom.app E), ← hassoc', Category.assoc]

/-- Witness that `(Q', q')` is the canonical `φ`-twist of `(Q, q)` over `f : T ⟶ X`. -/
private structure TwistWitness {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (s : L.sections) (s' : L'.sections)
    (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    (f : T ⟶ X) (Q : T.Modules)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    (Q' : T.Modules)
    (q' : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q') where
  ι : Type u
  U : ι → X.Opens
  affU : ∀ i, IsAffineOpen (U i)
  W : ι → T.Opens
  cov : ⊤ ≤ ⨆ i, W i
  hW : ∀ i, W i ≤ f ⁻¹ᵁ U i
  tL : ∀ i, LocalTriv L (U i)
  tL' : ∀ i, LocalTriv L' (U i)
  tD : ∀ i, LocalTriv D.lineBundle (U i)
  tQ : ∀ i, LocalTriv Q (W i)
  tQ' : ∀ i, LocalTriv Q' (W i)
  cocycle : ∀ i j,
    (((tQ' i).res (inf_le_left : W i ⊓ W j ≤ W i)).transUnit ((tQ' j).res inf_le_right)).val =
    (((tQ i).res (inf_le_left : W i ⊓ W j ≤ W i)).transUnit ((tQ j).res inf_le_right)).val *
      pullRing f (le_inf (inf_le_left.trans (hW i)) (inf_le_right.trans (hW j)))
        ((((tL j).res (inf_le_right : U i ⊓ U j ≤ U j)).transUnit ((tL i).res inf_le_left)).val *
         (((tL' i).res (inf_le_left : U i ⊓ U j ≤ U i)).transUnit ((tL' j).res inf_le_right)).val)
  p1_eq : ∀ i, locP1 D q' (tL' i) (hW i) (tQ' i) = locP1 D q (tL i) (hW i) (tQ i)
  p2_eq : ∀ (i : ι) (a b : Γ(X, U i)),
    D.ι.app (U i) a = (phiUnit D φ (tL i) (tL' i)).val →
    secCoord (tL' i) s' = a * secCoord (tL i) s + b * homCoord (tD i) D.canonicalHom →
    locP2 D q' (tD i) (hW i) (tQ' i) =
      pullRing f (hW i) a * locP2 D q (tD i) (hW i) (tQ i) -
        pullRing f (hW i) b * locP1 D q (tL i) (hW i) (tQ i)

private noncomputable def TwistWitness.refine {X T : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L L' : X.Modules} {s : L.sections} {s' : L'.sections}
    {φ : restrictToDivisor D L ≅ restrictToDivisor D L'}
    {f : T ⟶ X} {Q : T.Modules} {q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q}
    {Q' : T.Modules} {q' : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q'}
    (B : TwistWitness D s s' φ f Q q Q' q')
    {κ : Type u} (idx : κ → B.ι) (U' : κ → X.Opens) (hU' : ∀ k, U' k ≤ B.U (idx k))
    (W' : κ → T.Opens) (hW' : ∀ k, W' k ≤ B.W (idx k))
    (hW'U' : ∀ k, W' k ≤ f ⁻¹ᵁ U' k) (hcov : ⊤ ≤ ⨆ k, W' k)
    (hAff : ∀ k, IsAffineOpen (U' k))
    (hφ : restrictSection D s ≫ φ.hom = restrictSection D s') :
    TwistWitness D s s' φ f Q q Q' q' where
  ι := κ
  U := U'
  affU := hAff
  W := W'
  cov := hcov
  hW := hW'U'
  tL k := (B.tL (idx k)).res (hU' k)
  tL' k := (B.tL' (idx k)).res (hU' k)
  tD k := (B.tD (idx k)).res (hU' k)
  tQ k := (B.tQ (idx k)).res (hW' k)
  tQ' k := (B.tQ' (idx k)).res (hW' k)
  cocycle k₁ k₂ := by
    have hWW : W' k₁ ⊓ W' k₂ ≤ B.W (idx k₁) ⊓ B.W (idx k₂) := inf_le_inf (hW' k₁) (hW' k₂)
    have hUU : U' k₁ ⊓ U' k₂ ≤ B.U (idx k₁) ⊓ B.U (idx k₂) := inf_le_inf (hU' k₁) (hU' k₂)
    have hc := congrArg (resRing hWW) (B.cocycle (idx k₁) (idx k₂))
    simp only [map_mul, ← pullRing_res f hUU hWW
      (le_inf (inf_le_left.trans (B.hW _)) (inf_le_right.trans (B.hW _)))
      (le_inf (inf_le_left.trans (hW'U' k₁)) (inf_le_right.trans (hW'U' k₂))),
      ← LocalTriv.transUnit_res, LocalTriv.res_res] at hc ⊢
    exact hc
  p1_eq k := by
    rw [locP1_res D q' (hU' k) _ (hW' k) (B.hW _) (hW'U' k),
      locP1_res D q (hU' k) _ (hW' k) (B.hW _) (hW'U' k), B.p1_eq]
  p2_eq k a b ha hb := by
    let i := idx k
    obtain ⟨a₀, -, -, b₀, ha₀, -, hb₀⟩ :=
      phiUnit_lifts D s s' φ hφ (B.affU i) (B.tL i) (B.tL' i) (B.tD i)
    have ha₀' : D.ι.app (U' k) (resRing (hU' k) a₀) =
        (phiUnit D φ ((B.tL i).res (hU' k)) ((B.tL' i).res (hU' k))).val := by
      have hn := ConcreteCategory.congr_hom (D.ι.naturality (homOfLE (hU' k)).op) a₀
      change D.ι.app (U' k) (resRing (hU' k) a₀) = resRing _ (D.ι.app (B.U i) a₀) at hn
      rw [hn, ha₀, phiUnit_res]
    have hb₀' : secCoord ((B.tL' i).res (hU' k)) s' =
        resRing (hU' k) a₀ * secCoord ((B.tL i).res (hU' k)) s +
          resRing (hU' k) b₀ * homCoord ((B.tD i).res (hU' k)) D.canonicalHom := by
      simp only [secCoord_res, homCoord_res, ← map_mul, ← map_add, hb₀]
    obtain ⟨c, rfl, rfl⟩ := phiUnit_lift_unique D s s' φ
      ((B.tL i).res (hU' k)) ((B.tL' i).res (hU' k)) ((B.tD i).res (hU' k)) ha₀' hb₀' ha hb
    have hrel := locP_rel D q ((B.tL i).res (hU' k)) ((B.tD i).res (hU' k))
      (hW'U' k) ((B.tQ i).res (hW' k))
    rw [locP2_res D q' (hU' k) _ (hW' k) (B.hW i) (hW'U' k), B.p2_eq i a₀ b₀ ha₀ hb₀]
    simp only [map_sub, map_add, map_mul,
      pullRing_res f (hU' k) (hW' k) (B.hW i) (hW'U' k),
      ← locP2_res D q (hU' k) _ (hW' k) (B.hW i) (hW'U' k),
      ← locP1_res D q (hU' k) _ (hW' k) (B.hW i) (hW'U' k)]
    linear_combination -pullRing f (hW'U' k) c * hrel

/-- Replace the local frames `(tL, tL', tD, tQ)` of a `TwistWitness` (on the same opens `U, W`)
while rescaling `tQ'` accordingly, so any two witnesses on the same cover share identical frames. -/
private noncomputable def TwistWitness.regauge {X T : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L L' : X.Modules} {s : L.sections} {s' : L'.sections}
    {φ : restrictToDivisor D L ≅ restrictToDivisor D L'}
    {f : T ⟶ X} {Q : T.Modules} {q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q}
    {Q' : T.Modules} {q' : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q'}
    (B : TwistWitness D s s' φ f Q q Q' q')
    (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
    (nL : ∀ i, LocalTriv L (B.U i)) (nL' : ∀ i, LocalTriv L' (B.U i))
    (nD : ∀ i, LocalTriv D.lineBundle (B.U i)) (nQ : ∀ i, LocalTriv Q (B.W i)) :
    TwistWitness D s s' φ f Q q Q' q' := by
  let gUnit (i : B.ι) : (Γ(T, B.W i))ˣ :=
    (nQ i).transUnit (B.tQ i) *
      Units.map (pullRing f (B.hW i)).toMonoidHom
        ((B.tL i).transUnit (nL i) * (nL' i).transUnit (B.tL' i))
  let nQ' (i : B.ι) : LocalTriv Q' (B.W i) := (B.tQ' i).scale (gUnit i)
  have htr : ∀ i, (((B.tQ' i).transUnit (nQ' i)).val) = ((gUnit i).inv) := fun i => by
    change resRing le_rfl (gUnit i).inv * (B.tQ' i).coord le_rfl (B.tQ' i).gen = (gUnit i).inv
    rw [(B.tQ' i).coord_gen_self, mul_one, resRing_id]
  have hgInv : ∀ i, (gUnit i).inv =
      ((B.tQ i).transUnit (nQ i)).val *
        pullRing f (B.hW i)
          (((nL i).transUnit (B.tL i)).val * ((B.tL' i).transUnit (nL' i)).val) := fun i => by
    apply (gUnit i).mul_right_inj.mp
    rw [(gUnit i).val_inv]; symm
    change (((nQ i).transUnit (B.tQ i)).val *
        pullRing f (B.hW i)
          (((B.tL i).transUnit (nL i)).val * ((nL' i).transUnit (B.tL' i)).val)) * _ = 1
    have hQ1 : ((nQ i).transUnit (B.tQ i)).val * ((B.tQ i).transUnit (nQ i)).val = 1 :=
      ((nQ i).transUnit (B.tQ i)).val_inv
    have hL1 : ((B.tL i).transUnit (nL i)).val * ((nL i).transUnit (B.tL i)).val = 1 :=
      ((B.tL i).transUnit (nL i)).val_inv
    have hL'1 : ((nL' i).transUnit (B.tL' i)).val * ((B.tL' i).transUnit (nL' i)).val = 1 :=
      ((nL' i).transUnit (B.tL' i)).val_inv
    calc _ = (((nQ i).transUnit (B.tQ i)).val * ((B.tQ i).transUnit (nQ i)).val) *
        pullRing f (B.hW i)
          ((((B.tL i).transUnit (nL i)).val * ((nL i).transUnit (B.tL i)).val) *
           (((nL' i).transUnit (B.tL' i)).val * ((B.tL' i).transUnit (nL' i)).val)) := by
          simp only [map_mul]; ring
      _ = 1 := by rw [hQ1, hL1, hL'1, mul_one, map_one, mul_one]
  refine
    { ι := B.ι, U := B.U, affU := B.affU, W := B.W, cov := B.cov, hW := B.hW
      tL := nL, tL' := nL', tD := nD, tQ := nQ, tQ' := nQ'
      cocycle := fun i j => by
        have h1 := LocalTriv.transUnit_trans ((nQ' i).res (inf_le_left : B.W i ⊓ B.W j ≤ B.W i))
          ((B.tQ' i).res inf_le_left) ((nQ' j).res inf_le_right)
        have h2 := LocalTriv.transUnit_trans ((B.tQ' i).res (inf_le_left : B.W i ⊓ B.W j ≤ B.W i))
          ((B.tQ' j).res inf_le_right) ((nQ' j).res inf_le_right)
        have hgi : (((nQ' i).res (inf_le_left : B.W i ⊓ B.W j ≤ B.W i)).transUnit
            ((B.tQ' i).res inf_le_left)).val = resRing inf_le_left (gUnit i).val := by
          rw [LocalTriv.transUnit_res]
          change resRing inf_le_left ((B.tQ' i).coord le_rfl ((gUnit i).val • (B.tQ' i).gen)) = _
          rw [map_smul, (B.tQ' i).coord_gen_self, smul_eq_mul, mul_one]
        have hgj : (((B.tQ' j).res (inf_le_right : B.W i ⊓ B.W j ≤ B.W j)).transUnit
            ((nQ' j).res inf_le_right)).val = resRing inf_le_right (gUnit j).inv := by
          rw [LocalTriv.transUnit_res, htr j]
        rw [h1, h2, hgi, hgj, B.cocycle i j, hgInv j]
        change (resRing inf_le_right _ * _) *
          resRing inf_le_left (((nQ i).transUnit (B.tQ i)).val *
            pullRing f (B.hW i)
              (((B.tL i).transUnit (nL i)).val * ((nL' i).transUnit (B.tL' i)).val)) = _
        have hQtr : resRing (inf_le_right : B.W i ⊓ B.W j ≤ B.W j)
              (((B.tQ j).transUnit (nQ j)).val) *
            (((B.tQ i).res inf_le_left).transUnit ((B.tQ j).res inf_le_right)).val *
            resRing inf_le_left (((nQ i).transUnit (B.tQ i)).val) =
            (((nQ i).res inf_le_left).transUnit ((nQ j).res inf_le_right)).val := by
          rw [← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res,
            LocalTriv.transUnit_trans ((nQ i).res inf_le_left) ((B.tQ i).res inf_le_left)
              ((nQ j).res inf_le_right),
            LocalTriv.transUnit_trans ((B.tQ i).res inf_le_left) ((B.tQ j).res inf_le_right)
              ((nQ j).res inf_le_right)]
        have hLtr : resRing (inf_le_left : B.U i ⊓ B.U j ≤ B.U i)
              (((B.tL i).transUnit (nL i)).val) *
            (((B.tL j).res inf_le_right).transUnit ((B.tL i).res inf_le_left)).val *
            resRing inf_le_right (((nL j).transUnit (B.tL j)).val) =
            (((nL j).res inf_le_right).transUnit ((nL i).res inf_le_left)).val := by
          rw [← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res,
            LocalTriv.transUnit_trans ((nL j).res inf_le_right) ((B.tL j).res inf_le_right)
              ((nL i).res inf_le_left),
            LocalTriv.transUnit_trans ((B.tL j).res inf_le_right) ((B.tL i).res inf_le_left)
              ((nL i).res inf_le_left)]
        have hL'tr : resRing (inf_le_right : B.U i ⊓ B.U j ≤ B.U j)
              (((B.tL' j).transUnit (nL' j)).val) *
            (((B.tL' i).res inf_le_left).transUnit ((B.tL' j).res inf_le_right)).val *
            resRing inf_le_left (((nL' i).transUnit (B.tL' i)).val) =
            (((nL' i).res inf_le_left).transUnit ((nL' j).res inf_le_right)).val := by
          rw [← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res,
            LocalTriv.transUnit_trans ((nL' i).res inf_le_left) ((B.tL' i).res inf_le_left)
              ((nL' j).res inf_le_right),
            LocalTriv.transUnit_trans ((B.tL' i).res inf_le_left) ((B.tL' j).res inf_le_right)
              ((nL' j).res inf_le_right)]
        let hWij : B.W i ⊓ B.W j ≤ f ⁻¹ᵁ (B.U i ⊓ B.U j) :=
          le_inf (inf_le_left.trans (B.hW i)) (inf_le_right.trans (B.hW j))
        simp only [map_mul,
          ← pullRing_res f (inf_le_left : B.U i ⊓ B.U j ≤ B.U i)
            (inf_le_left : B.W i ⊓ B.W j ≤ B.W i) (B.hW i) hWij,
          ← pullRing_res f (inf_le_right : B.U i ⊓ B.U j ≤ B.U j)
            (inf_le_right : B.W i ⊓ B.W j ≤ B.W j) (B.hW j) hWij]
        rw [← hQtr, ← hLtr, ← hL'tr]; simp only [map_mul]; ring
      p1_eq := fun i => by
        rw [locP1_change D q' (B.tL' i) (nL' i) (B.hW i) (B.tQ' i) (nQ' i),
          locP1_change D q (B.tL i) (nL i) (B.hW i) (B.tQ i) (nQ i),
          B.p1_eq i, htr i, hgInv i]
        have h1 : ((B.tL' i).transUnit (nL' i)).val * ((nL' i).transUnit (B.tL' i)).val = 1 :=
          ((B.tL' i).transUnit (nL' i)).val_inv
        calc _ = ((B.tQ i).transUnit (nQ i)).val *
            pullRing f (B.hW i) ((nL i).transUnit (B.tL i)).val *
            pullRing f (B.hW i)
              (((B.tL' i).transUnit (nL' i)).val * ((nL' i).transUnit (B.tL' i)).val) *
            locP1 D q (B.tL i) (B.hW i) (B.tQ i) := by simp only [map_mul]; ring
          _ = _ := by rw [h1, map_one, mul_one]
      p2_eq := fun i a b ha hb => by
        obtain ⟨a₀, -, -, b₀, ha₀, -, hb₀⟩ :=
          phiUnit_lifts D s s' φ hφ (B.affU i) (B.tL i) (B.tL' i) (B.tD i)
        let uL := ((nL i).transUnit (B.tL i)).val
        let uL' := ((B.tL' i).transUnit (nL' i)).val
        let uD := ((nD i).transUnit (B.tD i)).val
        let a₁ := uL' * a₀ * uL
        let b₁ := uL' * b₀ * uD
        have ha₁ : D.ι.app (B.U i) a₁ = (phiUnit D φ (nL i) (nL' i)).val := by
          simp only [a₁, uL, uL', map_mul, ha₀,
            phiUnit_change_triv D φ (B.tL i) (nL i) (B.tL' i) (nL' i)]
        have hb₁ : secCoord (nL' i) s' =
            a₁ * secCoord (nL i) s + b₁ * homCoord (nD i) D.canonicalHom := by
          have hs : secCoord (B.tL i) s = uL * secCoord (nL i) s :=
            secCoord_change (nL i) (B.tL i) s
          have hs' : secCoord (nL' i) s' = uL' * secCoord (B.tL' i) s' :=
            secCoord_change (B.tL' i) (nL' i) s'
          have hfD : homCoord (B.tD i) D.canonicalHom = uD * homCoord (nD i) D.canonicalHom :=
            homCoord_change (nD i) (B.tD i) D.canonicalHom
          rw [hs', hb₀, hs, hfD]; dsimp [a₁, b₁]; ring
        obtain ⟨c, rfl, rfl⟩ :=
          phiUnit_lift_unique D s s' φ (nL i) (nL' i) (nD i) ha₁ hb₁ ha hb
        have hrel := locP_rel D q (nL i) (nD i) (B.hW i) (nQ i)
        have hstep : locP2 D q' (nD i) (B.hW i) (nQ' i) =
            pullRing f (B.hW i) a₁ * locP2 D q (nD i) (B.hW i) (nQ i) -
              pullRing f (B.hW i) b₁ * locP1 D q (nL i) (B.hW i) (nQ i) := by
          rw [locP2_change D q' (B.tD i) (nD i) (B.hW i) (B.tQ' i) (nQ' i),
            B.p2_eq i a₀ b₀ ha₀ hb₀, htr i, hgInv i,
            locP2_change D q (B.tD i) (nD i) (B.hW i) (B.tQ i) (nQ i),
            locP1_change D q (B.tL i) (nL i) (B.hW i) (B.tQ i) (nQ i)]
          dsimp [a₁, b₁, uL, uL', uD]; simp only [map_mul]; ring
        rw [hstep]; simp only [map_add, map_sub, map_mul]
        linear_combination -pullRing f (B.hW i) c * hrel }

private def IsTwist {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (s : L.sections) (s' : L'.sections)
    (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    (f : T ⟶ X) (Q : T.Modules)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q)
    (Q' : T.Modules)
    (q' : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q') : Prop :=
  Nonempty (TwistWitness D s s' φ f Q q Q' q')

private lemma isTwist_ofIso {X T : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L L' : X.Modules} {s : L.sections} {s' : L'.sections}
    {φ : restrictToDivisor D L ≅ restrictToDivisor D L'}
    {f : T ⟶ X} {Q₁ Q₂ : T.Modules}
    {q₁ : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q₁}
    {Q'₁ Q'₂ : T.Modules}
    {q'₁ : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q'₁}
    (hB : IsTwist D s s' φ f Q₁ q₁ Q'₁ q'₁) (α : Q₁ ≅ Q₂) (α' : Q'₁ ≅ Q'₂) :
    IsTwist D s s' φ f Q₂ (q₁ ≫ α.hom) Q'₂ (q'₁ ≫ α'.hom) := by
  rcases hB with ⟨B⟩
  have trEq {M N : T.Modules} (e : M ≅ N) {V₁ V₂ : T.Opens}
      (t₁ : LocalTriv M V₁) (t₂ : LocalTriv M V₂) :
      (((t₁.ofIso e).res (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).transUnit
        ((t₂.ofIso e).res inf_le_right)).val =
      ((t₁.res (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).transUnit (t₂.res inf_le_right)).val := by
    change t₂.coord inf_le_right (e.inv.app _ (resMod N inf_le_left (e.hom.app V₁ t₁.gen))) = _
    rw [← hom_res e.hom inf_le_left]
    have h := ConcreteCategory.congr_hom
      (congrArg (fun k : M ⟶ M => k.app (V₁ ⊓ V₂)) e.hom_inv_id) (resMod M inf_le_left t₁.gen)
    exact congrArg (t₂.coord inf_le_right) h
  exact ⟨{
    ι := B.ι, U := B.U, affU := B.affU, W := B.W, cov := B.cov, hW := B.hW
    tL := B.tL, tL' := B.tL', tD := B.tD
    tQ := fun i => (B.tQ i).ofIso α
    tQ' := fun i => (B.tQ' i).ofIso α'
    cocycle := fun i j => by rw [trEq α', trEq α]; exact B.cocycle i j
    p1_eq := fun i => by
      rw [(locP_ofIso D q'₁ α' (B.tL' i) (B.tD i) (B.hW i) (B.tQ' i)).1,
        (locP_ofIso D q₁ α (B.tL i) (B.tD i) (B.hW i) (B.tQ i)).1, B.p1_eq i]
    p2_eq := fun i a b ha hb => by
      rw [(locP_ofIso D q'₁ α' (B.tL' i) (B.tD i) (B.hW i) (B.tQ' i)).2,
        (locP_ofIso D q₁ α (B.tL i) (B.tD i) (B.hW i) (B.tQ i)).2,
        (locP_ofIso D q₁ α (B.tL i) (B.tD i) (B.hW i) (B.tQ i)).1, B.p2_eq i a b ha hb] }⟩

private lemma isTwist_refl {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    (f : T ⟶ X) (Q : T.Modules) (hQ : IsLineBundle Q)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) :
    IsTwist D s s (Iso.refl _) f Q q Q q := by
  have hcovX := exists_affine_triv3 hL hL D.isLineBundle
  choose UX hxU hAff htL _ htD using hcovX
  choose VQ htV htQ using (isLineBundle_iff_localTriv Q).mp hQ
  refine ⟨{
    ι := T
    U := fun t => UX (f.base t)
    affU := fun t => hAff (f.base t)
    W := fun t => VQ t ⊓ f ⁻¹ᵁ UX (f.base t)
    cov := fun t _ => Opens.mem_iSup.mpr ⟨t, htV t, hxU (f.base t)⟩
    hW := fun _ => inf_le_right
    tL := fun t => (htL (f.base t)).some
    tL' := fun t => (htL (f.base t)).some
    tD := fun t => (htD (f.base t)).some
    tQ := fun t => (htQ t).some.res inf_le_left
    tQ' := fun t => (htQ t).some.res inf_le_left
    cocycle := fun i j => by
      have h1 : ((((htL (f.base j)).some).res
            (inf_le_right : UX (f.base i) ⊓ UX (f.base j) ≤ _)).transUnit
          (((htL (f.base i)).some).res inf_le_left)).val *
        ((((htL (f.base i)).some).res inf_le_left).transUnit
          (((htL (f.base j)).some).res inf_le_right)).val = 1 :=
        ((((htL (f.base j)).some).res inf_le_right).transUnit
          (((htL (f.base i)).some).res inf_le_left)).val_inv
      rw [h1, map_one, mul_one]
    p1_eq := fun _ => rfl
    p2_eq := fun t a b ha hb => by
      let tL := (htL (f.base t)).some
      let tD := (htD (f.base t)).some
      let tQ := (htQ t).some.res (inf_le_left : VQ t ⊓ f ⁻¹ᵁ UX (f.base t) ≤ VQ t)
      have ha₀ : D.ι.app (UX (f.base t)) 1 = (phiUnit D (Iso.refl _) tL tL).val := by
        rw [map_one, phiUnit_refl]
      have hb₀ : secCoord tL s = 1 * secCoord tL s + 0 * homCoord tD D.canonicalHom := by ring
      obtain ⟨c, rfl, rfl⟩ := phiUnit_lift_unique D s s (Iso.refl _) tL tL tD ha₀ hb₀ ha hb
      have hrel := locP_rel D q tL tD inf_le_right tQ
      simp only [map_add, map_sub, map_one, map_zero, map_mul]
      linear_combination -pullRing f inf_le_right c * hrel }⟩

private lemma isTwist_pullback {X Y T : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L L' : X.Modules} {s : L.sections} {s' : L'.sections}
    {φ : restrictToDivisor D L ≅ restrictToDivisor D L'}
    {π : Y ⟶ X} {O1 : Y.Modules}
    {q : (Scheme.Modules.pullback π).obj (koszulCoker D L s) ⟶ O1}
    {O1' : Y.Modules}
    {q' : (Scheme.Modules.pullback π).obj (koszulCoker D L' s') ⟶ O1'}
    (hB : IsTwist D s s' φ π O1 q O1' q')
    {f : T ⟶ X} (g : T ⟶ Y) (h : g ≫ π = f) :
    IsTwist D s s' φ f ((Scheme.Modules.pullback g).obj O1) (pullbackQuotHom q g h)
      ((Scheme.Modules.pullback g).obj O1') (pullbackQuotHom q' g h) := by
  subst h
  rcases hB with ⟨B⟩
  have trPb {M : Y.Modules} {V₁ V₂ : Y.Opens} (t₁ : LocalTriv M V₁) (t₂ : LocalTriv M V₂) :
      ((((t₁.pullback g).1).res (inf_le_left : g ⁻¹ᵁ V₁ ⊓ g ⁻¹ᵁ V₂ ≤ _)).transUnit
        (((t₂.pullback g).1).res inf_le_right)).val =
      g.app (V₁ ⊓ V₂)
        (((t₁.res (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).transUnit (t₂.res inf_le_right)).val) := by
    let p₁ : LocalTriv ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ V₁ ⊓ g ⁻¹ᵁ V₂) :=
      ((t₁.res (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).pullback g).1
    let p₂ : LocalTriv ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ V₁ ⊓ g ⁻¹ᵁ V₂) :=
      ((t₂.res (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).pullback g).1
    have hg1 : ((t₁.pullback g).1.res (inf_le_left : g ⁻¹ᵁ V₁ ⊓ g ⁻¹ᵁ V₂ ≤ _)).gen = p₁.gen := by
      have hp : p₁.gen = pbUnitApp g M (V₁ ⊓ V₂) (t₁.res inf_le_left).gen :=
        ((t₁.res (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).pullback g).2
      dsimp [LocalTriv.res]; rw [(t₁.pullback g).2, hp]
      exact (pbUnitApp_res g M (inf_le_left : V₁ ⊓ V₂ ≤ V₁) t₁.gen).symm
    have hg2 : ((t₂.pullback g).1.res (inf_le_right : g ⁻¹ᵁ V₁ ⊓ g ⁻¹ᵁ V₂ ≤ _)).gen = p₂.gen := by
      have hp : p₂.gen = pbUnitApp g M (V₁ ⊓ V₂) (t₂.res inf_le_right).gen :=
        ((t₂.res (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).pullback g).2
      dsimp [LocalTriv.res]; rw [(t₂.pullback g).2, hp]
      exact (pbUnitApp_res g M (inf_le_right : V₁ ⊓ V₂ ≤ V₂) t₂.gen).symm
    have hptr : (p₁.transUnit p₂).val =
        g.app (V₁ ⊓ V₂) (((t₁.res (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).transUnit
          (t₂.res inf_le_right)).val) :=
      LocalTriv.pullback_transUnit g (t₁.res inf_le_left) (t₂.res inf_le_right)
    rw [← hptr]
    have heq : p₁.gen = (p₁.transUnit p₂).val •
        ((t₂.pullback g).1.res (inf_le_right : g ⁻¹ᵁ V₁ ⊓ g ⁻¹ᵁ V₂ ≤ _)).gen := by
      rw [hg2]; exact p₁.gen_eq_transUnit p₂
    rw [← hg1] at heq
    have hc := congrArg (((t₂.pullback g).1.res inf_le_right).coord le_rfl) heq
    rw [map_smul, ((t₂.pullback g).1.res inf_le_right).coord_gen_self, smul_eq_mul, mul_one] at hc
    exact hc
  have gPull {U : X.Opens} {W : Y.Opens} (hW : W ≤ π ⁻¹ᵁ U) (r : Γ(X, U)) :
      g.app W (pullRing π hW r) = pullRing (g ≫ π) (fun _ hx => hW hx) r := by
    dsimp [pullRing]
    exact ConcreteCategory.congr_hom (g.naturality (homOfLE hW).op) (π.app U r)
  exact ⟨{
    ι := B.ι, U := B.U, affU := B.affU
    W := fun i => g ⁻¹ᵁ B.W i
    cov := fun t _ => by
      rcases Opens.mem_iSup.mp (B.cov trivial : g.base t ∈ ⨆ i, B.W i) with ⟨i, hi⟩
      exact Opens.mem_iSup.mpr ⟨i, hi⟩
    hW := fun i _ hx => B.hW i hx
    tL := B.tL, tL' := B.tL', tD := B.tD
    tQ := fun i => ((B.tQ i).pullback g).1
    tQ' := fun i => ((B.tQ' i).pullback g).1
    cocycle := fun i j =>
      (trPb (B.tQ' i) (B.tQ' j)).trans
        ((congrArg (g.app (B.W i ⊓ B.W j)) (B.cocycle i j)).trans (by
          rw [map_mul, ← trPb (B.tQ i) (B.tQ j)]
          exact congrArg ((_ : Γ(T, g ⁻¹ᵁ (B.W i ⊓ B.W j))) * ·)
            (gPull (le_inf (inf_le_left.trans (B.hW i)) (inf_le_right.trans (B.hW j))) _)))
    p1_eq := fun i => by
      rw [(locP_pullback D q' g rfl (B.tL' i) (B.tD i) (B.hW i) (B.tQ' i)).1,
        (locP_pullback D q g rfl (B.tL i) (B.tD i) (B.hW i) (B.tQ i)).1, B.p1_eq i]
    p2_eq := fun i a b ha hb => by
      rw [(locP_pullback D q' g rfl (B.tL' i) (B.tD i) (B.hW i) (B.tQ' i)).2,
        (locP_pullback D q g rfl (B.tL i) (B.tD i) (B.hW i) (B.tQ i)).2,
        (locP_pullback D q g rfl (B.tL i) (B.tD i) (B.hW i) (B.tQ i)).1,
        B.p2_eq i a b ha hb, map_sub, map_mul, map_mul, gPull, gPull] }⟩

/-- Common affine refinement index of two covers `(U₁, W₁)` and `(U₂, W₂)` over `f : T ⟶ X`. -/
private lemma common_affine_cover {X T : Scheme.{u}} (f : T ⟶ X)
    {ι₁ ι₂ : Type u} (U₁ : ι₁ → X.Opens) (W₁ : ι₁ → T.Opens) (hcov₁ : ⊤ ≤ ⨆ i, W₁ i)
    (hW₁ : ∀ i, W₁ i ≤ f ⁻¹ᵁ U₁ i)
    (U₂ : ι₂ → X.Opens) (W₂ : ι₂ → T.Opens) (hcov₂ : ⊤ ≤ ⨆ j, W₂ j)
    (hW₂ : ∀ j, W₂ j ≤ f ⁻¹ᵁ U₂ j) :
    ∃ (κ : Type u) (p₁ : κ → ι₁) (p₂ : κ → ι₂) (U' : κ → X.Opens) (W' : κ → T.Opens),
      (∀ k, IsAffineOpen (U' k)) ∧ (∀ k, U' k ≤ U₁ (p₁ k)) ∧ (∀ k, U' k ≤ U₂ (p₂ k)) ∧
      (∀ k, W' k ≤ W₁ (p₁ k)) ∧ (∀ k, W' k ≤ W₂ (p₂ k)) ∧ (∀ k, W' k ≤ f ⁻¹ᵁ U' k) ∧
      ⊤ ≤ ⨆ k, W' k := by
  have pt : ∀ t : T, ∃ (i : ι₁) (j : ι₂) (U' : X.Opens),
      IsAffineOpen U' ∧ U' ≤ U₁ i ∧ U' ≤ U₂ j ∧ t ∈ (W₁ i ⊓ W₂ j) ⊓ f ⁻¹ᵁ U' := fun t => by
    rcases Opens.mem_iSup.mp (hcov₁ trivial : t ∈ _) with ⟨i, hi⟩
    rcases Opens.mem_iSup.mp (hcov₂ trivial : t ∈ _) with ⟨j, hj⟩
    obtain ⟨U', hAff, hx, hle⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show f.base t ∈ U₁ i ⊓ U₂ j from ⟨hW₁ i hi, hW₂ j hj⟩)
    exact ⟨i, j, U', hAff, hle.trans inf_le_left, hle.trans inf_le_right, ⟨hi, hj⟩, hx⟩
  choose p₁ p₂ U' hAff hU1 hU2 ht using pt
  exact ⟨T, p₁, p₂, U', fun t => (W₁ (p₁ t) ⊓ W₂ (p₂ t)) ⊓ f ⁻¹ᵁ U' t,
    hAff, hU1, hU2, fun _ => inf_le_left.trans inf_le_left,
    fun _ => inf_le_left.trans inf_le_right, fun _ => inf_le_right,
    fun t _ => Opens.mem_iSup.mpr ⟨t, ht t⟩⟩

private lemma isTwist_unique {X T : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L L' : X.Modules} (hL' : IsLineBundle L') {s : L.sections} {s' : L'.sections}
    {φ : restrictToDivisor D L ≅ restrictToDivisor D L'}
    (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
    {f : T ⟶ X} {Q : T.Modules}
    {q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q}
    {Q'₁ Q'₂ : T.Modules}
    {q'₁ : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q'₁}
    {q'₂ : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q'₂}
    (h₁ : IsTwist D s s' φ f Q q Q'₁ q'₁) (h₂ : IsTwist D s s' φ f Q q Q'₂ q'₂) :
    ∃ α : Q'₁ ≅ Q'₂, q'₁ ≫ α.hom = q'₂ := by
  rcases h₁ with ⟨B₁⟩; rcases h₂ with ⟨B₂⟩
  obtain ⟨κ, p₁, p₂, U', W', hAff, hU1, hU2, hW1, hW2, hW'U', hcov⟩ :=
    common_affine_cover f B₁.U B₁.W B₁.cov B₁.hW B₂.U B₂.W B₂.cov B₂.hW
  let R₁ := B₁.refine p₁ U' hU1 W' hW1 hW'U' hcov hAff hφ
  let R₂ := (B₂.refine p₂ U' hU2 W' hW2 hW'U' hcov hAff hφ).regauge hφ R₁.tL R₁.tL' R₁.tD R₁.tQ
  obtain ⟨α, hα⟩ := isoOfMatchingTriv W' hcov R₁.tQ' R₂.tQ'
    (fun k₁ k₂ => (R₁.cocycle k₁ k₂).trans (R₂.cocycle k₁ k₂).symm)
  have hQ'₂ : IsLineBundle Q'₂ := (isLineBundle_iff_localTriv Q'₂).mpr fun t => by
    rcases Opens.mem_iSup.mp (hcov trivial : t ∈ _) with ⟨k, hk⟩
    exact ⟨W' k, hk, ⟨R₂.tQ' k⟩⟩
  refine ⟨α, ?_⟩
  have htr1 : ∀ k, (((R₁.tQ' k).ofIso α).transUnit (R₂.tQ' k)).val = 1 := fun k => by
    change (R₂.tQ' k).coord le_rfl (α.hom.app (W' k) (R₁.tQ' k).gen) = 1
    rw [hα k, (R₂.tQ' k).coord_gen_self]
  let τQ'₁ (k : κ) : LocalTriv Q'₁ (W' k) := R₁.tQ' k
  let τQ'₂ (k : κ) : LocalTriv Q'₂ (W' k) := R₂.tQ' k
  let τL' (k : κ) : LocalTriv L' (U' k) := R₁.tL' k
  let τD (k : κ) : LocalTriv D.lineBundle (U' k) := R₁.tD k
  have hp1k : ∀ k, locP1 D (q'₁ ≫ α.hom) (τL' k) (hW'U' k) (τQ'₂ k) =
      locP1 D q'₂ (τL' k) (hW'U' k) (τQ'₂ k) := fun k => by
    have ht : (((τQ'₁ k).ofIso α).transUnit (τQ'₂ k)).val = 1 := htr1 k
    rw [locP1_change D (q'₁ ≫ α.hom) (τL' k) (τL' k) (hW'U' k) ((τQ'₁ k).ofIso α) (τQ'₂ k),
      ht, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
      (locP_ofIso D q'₁ α (τL' k) (τD k) (hW'U' k) (R₁.tQ' k)).1]
    exact (R₁.p1_eq k).trans (R₂.p1_eq k).symm
  have hp2k : ∀ k, locP2 D (q'₁ ≫ α.hom) (τD k) (hW'U' k) (τQ'₂ k) =
      locP2 D q'₂ (τD k) (hW'U' k) (τQ'₂ k) := fun k => by
    obtain ⟨a, -, -, b, ha, -, hb⟩ :=
      phiUnit_lifts D s s' φ hφ (hAff k) (R₁.tL k) (τL' k) (τD k)
    have ht : (((τQ'₁ k).ofIso α).transUnit (τQ'₂ k)).val = 1 := htr1 k
    rw [locP2_change D (q'₁ ≫ α.hom) (τD k) (τD k) (hW'U' k) ((τQ'₁ k).ofIso α) (τQ'₂ k),
      ht, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
      (locP_ofIso D q'₁ α (τL' k) (τD k) (hW'U' k) (R₁.tQ' k)).2]
    exact (R₁.p2_eq k a b ha hb).trans (R₂.p2_eq k a b ha hb).symm
  refine koszulQuot_eq_of_locP D hL' hQ'₂ (fun U tL' tD V hV tQ' => ?_)
    (fun U tL' tD V hV tQ' => ?_)
  · refine module_section_ext (structModule T) W' V (le_top.trans hcov) fun k => ?_
    let Vk := V ⊓ W' k
    let Uk := U ⊓ U' k
    have hVkUk : Vk ≤ f ⁻¹ᵁ Uk :=
      le_inf (inf_le_left.trans hV) (inf_le_right.trans (hW'U' k))
    change resRing inf_le_left _ = resRing inf_le_left _
    rw [← locP1_res D (q'₁ ≫ α.hom) (inf_le_left : Uk ≤ U) tL' inf_le_left hV hVkUk tQ',
      ← locP1_res D q'₂ (inf_le_left : Uk ≤ U) tL' inf_le_left hV hVkUk tQ',
      locP1_change D (q'₁ ≫ α.hom) ((τL' k).res inf_le_right) (tL'.res inf_le_left) hVkUk
        ((τQ'₂ k).res inf_le_right) (tQ'.res inf_le_left),
      locP1_change D q'₂ ((τL' k).res inf_le_right) (tL'.res inf_le_left) hVkUk
        ((τQ'₂ k).res inf_le_right) (tQ'.res inf_le_left),
      locP1_res D (q'₁ ≫ α.hom) inf_le_right (τL' k) inf_le_right (hW'U' k) hVkUk (τQ'₂ k),
      locP1_res D q'₂ inf_le_right (τL' k) inf_le_right (hW'U' k) hVkUk (τQ'₂ k),
      hp1k k]
  · refine module_section_ext (structModule T) W' V (le_top.trans hcov) fun k => ?_
    let Vk := V ⊓ W' k
    let Uk := U ⊓ U' k
    have hVkUk : Vk ≤ f ⁻¹ᵁ Uk :=
      le_inf (inf_le_left.trans hV) (inf_le_right.trans (hW'U' k))
    change resRing inf_le_left _ = resRing inf_le_left _
    rw [← locP2_res D (q'₁ ≫ α.hom) (inf_le_left : Uk ≤ U) tD inf_le_left hV hVkUk tQ',
      ← locP2_res D q'₂ (inf_le_left : Uk ≤ U) tD inf_le_left hV hVkUk tQ',
      locP2_change D (q'₁ ≫ α.hom) ((τD k).res inf_le_right) (tD.res inf_le_left) hVkUk
        ((τQ'₂ k).res inf_le_right) (tQ'.res inf_le_left),
      locP2_change D q'₂ ((τD k).res inf_le_right) (tD.res inf_le_left) hVkUk
        ((τQ'₂ k).res inf_le_right) (tQ'.res inf_le_left),
      locP2_res D (q'₁ ≫ α.hom) inf_le_right (τD k) inf_le_right (hW'U' k) hVkUk (τQ'₂ k),
      locP2_res D q'₂ inf_le_right (τD k) inf_le_right (hW'U' k) hVkUk (τQ'₂ k),
      hp2k k]

private lemma isTwist_trans {X T : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L₁ L₂ L₃ : X.Modules} {s₁ : L₁.sections} {s₂ : L₂.sections} {s₃ : L₃.sections}
    {φ₁ : restrictToDivisor D L₁ ≅ restrictToDivisor D L₂}
    {φ₂ : restrictToDivisor D L₂ ≅ restrictToDivisor D L₃}
    (hφ₁ : restrictSection D s₁ ≫ φ₁.hom = restrictSection D s₂)
    (hφ₂ : restrictSection D s₂ ≫ φ₂.hom = restrictSection D s₃)
    {f : T ⟶ X} {Q₁ Q₂ Q₃ : T.Modules}
    {q₁ : (Scheme.Modules.pullback f).obj (koszulCoker D L₁ s₁) ⟶ Q₁}
    {q₂ : (Scheme.Modules.pullback f).obj (koszulCoker D L₂ s₂) ⟶ Q₂}
    {q₃ : (Scheme.Modules.pullback f).obj (koszulCoker D L₃ s₃) ⟶ Q₃}
    (h₁₂ : IsTwist D s₁ s₂ φ₁ f Q₁ q₁ Q₂ q₂)
    (h₂₃ : IsTwist D s₂ s₃ φ₂ f Q₂ q₂ Q₃ q₃) :
    IsTwist D s₁ s₃ (φ₁ ≪≫ φ₂) f Q₁ q₁ Q₃ q₃ := by
  rcases h₁₂ with ⟨B₁⟩; rcases h₂₃ with ⟨B₂⟩
  obtain ⟨κ, p₁, p₂, U', W', hAff, hU1, hU2, hW1, hW2, hW'U', hcov⟩ :=
    common_affine_cover f B₁.U B₁.W B₁.cov B₁.hW B₂.U B₂.W B₂.cov B₂.hW
  let R₁ := B₁.refine p₁ U' hU1 W' hW1 hW'U' hcov hAff hφ₁
  let R₂' := B₂.refine p₂ U' hU2 W' hW2 hW'U' hcov hAff hφ₂
  let R₂ := R₂'.regauge hφ₂ R₁.tL' R₂'.tL' R₁.tD R₁.tQ'
  refine ⟨{
    ι := κ, U := U', affU := hAff, W := W', cov := hcov, hW := hW'U'
    tL := R₁.tL, tL' := R₂.tL', tD := R₁.tD, tQ := R₁.tQ, tQ' := R₂.tQ'
    cocycle := fun i j => by
      let τ₁ (k : κ) : LocalTriv L₁ (U' k) := R₁.tL k
      let τ₂ (k : κ) : LocalTriv L₂ (U' k) := R₁.tL' k
      let τ₃ (k : κ) : LocalTriv L₃ (U' k) := R₂.tL' k
      let τQ₁ (k : κ) : LocalTriv Q₁ (W' k) := R₁.tQ k
      let τQ₂ (k : κ) : LocalTriv Q₂ (W' k) := R₁.tQ' k
      let τQ₃ (k : κ) : LocalTriv Q₃ (W' k) := R₂.tQ' k
      let hWij : W' i ⊓ W' j ≤ f ⁻¹ᵁ (U' i ⊓ U' j) :=
        le_inf (inf_le_left.trans (hW'U' i)) (inf_le_right.trans (hW'U' j))
      have c2 : (((τQ₃ i).res (inf_le_left : W' i ⊓ W' j ≤ W' i)).transUnit
          ((τQ₃ j).res inf_le_right)).val =
        (((τQ₂ i).res (inf_le_left : W' i ⊓ W' j ≤ W' i)).transUnit
          ((τQ₂ j).res inf_le_right)).val *
        pullRing f hWij
          ((((τ₂ j).res (inf_le_right : U' i ⊓ U' j ≤ U' j)).transUnit
              ((τ₂ i).res inf_le_left)).val *
           (((τ₃ i).res (inf_le_left : U' i ⊓ U' j ≤ U' i)).transUnit
              ((τ₃ j).res inf_le_right)).val) := R₂.cocycle i j
      have c1 : (((τQ₂ i).res (inf_le_left : W' i ⊓ W' j ≤ W' i)).transUnit
          ((τQ₂ j).res inf_le_right)).val =
        (((τQ₁ i).res (inf_le_left : W' i ⊓ W' j ≤ W' i)).transUnit
          ((τQ₁ j).res inf_le_right)).val *
        pullRing f hWij
          ((((τ₁ j).res (inf_le_right : U' i ⊓ U' j ≤ U' j)).transUnit
              ((τ₁ i).res inf_le_left)).val *
           (((τ₂ i).res (inf_le_left : U' i ⊓ U' j ≤ U' i)).transUnit
              ((τ₂ j).res inf_le_right)).val) := R₁.cocycle i j
      have hmid : (((τ₂ i).res (inf_le_left : U' i ⊓ U' j ≤ U' i)).transUnit
            ((τ₂ j).res inf_le_right)).val *
          (((τ₂ j).res inf_le_right).transUnit ((τ₂ i).res inf_le_left)).val = 1 :=
        (((τ₂ i).res inf_le_left).transUnit ((τ₂ j).res inf_le_right)).val_inv
      change (((τQ₃ i).res inf_le_left).transUnit ((τQ₃ j).res inf_le_right)).val =
        (((τQ₁ i).res inf_le_left).transUnit ((τQ₁ j).res inf_le_right)).val *
        pullRing f hWij
          ((((τ₁ j).res inf_le_right).transUnit ((τ₁ i).res inf_le_left)).val *
           (((τ₃ i).res inf_le_left).transUnit ((τ₃ j).res inf_le_right)).val)
      rw [c2, c1]
      calc _ = (((τQ₁ i).res inf_le_left).transUnit ((τQ₁ j).res inf_le_right)).val *
          pullRing f hWij
            ((((τ₁ j).res inf_le_right).transUnit ((τ₁ i).res inf_le_left)).val *
             (((τ₃ i).res inf_le_left).transUnit ((τ₃ j).res inf_le_right)).val) *
          pullRing f hWij
            ((((τ₂ i).res inf_le_left).transUnit ((τ₂ j).res inf_le_right)).val *
             (((τ₂ j).res inf_le_right).transUnit ((τ₂ i).res inf_le_left)).val) := by
            simp only [map_mul]; ring
        _ = _ := by rw [hmid, map_one, mul_one]

    p1_eq := fun i => (R₂.p1_eq i).trans (R₁.p1_eq i)
    p2_eq := fun i a b ha hb => by
      let τ₁ : LocalTriv L₁ (U' i) := R₁.tL i
      let τ₂ : LocalTriv L₂ (U' i) := R₁.tL' i
      let τ₃ : LocalTriv L₃ (U' i) := R₂.tL' i
      let τD : LocalTriv D.lineBundle (U' i) := R₁.tD i
      obtain ⟨a₁, -, -, b₁, ha₁, -, hb₁⟩ := phiUnit_lifts D s₁ s₂ φ₁ hφ₁ (hAff i) τ₁ τ₂ τD
      obtain ⟨a₂, -, -, b₂, ha₂, -, hb₂⟩ := phiUnit_lifts D s₂ s₃ φ₂ hφ₂ (hAff i) τ₂ τ₃ τD
      have ha₁₂ : D.ι.app (U' i) (a₂ * a₁) = (phiUnit D (φ₁ ≪≫ φ₂) τ₁ τ₃).val := by
        rw [map_mul, ha₂, ha₁, phiUnit_comp]
      have hb₁₂ : secCoord τ₃ s₃ =
          (a₂ * a₁) * secCoord τ₁ s₁ + (a₂ * b₁ + b₂) * homCoord τD D.canonicalHom := by
        rw [hb₂, hb₁]; ring
      obtain ⟨c, ha_eq, hb_eq⟩ :=
        phiUnit_lift_unique D s₁ s₃ (φ₁ ≪≫ φ₂) τ₁ τ₃ τD ha₁₂ hb₁₂ ha hb
      have hrel := locP_rel D q₁ τ₁ τD (hW'U' i) (R₁.tQ i)
      have e2 : locP2 D q₃ τD (hW'U' i) (R₂.tQ' i) =
          pullRing f (hW'U' i) a₂ * locP2 D q₂ τD (hW'U' i) (R₁.tQ' i) -
            pullRing f (hW'U' i) b₂ * locP1 D q₂ τ₂ (hW'U' i) (R₁.tQ' i) :=
        R₂.p2_eq i a₂ b₂ ha₂ hb₂
      have e1 : locP2 D q₂ τD (hW'U' i) (R₁.tQ' i) =
          pullRing f (hW'U' i) a₁ * locP2 D q₁ τD (hW'U' i) (R₁.tQ i) -
            pullRing f (hW'U' i) b₁ * locP1 D q₁ τ₁ (hW'U' i) (R₁.tQ i) :=
        R₁.p2_eq i a₁ b₁ ha₁ hb₁
      have ep1 : locP1 D q₂ τ₂ (hW'U' i) (R₁.tQ' i) = locP1 D q₁ τ₁ (hW'U' i) (R₁.tQ i) :=
        R₁.p1_eq i
      change locP2 D q₃ τD (hW'U' i) (R₂.tQ' i) = _
      rw [e2, e1, ep1, ha_eq, hb_eq]
      simp only [map_add, map_sub, map_mul]
      linear_combination -pullRing f (hW'U' i) c * hrel }⟩

/-- Glue a morphism `M ⟶ f_* Q` for an arbitrary `Q : T.Modules` directly from local scalars
`v i ∈ Γ(T, V i)` on an open cover `V : ι → T.Opens` (`V i ≤ f ⁻¹ᵁ U i`) satisfying the cocycle
law with respect to `tM i : LocalTriv M (U i)` and `tQ i : LocalTriv Q (V i)`. -/
private noncomputable def gluePushHom {X T : Scheme.{u}} (f : T ⟶ X)
    (M : X.Modules) (Q : T.Modules)
    {ι : Type u} (V : ι → T.Opens) (hcov : ⊤ ≤ ⨆ i, V i)
    (U : ι → X.Opens) (hVU : ∀ i, V i ≤ f ⁻¹ᵁ U i)
    (tM : ∀ i, LocalTriv M (U i)) (tQ : ∀ i, LocalTriv Q (V i))
    (v : ∀ i, Γ(T, V i))
    (hv : ∀ i j,
      resRing (inf_le_right : V i ⊓ V j ≤ V j) (v j) =
        (((tQ i).res (inf_le_left : V i ⊓ V j ≤ V i)).transUnit ((tQ j).res inf_le_right)).val *
          pullRing f (le_inf (inf_le_left.trans (hVU i)) (inf_le_right.trans (hVU j)))
            (((tM j).res inf_le_right).transUnit ((tM i).res inf_le_left)).val *
          resRing (inf_le_left : V i ⊓ V j ≤ V i) (v i)) :
    { α : M ⟶ (Scheme.Modules.pushforward f).obj Q //
        ∀ i, (tQ i).coord le_rfl (resMod Q (hVU i) (pushApp α (U i) (tM i).gen)) = v i } := by
  let loc (O : X.Opens) (m : Γ(M, O)) (i : ι) : Γ(Q, f ⁻¹ᵁ O ⊓ V i) :=
    (pullRing f (le_inf inf_le_left (inf_le_right.trans (hVU i)))
        ((tM i).coord (inf_le_right : O ⊓ U i ≤ U i) (resMod M inf_le_left m)) *
      resRing (inf_le_right : f ⁻¹ᵁ O ⊓ V i ≤ V i) (v i)) •
    resMod Q (inf_le_right : f ⁻¹ᵁ O ⊓ V i ≤ V i) (tQ i).gen
  have hex (O : X.Opens) (m : Γ(M, O)) :
      ∃! s : Γ(Q, f ⁻¹ᵁ O),
        ∀ i, resMod Q (inf_le_left : f ⁻¹ᵁ O ⊓ V i ≤ f ⁻¹ᵁ O) s = loc O m i := by
    refine module_gluing Q (fun i => f ⁻¹ᵁ O ⊓ V i) (f ⁻¹ᵁ O) (fun _ => inf_le_left)
      (fun t ht => by
        rcases Opens.mem_iSup.mp (hcov trivial : t ∈ _) with ⟨i, hi⟩
        exact Opens.mem_iSup.mpr ⟨i, ht, hi⟩)
      (loc O m) fun i j => ?_
    let W : T.Opens := (f ⁻¹ᵁ O ⊓ V i) ⊓ (f ⁻¹ᵁ O ⊓ V j)
    let Oij : X.Opens := O ⊓ (U i ⊓ U j)
    have hWi : W ≤ V i := inf_le_left.trans inf_le_right
    have hWj : W ≤ V j := inf_le_right.trans inf_le_right
    have hWij : W ≤ V i ⊓ V j := le_inf hWi hWj
    have hWO : W ≤ f ⁻¹ᵁ Oij :=
      le_inf (inf_le_left.trans inf_le_left) (le_inf (hWi.trans (hVU i)) (hWj.trans (hVU j)))
    have hOi : Oij ≤ O ⊓ U i := inf_le_inf_left O inf_le_left
    have hOj : Oij ≤ O ⊓ U j := inf_le_inf_left O inf_le_right
    have hUij : Oij ≤ U i ⊓ U j := inf_le_right
    dsimp only [loc]
    rw [resMod_smul, resMod_smul, resMod_comp, resMod_comp, map_mul, map_mul,
      resRing_comp, resRing_comp,
      ← pullRing_res f hOi inf_le_left (le_inf inf_le_left (inf_le_right.trans (hVU i))) hWO,
      ← pullRing_res f hOj inf_le_right (le_inf inf_le_left (inf_le_right.trans (hVU j))) hWO,
      ← (tM i).coord_res hOi inf_le_right, ← (tM j).coord_res hOj inf_le_right,
      resMod_comp, resMod_comp]
    have hch : (tM j).coord (hOj.trans inf_le_right) (resMod M inf_le_left m) =
        resRing hUij (((tM i).res inf_le_left).transUnit ((tM j).res inf_le_right)).val *
          (tM i).coord (hOi.trans inf_le_right) (resMod M inf_le_left m) :=
      ((tM i).res (inf_le_left : U i ⊓ U j ≤ U i)).coord_eq_transUnit
        ((tM j).res inf_le_right) hUij (resMod M inf_le_left m)
    have hv' := congrArg (resRing hWij) (hv i j)
    simp only [map_mul, resRing_comp,
      ← pullRing_res f hUij hWij
        (le_inf (inf_le_left.trans (hVU i)) (inf_le_right.trans (hVU j))) hWO] at hv'
    have hQgen : resMod Q hWi (tQ i).gen =
        resRing hWij (((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)).val •
          resMod Q hWj (tQ j).gen := by
      have hg := congrArg (resMod Q hWij)
        (((tQ i).res (inf_le_left : V i ⊓ V j ≤ V i)).gen_eq_transUnit ((tQ j).res inf_le_right))
      simpa only [LocalTriv.res, resMod_smul, resMod_comp] using hg
    have hinv : pullRing f hWO
          (resRing hUij (((tM i).res inf_le_left).transUnit ((tM j).res inf_le_right)).val) *
        pullRing f hWO
          (resRing hUij (((tM j).res inf_le_right).transUnit ((tM i).res inf_le_left)).val) =
          1 := by
      have hu : (((tM i).res (inf_le_left : U i ⊓ U j ≤ U i)).transUnit
            ((tM j).res inf_le_right)).val *
          (((tM j).res inf_le_right).transUnit ((tM i).res inf_le_left)).val = 1 :=
        (((tM i).res inf_le_left).transUnit ((tM j).res inf_le_right)).val_inv
      rw [← map_mul, ← map_mul, hu, map_one, map_one]
    rw [hch, hv', hQgen, smul_smul, map_mul]
    congr 1
    calc _ = (pullRing f hWO ((tM i).coord (hOi.trans inf_le_right) (resMod M inf_le_left m)) *
          resRing hWi (v i) *
          resRing hWij (((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)).val) * 1 :=
          (mul_one _).symm
      _ = _ := by rw [← hinv]; ring
  let g (O : X.Opens) (m : Γ(M, O)) : Γ(Q, f ⁻¹ᵁ O) := (hex O m).choose
  have hg (O : X.Opens) (m : Γ(M, O)) (i : ι) :
      resMod Q (inf_le_left : f ⁻¹ᵁ O ⊓ V i ≤ f ⁻¹ᵁ O) (g O m) = loc O m i :=
    (hex O m).choose_spec.1 i
  have huniq (O : X.Opens) (m : Γ(M, O)) (s : Γ(Q, f ⁻¹ᵁ O))
      (hs : ∀ i, resMod Q (inf_le_left : f ⁻¹ᵁ O ⊓ V i ≤ f ⁻¹ᵁ O) s = loc O m i) : g O m = s :=
    ((hex O m).choose_spec.2 s hs).symm
  let φPre : M.presheaf ⟶ ((Scheme.Modules.pushforward f).obj Q).presheaf :=
    { app := fun O => AddCommGrpCat.ofHom
        { toFun := g O.unop
          map_zero' := huniq O.unop 0 0 fun i => by
            dsimp only [loc]
            rw [resMod_zero, resMod_zero, LinearMap.map_zero, map_zero, zero_mul, zero_smul]
          map_add' := fun a b => huniq O.unop (a + b) (g O.unop a + g O.unop b) fun i => by
            rw [resMod_add, hg O.unop a i, hg O.unop b i]
            have hr0 : resMod M (inf_le_left : O.unop ⊓ U i ≤ O.unop) (a + b) =
                resMod M inf_le_left a + resMod M inf_le_left b := resMod_add M inf_le_left a b
            have ha := (congrArg ((tM i).coord (inf_le_right : O.unop ⊓ U i ≤ U i)) hr0).trans
              (LinearMap.map_add _ _ _)
            dsimp only [loc]; rw [ha, map_add, add_mul, add_smul] }
      naturality := fun {O₁ O₂} k => by
        ext (m : Γ(M, O₁.unop))
        have hle : O₂.unop ≤ O₁.unop := leOfHom k.unop
        change g O₂.unop (resMod M hle m) = resMod Q (fun _ hx => hle hx) (g O₁.unop m)
        exact huniq O₂.unop (resMod M hle m) (resMod Q (fun _ hx => hle hx) (g O₁.unop m))
          fun i => by
            have hW : f ⁻¹ᵁ O₂.unop ⊓ V i ≤ f ⁻¹ᵁ O₁.unop ⊓ V i :=
              inf_le_inf_right (V i) fun _ hx => hle hx
            rw [resMod_comp Q inf_le_left (fun _ hx => hle hx),
              ← resMod_comp Q hW inf_le_left, hg O₁.unop m i]
            dsimp only [loc]
            rw [resMod_smul, resMod_comp, map_mul, resRing_comp,
              ← pullRing_res f (inf_le_inf_right (U i) hle) hW
                (le_inf inf_le_left (inf_le_right.trans (hVU i)))
                (le_inf inf_le_left (inf_le_right.trans (hVU i))),
              ← (tM i).coord_res (inf_le_inf_right (U i) hle) inf_le_right,
              resMod_comp, resMod_comp] }
  let α : M ⟶ (Scheme.Modules.pushforward f).obj Q :=
    ⟨PresheafOfModules.homMk φPre fun O r a =>
      huniq O.unop (r • a) (f.app O.unop r • g O.unop a) fun i => by
        rw [resMod_smul, hg O.unop a i]
        have hr0 : resMod M (inf_le_left : O.unop ⊓ U i ≤ O.unop) (r • a) =
            resRing inf_le_left r • resMod M inf_le_left a := resMod_smul M inf_le_left r a
        have hrs : (tM i).coord (inf_le_right : O.unop ⊓ U i ≤ U i)
            (resMod M inf_le_left (r • a)) =
            resRing inf_le_left r *
              (tM i).coord inf_le_right (resMod M inf_le_left a) :=
          (congrArg ((tM i).coord inf_le_right) hr0).trans (map_smul _ _ _)
        dsimp only [loc]
        rw [hrs, map_mul, smul_smul, mul_assoc]
        congr 2
        exact ((pullRing_res f (inf_le_left : O.unop ⊓ U i ≤ O.unop)
          (le_refl (f ⁻¹ᵁ O.unop ⊓ V i)) inf_le_left
          (le_inf inf_le_left (inf_le_right.trans (hVU i))) r).trans (resRing_id _ _)).symm⟩
  refine ⟨α, fun i => ?_⟩
  have hgi : resMod Q (hVU i) (pushApp α (U i) (tM i).gen) = v i • (tQ i).gen := by
    have h0 := hg (U i) (tM i).gen i
    have hle : V i ≤ f ⁻¹ᵁ U i ⊓ V i := le_inf (hVU i) le_rfl
    have h1 := congrArg (resMod Q hle) h0
    dsimp only [loc] at h1
    rw [resMod_comp, resMod_smul, resMod_comp, resMod_id, map_mul, resRing_comp, resRing_id,
      (tM i).coord_gen, map_one, map_one, one_mul] at h1
    exact h1
  rw [hgi, map_smul, (tQ i).coord_gen_self, smul_eq_mul, mul_one]

/-- Construct a global `q : f^*(koszulCoker D L s) ⟶ cocycleMod C` from local coordinates
`(p₁ i, p₂ i) ∈ Γ(T, C.V i)²` satisfying the Koszul relation and cocycle transformation. -/
private noncomputable def mkCocycleKoszulQuot {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (_ : IsLineBundle L) (s : L.sections) (f : T ⟶ X)
    {ι : Type u} (C : Cocycle T ι)
    (U : ι → X.Opens) (hVU : ∀ i, C.V i ≤ f ⁻¹ᵁ U i)
    (tL : ∀ i, LocalTriv L (U i)) (tD : ∀ i, LocalTriv D.lineBundle (U i))
    (p₁ p₂ : ∀ i, Γ(T, C.V i))
    (hrel : ∀ i, pullRing f (hVU i) (secCoord (tL i) s) * p₁ i +
      pullRing f (hVU i) (homCoord (tD i) D.canonicalHom) * p₂ i = 0)
    (hp₁ : ∀ i j,
      resRing (inf_le_right : C.V i ⊓ C.V j ≤ C.V j) (p₁ j) =
        (C.c i j).val *
          pullRing f (le_inf (inf_le_left.trans (hVU i)) (inf_le_right.trans (hVU j)))
            (((tL j).res inf_le_right).transUnit ((tL i).res inf_le_left)).val *
          resRing (inf_le_left : C.V i ⊓ C.V j ≤ C.V i) (p₁ i))
    (hp₂ : ∀ i j,
      resRing (inf_le_right : C.V i ⊓ C.V j ≤ C.V j) (p₂ j) =
        (C.c i j).val *
          pullRing f (le_inf (inf_le_left.trans (hVU i)) (inf_le_right.trans (hVU j)))
            (((tD j).res inf_le_right).transUnit ((tD i).res inf_le_left)).val *
          resRing (inf_le_left : C.V i ⊓ C.V j ≤ C.V i) (p₂ i)) :
    { q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ cocycleMod C //
        ∀ i, locP1 D q (tL i) (hVU i) (cocycleTriv C i) = p₁ i ∧
             locP2 D q (tD i) (hVU i) (cocycleTriv C i) = p₂ i } := by
  have mkQ : ∀ (Q : T.Modules) (tQ : ∀ i, LocalTriv Q (C.V i)),
      (∀ i j, (((tQ i).res (inf_le_left : C.V i ⊓ C.V j ≤ C.V i)).transUnit
        ((tQ j).res inf_le_right)).val = (C.c i j).val) →
      { q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q //
          ∀ i, locP1 D q (tL i) (hVU i) (tQ i) = p₁ i ∧
               locP2 D q (tD i) (hVU i) (tQ i) = p₂ i } := fun Q tQ htr => by
    let a1 := gluePushHom f L Q C.V C.cov U hVU tL tQ p₁ fun i j => by rw [htr i j]; exact hp₁ i j
    let a2 := gluePushHom f D.lineBundle Q C.V C.cov U hVU tD tQ p₂ fun i j => by
      rw [htr i j]; exact hp₂ i j
    have hrelG : sectionHom s ≫ a1.1 + D.canonicalHom ≫ a2.1 = 0 := by
      ext O r
      change pushApp a1.1 O ((sectionHom s).app O r) + pushApp a2.1 O (D.canonicalHom.app O r) = 0
      refine module_section_ext Q C.V (f ⁻¹ᵁ O) (le_top.trans C.cov) fun i => ?_
      let W : T.Opens := f ⁻¹ᵁ O ⊓ C.V i
      let Oi : X.Opens := O ⊓ U i
      have hWO : W ≤ f ⁻¹ᵁ Oi := le_inf inf_le_left (inf_le_right.trans (hVU i))
      let τQ := (tQ i).res (inf_le_right : W ≤ C.V i)
      rw [resMod_zero]
      suffices hc0 : τQ.coord le_rfl (resMod Q inf_le_left
          (pushApp a1.1 O ((sectionHom s).app O r) +
            pushApp a2.1 O (D.canonicalHom.app O r))) = 0 by
        rw [← τQ.smul_coord_self (resMod Q inf_le_left _), hc0, zero_smul]
      have r1 : resMod Q (inf_le_left : W ≤ f ⁻¹ᵁ O) (pushApp a1.1 O ((sectionHom s).app O r)) =
          pullRing f hWO (resRing (inf_le_left : Oi ≤ O) r *
            secCoord ((tL i).res (inf_le_right : Oi ≤ U i)) s) •
          resMod Q (inf_le_right : W ≤ C.V i)
            (resMod Q (hVU i) (pushApp a1.1 (U i) (tL i).gen)) := by
        let sOi : Γ(L, Oi) := s.val (op Oi)
        have hs1 : (sectionHom s).app Oi (resMod (structModule X) (inf_le_left : Oi ≤ O) r) =
            resRing (inf_le_left : Oi ≤ O) r • sOi := rfl
        rw [← resMod_comp Q hWO (fun _ hx => hx.1), ← pushApp_res a1.1 inf_le_left,
          ← hom_res (sectionHom s) inf_le_left, hs1,
          ← ((tL i).res (inf_le_right : Oi ≤ U i)).smul_coord_self sOi, smul_smul,
          pushApp_smul, resMod_smul]
        change pullRing f hWO (resRing (inf_le_left : Oi ≤ O) r *
            secCoord ((tL i).res (inf_le_right : Oi ≤ U i)) s) •
          resMod Q hWO (pushApp a1.1 Oi (resMod L inf_le_right (tL i).gen)) = _
        have hrc : resMod Q hWO (pushApp a1.1 Oi (resMod L inf_le_right (tL i).gen)) =
            resMod Q (inf_le_right : W ≤ C.V i)
              (resMod Q (hVU i) (pushApp a1.1 (U i) (tL i).gen)) := by
          exact (congrArg (resMod Q hWO)
              (pushApp_res a1.1 (inf_le_right : Oi ≤ U i) (tL i).gen)).trans
            ((resMod_comp Q hWO (fun _ hx => (inf_le_right : Oi ≤ U i) hx) _).trans
              (resMod_comp Q (inf_le_right : W ≤ C.V i) (hVU i) _).symm)
        rw [hrc]
      have r2 : resMod Q (inf_le_left : W ≤ f ⁻¹ᵁ O) (pushApp a2.1 O (D.canonicalHom.app O r)) =
          pullRing f hWO (resRing (inf_le_left : Oi ≤ O) r *
            homCoord ((tD i).res (inf_le_right : Oi ≤ U i)) D.canonicalHom) •
          resMod Q (inf_le_right : W ≤ C.V i)
            (resMod Q (hVU i) (pushApp a2.1 (U i) (tD i).gen)) := by
        let oneOi : Γ(X, Oi) := 1
        have hs2 : D.canonicalHom.app Oi (resMod (structModule X) (inf_le_left : Oi ≤ O) r) =
            resRing (inf_le_left : Oi ≤ O) r • D.canonicalHom.app Oi oneOi :=
          unitHom_app_apply D.canonicalHom Oi (resRing (inf_le_left : Oi ≤ O) r)
        rw [← resMod_comp Q hWO (fun _ hx => hx.1), ← pushApp_res a2.1 inf_le_left,
          ← hom_res D.canonicalHom inf_le_left, hs2,
          ← ((tD i).res (inf_le_right : Oi ≤ U i)).smul_coord_self (D.canonicalHom.app Oi oneOi),
          smul_smul, pushApp_smul, resMod_smul]
        change pullRing f hWO (resRing (inf_le_left : Oi ≤ O) r *
            homCoord ((tD i).res (inf_le_right : Oi ≤ U i)) D.canonicalHom) •
          resMod Q hWO (pushApp a2.1 Oi (resMod D.lineBundle inf_le_right (tD i).gen)) = _
        have hrc : resMod Q hWO (pushApp a2.1 Oi (resMod D.lineBundle inf_le_right (tD i).gen)) =
            resMod Q (inf_le_right : W ≤ C.V i)
              (resMod Q (hVU i) (pushApp a2.1 (U i) (tD i).gen)) := by
          exact (congrArg (resMod Q hWO)
              (pushApp_res a2.1 (inf_le_right : Oi ≤ U i) (tD i).gen)).trans
            ((resMod_comp Q hWO (fun _ hx => (inf_le_right : Oi ≤ U i) hx) _).trans
              (resMod_comp Q (inf_le_right : W ≤ C.V i) (hVU i) _).symm)
        rw [hrc]
      rw [resMod_add, map_add, r1, r2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have c1 : τQ.coord le_rfl
          (resMod Q inf_le_right (resMod Q (hVU i) (pushApp a1.1 (U i) (tL i).gen))) =
          resRing inf_le_right (p₁ i) := by
        dsimp [τQ, LocalTriv.res]
        rw [(tQ i).coord_res inf_le_right le_rfl, a1.2 i]
      have c2 : τQ.coord le_rfl
          (resMod Q inf_le_right (resMod Q (hVU i) (pushApp a2.1 (U i) (tD i).gen))) =
          resRing inf_le_right (p₂ i) := by
        dsimp [τQ, LocalTriv.res]
        rw [(tQ i).coord_res inf_le_right le_rfl, a2.2 i]
      rw [c1, c2, map_mul, map_mul, secCoord_res, homCoord_res,
        pullRing_res f (inf_le_right : Oi ≤ U i) (inf_le_right : W ≤ C.V i) (hVU i) hWO,
        pullRing_res f (inf_le_right : Oi ≤ U i) (inf_le_right : W ≤ C.V i) (hVU i) hWO]
      calc _ = pullRing f hWO (resRing (inf_le_left : Oi ≤ O) r) *
          resRing (inf_le_right : W ≤ C.V i)
            (pullRing f (hVU i) (secCoord (tL i) s) * p₁ i +
              pullRing f (hVU i) (homCoord (tD i) D.canonicalHom) * p₂ i) := by
            simp only [map_add, map_mul]; ring
        _ = 0 := by rw [hrel i, map_zero, mul_zero]
    refine ⟨mkKoszulQuot D a1.1 a2.1 hrelG, fun i => ?_⟩
    exact ⟨by dsimp [locP1]; rw [quotAdj1_mk]; exact a1.2 i,
           by dsimp [locP2]; rw [quotAdj2_mk]; exact a2.2 i⟩
  exact mkQ (cocycleMod C) (cocycleTriv C) (cocycleTriv_transUnit C)

/-- Existence of the canonical `φ`-twisted line-bundle quotient `(Q', q')` with `Epi q'`. -/
private lemma exists_isTwist {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (hL : IsLineBundle L) (hL' : IsLineBundle L')
    (s : L.sections) (s' : L'.sections)
    (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
    (f : T ⟶ X) (Q : T.Modules) (hQ : IsLineBundle Q)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) (hq : Epi q) :
    ∃ (Q' : T.Modules) (_ : IsLineBundle Q')
      (q' : (Scheme.Modules.pullback f).obj (koszulCoker D L' s') ⟶ Q') (_ : Epi q'),
      IsTwist D s s' φ f Q q Q' q' := by
  choose UX hxU hAffU htL htL' htD using exists_affine_triv3 hL hL' D.isLineBundle
  let tLX (x : X) := (htL x).some
  let tL'X (x : X) := (htL' x).some
  let tDX (x : X) := (htD x).some
  have hlifts := fun x : X => phiUnit_lifts D s s' φ hφ (hAffU x) (tLX x) (tL'X x) (tDX x)
  choose aX a'X hX bX haX ha'X hbX using hlifts
  choose VQ htV htQ using (isLineBundle_iff_localTriv Q).mp hQ
  let U (t : T) : X.Opens := UX (f.base t)
  let W (t : T) : T.Opens := VQ t ⊓ f ⁻¹ᵁ U t
  have hcovW : (⊤ : T.Opens) ≤ ⨆ t : T, W t :=
    fun t _ => Opens.mem_iSup.mpr ⟨t, htV t, hxU (f.base t)⟩
  have hWU : ∀ t : T, W t ≤ f ⁻¹ᵁ U t := fun _ => inf_le_right
  let tL (t : T) := tLX (f.base t)
  let tL' (t : T) := tL'X (f.base t)
  let tD (t : T) := tDX (f.base t)
  let tQ (t : T) : LocalTriv Q (W t) := (htQ t).some.res inf_le_left
  let cUnit (i j : T) : (Γ(T, W i ⊓ W j))ˣ :=
    ((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right) *
      Units.map (pullRing f (le_inf (inf_le_left.trans (hWU i))
          (inf_le_right.trans (hWU j)))).toMonoidHom
        (((tL j).res inf_le_right).transUnit ((tL i).res inf_le_left) *
         ((tL' i).res inf_le_left).transUnit ((tL' j).res inf_le_right))
  let C : Cocycle T T :=
    { V := W
      cov := hcovW
      c := cUnit
      refl := fun i => by
        change (((tQ i).res inf_le_left).transUnit ((tQ i).res inf_le_right)).val *
          pullRing f _
            ((((tL i).res inf_le_right).transUnit ((tL i).res inf_le_left)).val *
             (((tL' i).res inf_le_left).transUnit ((tL' i).res inf_le_right)).val) = 1
        simp only [LocalTriv.transUnit_refl, Units.val_one, mul_one, map_one]
      trans := fun i j k {V} hVi hVj hVk => by
        have tr3 {S : Scheme.{u}} {M : S.Modules} {O₁ O₂ O₃ O : S.Opens}
            (h₁ : O ≤ O₁) (h₂ : O ≤ O₂) (h₃ : O ≤ O₃)
            (τ₁ : LocalTriv M O₁) (τ₂ : LocalTriv M O₂) (τ₃ : LocalTriv M O₃) :
            resRing (le_inf h₂ h₃) ((τ₂.res inf_le_left).transUnit (τ₃.res inf_le_right)).val *
              resRing (le_inf h₁ h₂) ((τ₁.res inf_le_left).transUnit (τ₂.res inf_le_right)).val =
            resRing (le_inf h₁ h₃) ((τ₁.res inf_le_left).transUnit (τ₃.res inf_le_right)).val := by
          exact LocalTriv.transUnit_cocycle τ₁ τ₂ τ₃ h₁ h₂ h₃
        have tr3' {O₁ O₂ O₃ O : X.Opens} (h₁ : O ≤ O₁) (h₂ : O ≤ O₂) (h₃ : O ≤ O₃)
            (τ₁ : LocalTriv L O₁) (τ₂ : LocalTriv L O₂) (τ₃ : LocalTriv L O₃) :
            resRing (le_inf h₂ h₃) ((τ₃.res inf_le_right).transUnit (τ₂.res inf_le_left)).val *
              resRing (le_inf h₁ h₂) ((τ₂.res inf_le_right).transUnit (τ₁.res inf_le_left)).val =
            resRing (le_inf h₁ h₃) ((τ₃.res inf_le_right).transUnit (τ₁.res inf_le_left)).val := by
          exact LocalTriv.transUnit_cocycle_rev τ₁ τ₂ τ₃ h₁ h₂ h₃
        let hUi : V ≤ f ⁻¹ᵁ U i := hVi.trans (hWU i)
        let hUj : V ≤ f ⁻¹ᵁ U j := hVj.trans (hWU j)
        let hUk : V ≤ f ⁻¹ᵁ U k := hVk.trans (hWU k)
        let Uijk : X.Opens := U i ⊓ U j ⊓ U k
        have hVijk : V ≤ f ⁻¹ᵁ Uijk := le_inf (le_inf hUi hUj) hUk
        have h1 : Uijk ≤ U i := inf_le_left.trans inf_le_left
        have h2 : Uijk ≤ U j := inf_le_left.trans inf_le_right
        have h3 : Uijk ≤ U k := inf_le_right
        let hWjk : W j ⊓ W k ≤ f ⁻¹ᵁ (U j ⊓ U k) :=
          le_inf (inf_le_left.trans (hWU j)) (inf_le_right.trans (hWU k))
        let hWij : W i ⊓ W j ≤ f ⁻¹ᵁ (U i ⊓ U j) :=
          le_inf (inf_le_left.trans (hWU i)) (inf_le_right.trans (hWU j))
        let hWik : W i ⊓ W k ≤ f ⁻¹ᵁ (U i ⊓ U k) :=
          le_inf (inf_le_left.trans (hWU i)) (inf_le_right.trans (hWU k))
        change resRing (le_inf hVj hVk)
            ((((tQ j).res inf_le_left).transUnit ((tQ k).res inf_le_right)).val *
              pullRing f hWjk
                ((((tL k).res inf_le_right).transUnit ((tL j).res inf_le_left)).val *
                 (((tL' j).res inf_le_left).transUnit ((tL' k).res inf_le_right)).val)) *
          resRing (le_inf hVi hVj)
            ((((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)).val *
              pullRing f hWij
                ((((tL j).res inf_le_right).transUnit ((tL i).res inf_le_left)).val *
                 (((tL' i).res inf_le_left).transUnit ((tL' j).res inf_le_right)).val)) =
          resRing (le_inf hVi hVk)
            ((((tQ i).res inf_le_left).transUnit ((tQ k).res inf_le_right)).val *
              pullRing f hWik
                ((((tL k).res inf_le_right).transUnit ((tL i).res inf_le_left)).val *
                 (((tL' i).res inf_le_left).transUnit ((tL' k).res inf_le_right)).val))
        simp only [map_mul,
          ← pullRing_res f (le_inf h2 h3) (le_inf hVj hVk) hWjk hVijk,
          ← pullRing_res f (le_inf h1 h2) (le_inf hVi hVj) hWij hVijk,
          ← pullRing_res f (le_inf h1 h3) (le_inf hVi hVk) hWik hVijk]
        have hQ3 := tr3 hVi hVj hVk (tQ i) (tQ j) (tQ k)
        have hL3 := congrArg (pullRing f hVijk) (tr3' h1 h2 h3 (tL i) (tL j) (tL k))
        have hL'3 := congrArg (pullRing f hVijk) (tr3 h1 h2 h3 (tL' i) (tL' j) (tL' k))
        simp only [map_mul] at hL3 hL'3
        calc _ = (resRing (le_inf hVj hVk)
                (((tQ j).res inf_le_left).transUnit ((tQ k).res inf_le_right)).val *
              resRing (le_inf hVi hVj)
                (((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)).val) *
            (pullRing f hVijk
                (resRing (le_inf h2 h3)
                  (((tL k).res inf_le_right).transUnit ((tL j).res inf_le_left)).val) *
              pullRing f hVijk
                (resRing (le_inf h1 h2)
                  (((tL j).res inf_le_right).transUnit ((tL i).res inf_le_left)).val)) *
            (pullRing f hVijk
                (resRing (le_inf h2 h3)
                  (((tL' j).res inf_le_left).transUnit ((tL' k).res inf_le_right)).val) *
              pullRing f hVijk
                (resRing (le_inf h1 h2)
                  (((tL' i).res inf_le_left).transUnit ((tL' j).res inf_le_right)).val)) := by ring
          _ = _ := by rw [hQ3, hL3, hL'3]; ring }
  let Q' : T.Modules := cocycleMod C
  have hQ' : IsLineBundle Q' := isLineBundle_cocycleMod C
  let tQ' (t : T) : LocalTriv Q' (W t) := cocycleTriv C t
  let v1 (t : T) : Γ(T, W t) := locP1 D q (tL t) (hWU t) (tQ t)
  let v2 (t : T) : Γ(T, W t) :=
    pullRing f (hWU t) (aX (f.base t)) * locP2 D q (tD t) (hWU t) (tQ t) -
      pullRing f (hWU t) (bX (f.base t)) * locP1 D q (tL t) (hWU t) (tQ t)
  have hrel12 : ∀ t : T,
      pullRing f (hWU t) (secCoord (tL' t) s') * v1 t +
        pullRing f (hWU t) (homCoord (tD t) D.canonicalHom) * v2 t = 0 := fun t => by
    dsimp only [v1, v2]
    rw [hbX (f.base t)]
    simp only [map_add, map_mul]
    linear_combination
      pullRing f (hWU t) (aX (f.base t)) * locP_rel D q (tL t) (tD t) (hWU t) (tQ t)
  have hv1 : ∀ i j : T,
      resRing (inf_le_right : W i ⊓ W j ≤ W j) (v1 j) =
        (C.c i j).val *
          pullRing f (le_inf (inf_le_left.trans (hWU i)) (inf_le_right.trans (hWU j)))
            (((tL' j).res inf_le_right).transUnit ((tL' i).res inf_le_left)).val *
          resRing (inf_le_left : W i ⊓ W j ≤ W i) (v1 i) := fun i j => by
    let hWij : W i ⊓ W j ≤ f ⁻¹ᵁ (U i ⊓ U j) :=
      le_inf (inf_le_left.trans (hWU i)) (inf_le_right.trans (hWU j))
    dsimp only [v1]
    rw [← locP1_res D q (inf_le_right : U i ⊓ U j ≤ U j) (tL j) inf_le_right (hWU j) hWij (tQ j),
      ← locP1_res D q (inf_le_left : U i ⊓ U j ≤ U i) (tL i) inf_le_left (hWU i) hWij (tQ i),
      locP1_change D q ((tL i).res inf_le_left) ((tL j).res inf_le_right) hWij
        ((tQ i).res inf_le_left) ((tQ j).res inf_le_right)]
    change _ = ((((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)).val *
      pullRing f hWij ((((tL j).res inf_le_right).transUnit ((tL i).res inf_le_left)).val *
        (((tL' i).res inf_le_left).transUnit ((tL' j).res inf_le_right)).val)) *
      pullRing f hWij (((tL' j).res inf_le_right).transUnit ((tL' i).res inf_le_left)).val * _
    have h1 : (((tL' i).res (inf_le_left : U i ⊓ U j ≤ U i)).transUnit
          ((tL' j).res inf_le_right)).val *
        (((tL' j).res inf_le_right).transUnit ((tL' i).res inf_le_left)).val = 1 :=
      (((tL' i).res inf_le_left).transUnit ((tL' j).res inf_le_right)).val_inv
    calc _ = (((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)).val *
        pullRing f hWij (((tL j).res inf_le_right).transUnit ((tL i).res inf_le_left)).val *
        locP1 D q ((tL i).res inf_le_left) hWij ((tQ i).res inf_le_left) * 1 := (mul_one _).symm
      _ = _ := by
        rw [← map_one (pullRing f hWij), ← h1]; simp only [map_mul]; ring
  have hv2 : ∀ i j : T,
      resRing (inf_le_right : W i ⊓ W j ≤ W j) (v2 j) =
        (C.c i j).val *
          pullRing f (le_inf (inf_le_left.trans (hWU i)) (inf_le_right.trans (hWU j)))
            (((tD j).res inf_le_right).transUnit ((tD i).res inf_le_left)).val *
          resRing (inf_le_left : W i ⊓ W j ≤ W i) (v2 i) := fun i j => by
    let Uij : X.Opens := U i ⊓ U j
    let hWij : W i ⊓ W j ≤ f ⁻¹ᵁ Uij :=
      le_inf (inf_le_left.trans (hWU i)) (inf_le_right.trans (hWU j))
    let tLi := (tL i).res (inf_le_left : Uij ≤ U i)
    let tLj := (tL j).res (inf_le_right : Uij ≤ U j)
    let tL'i := (tL' i).res (inf_le_left : Uij ≤ U i)
    let tL'j := (tL' j).res (inf_le_right : Uij ≤ U j)
    let tDi := (tD i).res (inf_le_left : Uij ≤ U i)
    let tDj := (tD j).res (inf_le_right : Uij ≤ U j)
    let uL := (tLj.transUnit tLi).val
    let uL' := (tL'i.transUnit tL'j).val
    let uD := (tDj.transUnit tDi).val
    let ai := resRing (inf_le_left : Uij ≤ U i) (aX (f.base i))
    let bi := resRing (inf_le_left : Uij ≤ U i) (bX (f.base i))
    let aj := resRing (inf_le_right : Uij ≤ U j) (aX (f.base j))
    let bj := resRing (inf_le_right : Uij ≤ U j) (bX (f.base j))
    have hai : D.ι.app Uij (uL' * ai * uL) = (phiUnit D φ tLj tL'j).val := by
      have hn := ConcreteCategory.congr_hom
        (D.ι.naturality (homOfLE (inf_le_left : Uij ≤ U i)).op) (aX (f.base i))
      change D.ι.app Uij ai = resRing _ (D.ι.app (U i) (aX (f.base i))) at hn
      rw [map_mul, map_mul, hn, haX, ← phiUnit_res, phiUnit_change_triv D φ tLi tLj tL'i tL'j]
    have hbi : secCoord tL'j s' =
        (uL' * ai * uL) * secCoord tLj s + (uL' * bi * uD) * homCoord tDj D.canonicalHom := by
      have hs : secCoord tLi s = uL * secCoord tLj s := secCoord_change tLj tLi s
      have hs' : secCoord tL'j s' = uL' * secCoord tL'i s' := secCoord_change tL'i tL'j s'
      have hfD : homCoord tDi D.canonicalHom = uD * homCoord tDj D.canonicalHom :=
        homCoord_change tDj tDi D.canonicalHom
      have hb' := congrArg (resRing (inf_le_left : Uij ≤ U i)) (hbX (f.base i))
      simp only [map_add, map_mul, ← secCoord_res, ← homCoord_res] at hb'
      rw [hs', hb', hs, hfD]; ring
    have haj : D.ι.app Uij aj = (phiUnit D φ tLj tL'j).val := by
      have hn := ConcreteCategory.congr_hom
        (D.ι.naturality (homOfLE (inf_le_right : Uij ≤ U j)).op) (aX (f.base j))
      change D.ι.app Uij aj = resRing _ (D.ι.app (U j) (aX (f.base j))) at hn
      rw [hn, haX, ← phiUnit_res]
    have hbj : secCoord tL'j s' = aj * secCoord tLj s + bj * homCoord tDj D.canonicalHom := by
      have hb' := congrArg (resRing (inf_le_right : Uij ≤ U j)) (hbX (f.base j))
      simpa only [map_add, map_mul, ← secCoord_res, ← homCoord_res] using hb'
    obtain ⟨c, haj_eq, hbj_eq⟩ := phiUnit_lift_unique D s s' φ tLj tL'j tDj hai hbi haj hbj
    have hrel := locP_rel D q tLj tDj hWij ((tQ j).res inf_le_right)
    dsimp [v2]
    simp only [map_sub, map_mul,
      ← pullRing_res f (inf_le_right : Uij ≤ U j) inf_le_right (hWU j) hWij,
      ← pullRing_res f (inf_le_left : Uij ≤ U i) inf_le_left (hWU i) hWij,
      ← locP2_res D q (inf_le_right : Uij ≤ U j) (tD j) inf_le_right (hWU j) hWij (tQ j),
      ← locP1_res D q (inf_le_right : Uij ≤ U j) (tL j) inf_le_right (hWU j) hWij (tQ j),
      ← locP2_res D q (inf_le_left : Uij ≤ U i) (tD i) inf_le_left (hWU i) hWij (tQ i),
      ← locP1_res D q (inf_le_left : Uij ≤ U i) (tL i) inf_le_left (hWU i) hWij (tQ i)]
    change pullRing f hWij aj * locP2 D q tDj hWij ((tQ j).res inf_le_right) -
        pullRing f hWij bj * locP1 D q tLj hWij ((tQ j).res inf_le_right) =
      ((((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)).val *
        pullRing f hWij (uL * uL')) * pullRing f hWij uD * _
    have hstep : pullRing f hWij aj * locP2 D q tDj hWij ((tQ j).res inf_le_right) -
        pullRing f hWij bj * locP1 D q tLj hWij ((tQ j).res inf_le_right) =
      pullRing f hWij (uL' * ai * uL) * locP2 D q tDj hWij ((tQ j).res inf_le_right) -
        pullRing f hWij (uL' * bi * uD) * locP1 D q tLj hWij ((tQ j).res inf_le_right) := by
      rw [haj_eq, hbj_eq]; simp only [map_add, map_sub, map_mul]
      linear_combination pullRing f hWij c * hrel
    rw [hstep,
      locP2_change D q tDi tDj hWij ((tQ i).res inf_le_left) ((tQ j).res inf_le_right),
      locP1_change D q tLi tLj hWij ((tQ i).res inf_le_left) ((tQ j).res inf_le_right)]
    simp only [map_mul]; ring
  obtain ⟨q', hq'⟩ := mkCocycleKoszulQuot D hL' s' f C U hWU tL' tD v1 v2 hrel12 hv1 hv2
  have hp1 : ∀ t, locP1 D q' (tL' t) (hWU t) (tQ' t) = locP1 D q (tL t) (hWU t) (tQ t) :=
    fun t => (hq' t).1
  have hp2 : ∀ (t : T) (a b : Γ(X, U t)),
      D.ι.app (U t) a = (phiUnit D φ (tL t) (tL' t)).val →
      secCoord (tL' t) s' = a * secCoord (tL t) s + b * homCoord (tD t) D.canonicalHom →
      locP2 D q' (tD t) (hWU t) (tQ' t) =
        pullRing f (hWU t) a * locP2 D q (tD t) (hWU t) (tQ t) -
          pullRing f (hWU t) b * locP1 D q (tL t) (hWU t) (tQ t) := by
    intro t a b ha hb
    have h0 : locP2 D q' (tD t) (hWU t) (tQ' t) = v2 t := (hq' t).2
    rw [h0]; dsimp [v2]
    obtain ⟨c, rfl, rfl⟩ := phiUnit_lift_unique D s s' φ (tL t) (tL' t) (tD t)
      (haX (f.base t)) (hbX (f.base t)) ha hb
    simp only [map_add, map_sub, map_mul]
    linear_combination -pullRing f (hWU t) c * locP_rel D q (tL t) (tD t) (hWU t) (tQ t)
  have hB : IsTwist D s s' φ f Q q Q' q' := ⟨{
    ι := T, U := U, affU := fun t => hAffU (f.base t), W := W, cov := hcovW, hW := hWU
    tL := tL, tL' := tL', tD := tD, tQ := tQ, tQ' := tQ'
    cocycle := fun i j => cocycleTriv_transUnit C i j
    p1_eq := hp1, p2_eq := hp2 }⟩
  have hEpi' : Epi q' := by
    -- Cover `T` by affine sub-opens of `W t` and invert `(p₁, p₂) ↦ (p'₁, p'₂)`.
    have hpt : ∀ z : T, ∃ (t : T) (V : T.Opens), z ∈ V ∧ IsAffineOpen V ∧ V ≤ W t := fun z => by
      rcases Opens.mem_iSup.mp (hcovW trivial : z ∈ _) with ⟨t, hzt⟩
      obtain ⟨V, hAffV, hzV, hle⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hzt
      exact ⟨t, V, hzV, hAffV, hle⟩
    choose tz Vz hzV hAffV hVW using hpt
    refine epi_of_local_cancel q' Vz (fun z _ => Opens.mem_iSup.mpr ⟨z, hzV z⟩)
      fun z Z α β hαβ V' hV' n => ?_
    let t := tz z
    let V := Vz z
    have hVU : V ≤ f ⁻¹ᵁ U t := (hVW z).trans (hWU t)
    let τQ := (tQ t).res (hVW z)
    let τQ' := (tQ' t).res (hVW z)
    obtain ⟨c₁, c₂, hc⟩ :=
      (epi_koszulQuot_iff D hL hQ q).mp hq (U t) (tL t) (tD t) V (hAffV z) hVU τQ
    have hrelV := locP_rel D q (tL t) (tD t) hVU τQ
    have hp1V : locP1 D q' (tL' t) hVU τQ' = locP1 D q (tL t) hVU τQ := by
      have r1 := locP1_res D q' le_rfl (tL' t) (hVW z) (hWU t) hVU (tQ' t)
      have r2 := locP1_res D q le_rfl (tL t) (hVW z) (hWU t) hVU (tQ t)
      simp only [LocalTriv.res_refl] at r1 r2
      exact r1.trans ((congrArg (resRing (hVW z)) (hp1 t)).trans r2.symm)
    have hp2V : locP2 D q' (tD t) hVU τQ' =
        pullRing f hVU (aX (f.base t)) * locP2 D q (tD t) hVU τQ -
          pullRing f hVU (bX (f.base t)) * locP1 D q (tL t) hVU τQ := by
      have hr := locP2_res D q' le_rfl (tD t) (hVW z) (hWU t) hVU (tQ' t)
      have s2 := locP2_res D q le_rfl (tD t) (hVW z) (hWU t) hVU (tQ t)
      have s1 := locP1_res D q le_rfl (tL t) (hVW z) (hWU t) hVU (tQ t)
      simp only [LocalTriv.res_refl] at hr s2 s1
      exact hr.trans (by
        rw [hp2 t _ _ (haX (f.base t)) (hbX (f.base t)), map_sub, map_mul, map_mul,
          ← pullRing_res f le_rfl (hVW z) (hWU t) hVU,
          ← pullRing_res f le_rfl (hVW z) (hWU t) hVU, resRing_id, resRing_id, ← s2, ← s1])
    have ha'V := congrArg (pullRing f hVU) (ha'X (f.base t))
    simp only [map_add, map_mul, map_one] at ha'V
    have hp2_inv : locP2 D q (tD t) hVU τQ =
        (pullRing f hVU (a'X (f.base t)) * pullRing f hVU (bX (f.base t)) -
          pullRing f hVU (hX (f.base t)) * pullRing f hVU (secCoord (tL t) s)) *
          locP1 D q' (tL' t) hVU τQ' +
        pullRing f hVU (a'X (f.base t)) * locP2 D q' (tD t) hVU τQ' := by
      rw [hp1V, hp2V]
      linear_combination -locP2 D q (tD t) hVU τQ * ha'V +
        pullRing f hVU (hX (f.base t)) * hrelV
    let d₁ := c₁ + c₂ * (pullRing f hVU (a'X (f.base t)) * pullRing f hVU (bX (f.base t)) -
      pullRing f hVU (hX (f.base t)) * pullRing f hVU (secCoord (tL t) s))
    let d₂ := c₂ * pullRing f hVU (a'X (f.base t))
    have hd : d₁ * locP1 D q' (tL' t) hVU τQ' + d₂ * locP2 D q' (tD t) hVU τQ' = 1 := by
      rw [← hc, hp2_inv, ← hp1V]; dsimp [d₁, d₂]; ring
    rcases quotAdj_comp D q' α with ⟨ha1, ha2⟩
    rcases quotAdj_comp D q' β with ⟨hb1, hb2⟩
    have he1 : α.app V (resMod Q' hVU (pushApp (quotAdj1 D q') (U t) (tL' t).gen)) =
        β.app V (resMod Q' hVU (pushApp (quotAdj1 D q') (U t) (tL' t).gen)) := by
      rw [hom_res α hVU, hom_res β hVU]
      have hq1 : quotAdj1 D q' ≫ (Scheme.Modules.pushforward f).map α =
          quotAdj1 D q' ≫ (Scheme.Modules.pushforward f).map β := by rw [← ha1, ← hb1, hαβ]
      exact congrArg (resMod Z hVU) (ConcreteCategory.congr_hom
        (congrArg (fun k : L' ⟶ (Scheme.Modules.pushforward f).obj Z => k.app (U t)) hq1)
        (tL' t).gen)
    have he2 : α.app V (resMod Q' hVU (pushApp (quotAdj2 D q') (U t) (tD t).gen)) =
        β.app V (resMod Q' hVU (pushApp (quotAdj2 D q') (U t) (tD t).gen)) := by
      rw [hom_res α hVU, hom_res β hVU]
      have hq2 : quotAdj2 D q' ≫ (Scheme.Modules.pushforward f).map α =
          quotAdj2 D q' ≫ (Scheme.Modules.pushforward f).map β := by rw [← ha2, ← hb2, hαβ]
      exact congrArg (resMod Z hVU) (ConcreteCategory.congr_hom
        (congrArg (fun k : D.lineBundle ⟶ (Scheme.Modules.pushforward f).obj Z => k.app (U t)) hq2)
        (tD t).gen)
    have hgen : τQ'.gen =
        d₁ • resMod Q' hVU (pushApp (quotAdj1 D q') (U t) (tL' t).gen) +
        d₂ • resMod Q' hVU (pushApp (quotAdj2 D q') (U t) (tD t).gen) := by
      rw [← τQ'.smul_coord_self (resMod Q' hVU (pushApp (quotAdj1 D q') (U t) (tL' t).gen)),
        ← τQ'.smul_coord_self (resMod Q' hVU (pushApp (quotAdj2 D q') (U t) (tD t).gen)),
        smul_smul, smul_smul, ← add_smul]
      dsimp only [locP1, locP2] at hd; rw [hd, one_smul]
    have hgαβ : α.app V τQ'.gen = β.app V τQ'.gen := by
      rw [hgen, map_add, map_add, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
        Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, he1, he2]
    rw [← τQ'.smul_coord hV' n, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      hom_res α hV', hom_res β hV', hgαβ]
  exact ⟨Q', hQ', q', hEpi', hB⟩

/-- Canonical `X`-morphism `Y(L, s) ⟶ Y(L', s')` induced by `φ : (L|_D, s|_D) ≅ (L'|_D, s'|_D)`. -/
private noncomputable def canonHom {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (hL : IsLineBundle L) (hL' : IsLineBundle L')
    (s : L.sections) (s' : L'.sections)
    (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
    (Y : RelativeProjSym (koszulCoker D L s))
    (Y' : RelativeProjSym (koszulCoker D L' s')) :
    { g : Y.scheme ⟶ Y'.scheme // ∃ h : g ≫ Y'.π = Y.π,
        IsTwist D s s' φ Y.π Y.twistingSheaf Y.tautQuot
          ((Scheme.Modules.pullback g).obj Y'.twistingSheaf)
          (pullbackQuotHom Y'.tautQuot g h) } := by
  have hex := exists_isTwist D hL hL' s s' φ hφ Y.π Y.twistingSheaf
    Y.isLineBundle_twistingSheaf Y.tautQuot Y.epi_tautQuot
  let Q' := hex.choose
  have hQ' := hex.choose_spec.choose
  let q' := hex.choose_spec.choose_spec.choose
  have hq' := hex.choose_spec.choose_spec.choose_spec.choose
  have hB := hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hlift := Y'.existsUnique_lift Y.scheme Y.π Q' hQ' q' hq'
  refine ⟨hlift.choose, ?_⟩
  rcases hlift.choose_spec.1 with ⟨hg, α, hα⟩
  refine ⟨hg, ?_⟩
  have hB' := isTwist_ofIso hB (Iso.refl Y.twistingSheaf) α.symm
  have heq1 : Y.tautQuot ≫ (Iso.refl Y.twistingSheaf).hom = Y.tautQuot := Category.comp_id _
  have heq2 : q' ≫ α.symm.hom = pullbackQuotHom Y'.tautQuot hlift.choose hg :=
    (congrArg (· ≫ α.symm.hom) hα.symm).trans
      (by rw [Iso.symm_hom, Category.assoc, α.hom_inv_id, Category.comp_id])
  rwa [heq1, heq2] at hB'

private lemma canonHom_eq {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L L' : X.Modules} (hL : IsLineBundle L) (hL' : IsLineBundle L')
    (s : L.sections) (s' : L'.sections)
    (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
    (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
    (Y : RelativeProjSym (koszulCoker D L s))
    (Y' : RelativeProjSym (koszulCoker D L' s'))
    (g : Y.scheme ⟶ Y'.scheme) (hg : g ≫ Y'.π = Y.π)
    (hBg : IsTwist D s s' φ Y.π Y.twistingSheaf Y.tautQuot
      ((Scheme.Modules.pullback g).obj Y'.twistingSheaf) (pullbackQuotHom Y'.tautQuot g hg)) :
    (canonHom D hL hL' s s' φ hφ Y Y').1 = g := by
  let c := canonHom D hL hL' s s' φ hφ Y Y'
  rcases c.2 with ⟨hc, hBc⟩
  obtain ⟨α, hα⟩ := isTwist_unique hL' hφ hBg hBc
  have : Epi Y'.tautQuot := Y'.epi_tautQuot
  exact (Y'.existsUnique_lift Y.scheme Y.π ((Scheme.Modules.pullback c.1).obj Y'.twistingSheaf)
    (isLineBundle_pullback c.1 Y'.isLineBundle_twistingSheaf)
    (pullbackQuotHom Y'.tautQuot c.1 hc) (epi_pullbackQuotHom Y'.tautQuot c.1 hc)).unique
    ⟨hc, Iso.refl _, Category.comp_id _⟩ ⟨hg, α, hα⟩

private lemma canonHom_id {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    (Y : RelativeProjSym (koszulCoker D L s)) :
    (canonHom D hL hL s s (Iso.refl _) (Category.comp_id _) Y Y).1 = 𝟙 Y.scheme := by
  refine canonHom_eq D hL hL s s (Iso.refl _) (Category.comp_id _) Y Y
    (𝟙 Y.scheme) (Category.id_comp Y.π) ?_
  obtain ⟨α, hα⟩ := pullbackQuotHom_id_iso D hL Y.isLineBundle_twistingSheaf Y.tautQuot
  have hB := isTwist_ofIso
    (isTwist_refl D hL s Y.π Y.twistingSheaf Y.isLineBundle_twistingSheaf Y.tautQuot)
    (Iso.refl _) α.symm
  have heq : Y.tautQuot ≫ α.symm.hom =
      pullbackQuotHom Y.tautQuot (𝟙 Y.scheme) (Category.id_comp Y.π) :=
    (congrArg (· ≫ α.symm.hom) hα.symm).trans
      (by rw [Iso.symm_hom, Category.assoc, α.hom_inv_id, Category.comp_id])
  rw [Iso.refl_hom, Category.comp_id, heq] at hB; exact hB

private lemma canonHom_comp {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L₁ L₂ L₃ : X.Modules}
    (hL₁ : IsLineBundle L₁) (hL₂ : IsLineBundle L₂) (hL₃ : IsLineBundle L₃)
    (s₁ : L₁.sections) (s₂ : L₂.sections) (s₃ : L₃.sections)
    (φ₁ : restrictToDivisor D L₁ ≅ restrictToDivisor D L₂)
    (φ₂ : restrictToDivisor D L₂ ≅ restrictToDivisor D L₃)
    (hφ₁ : restrictSection D s₁ ≫ φ₁.hom = restrictSection D s₂)
    (hφ₂ : restrictSection D s₂ ≫ φ₂.hom = restrictSection D s₃)
    (hφ₁₂ : restrictSection D s₁ ≫ (φ₁ ≪≫ φ₂).hom = restrictSection D s₃)
    (Y₁ : RelativeProjSym (koszulCoker D L₁ s₁))
    (Y₂ : RelativeProjSym (koszulCoker D L₂ s₂))
    (Y₃ : RelativeProjSym (koszulCoker D L₃ s₃)) :
    (canonHom D hL₁ hL₃ s₁ s₃ (φ₁ ≪≫ φ₂) hφ₁₂ Y₁ Y₃).1 =
      (canonHom D hL₁ hL₂ s₁ s₂ φ₁ hφ₁ Y₁ Y₂).1 ≫
        (canonHom D hL₂ hL₃ s₂ s₃ φ₂ hφ₂ Y₂ Y₃).1 := by
  let g₁ := canonHom D hL₁ hL₂ s₁ s₂ φ₁ hφ₁ Y₁ Y₂
  let g₂ := canonHom D hL₂ hL₃ s₂ s₃ φ₂ hφ₂ Y₂ Y₃
  rcases g₁.2 with ⟨hg₁, hB₁⟩
  rcases g₂.2 with ⟨hg₂, hB₂⟩
  have hg₁₂ : (g₁.1 ≫ g₂.1) ≫ Y₃.π = Y₁.π := by rw [Category.assoc, hg₂, hg₁]
  refine canonHom_eq D hL₁ hL₃ s₁ s₃ (φ₁ ≪≫ φ₂) hφ₁₂ Y₁ Y₃ (g₁.1 ≫ g₂.1) hg₁₂ ?_
  have hB₂' := isTwist_pullback hB₂ g₁.1 hg₁
  have hB₁₃ := isTwist_trans hφ₁ hφ₂ hB₁ hB₂'
  obtain ⟨α, hα⟩ := pullbackQuotHom_comp_iso D hL₃ Y₃.isLineBundle_twistingSheaf Y₃.tautQuot
    g₁.1 g₂.1 hg₂ hg₁
  have hB := isTwist_ofIso hB₁₃ (Iso.refl _) α.symm
  have heq : pullbackQuotHom (pullbackQuotHom Y₃.tautQuot g₂.1 hg₂) g₁.1 hg₁ ≫ α.symm.hom =
      pullbackQuotHom Y₃.tautQuot (g₁.1 ≫ g₂.1) hg₁₂ := by
    rw [← hα, Iso.symm_hom, Category.assoc, α.hom_inv_id, Category.comp_id]
  rw [Iso.refl_hom, Category.comp_id, heq] at hB; exact hB

private theorem main_part2 (X : Scheme.{u}) (D : EffectiveCartierDivisor X) :
    ∃ canonIso :
      ∀ {L L' : X.Modules} (_ : IsLineBundle L) (_ : IsLineBundle L')
        (s : L.sections) (s' : L'.sections)
        (φ : restrictToDivisor D L ≅ restrictToDivisor D L'),
        restrictSection D s ≫ φ.hom = restrictSection D s' →
        ∀ (Y : RelativeProjSym (koszulCoker D L s))
          (Y' : RelativeProjSym (koszulCoker D L' s')),
          Y.scheme ≅ Y'.scheme,
      (∀ {L L' : X.Modules} (hL : IsLineBundle L) (hL' : IsLineBundle L')
          (s : L.sections) (s' : L'.sections)
          (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
          (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
          (Y : RelativeProjSym (koszulCoker D L s))
          (Y' : RelativeProjSym (koszulCoker D L' s')),
          (canonIso hL hL' s s' φ hφ Y Y').hom ≫ Y'.π = Y.π) ∧
      (∀ {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
          (Y : RelativeProjSym (koszulCoker D L s)),
          canonIso hL hL s s (Iso.refl _) (Category.comp_id _) Y Y = Iso.refl Y.scheme) ∧
      (∀ {L₁ L₂ L₃ : X.Modules}
          (hL₁ : IsLineBundle L₁) (hL₂ : IsLineBundle L₂) (hL₃ : IsLineBundle L₃)
          (s₁ : L₁.sections) (s₂ : L₂.sections) (s₃ : L₃.sections)
          (φ₁ : restrictToDivisor D L₁ ≅ restrictToDivisor D L₂)
          (φ₂ : restrictToDivisor D L₂ ≅ restrictToDivisor D L₃)
          (hφ₁ : restrictSection D s₁ ≫ φ₁.hom = restrictSection D s₂)
          (hφ₂ : restrictSection D s₂ ≫ φ₂.hom = restrictSection D s₃)
          (hφ₁₂ : restrictSection D s₁ ≫ (φ₁ ≪≫ φ₂).hom = restrictSection D s₃)
          (Y₁ : RelativeProjSym (koszulCoker D L₁ s₁))
          (Y₂ : RelativeProjSym (koszulCoker D L₂ s₂))
          (Y₃ : RelativeProjSym (koszulCoker D L₃ s₃)),
          canonIso hL₁ hL₃ s₁ s₃ (φ₁ ≪≫ φ₂) hφ₁₂ Y₁ Y₃ =
            canonIso hL₁ hL₂ s₁ s₂ φ₁ hφ₁ Y₁ Y₂ ≪≫ canonIso hL₂ hL₃ s₂ s₃ φ₂ hφ₂ Y₂ Y₃) := by
  let mkIso {L L' : X.Modules} (hL : IsLineBundle L) (hL' : IsLineBundle L')
      (s : L.sections) (s' : L'.sections)
      (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
      (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
      (Y : RelativeProjSym (koszulCoker D L s))
      (Y' : RelativeProjSym (koszulCoker D L' s')) : Y.scheme ≅ Y'.scheme :=
    have hφ' : restrictSection D s' ≫ φ.symm.hom = restrictSection D s := by
      rw [← hφ, Iso.symm_hom, Category.assoc, φ.hom_inv_id, Category.comp_id]
    have hself : ∀ {M : X.Modules} (hM : IsLineBundle M) (t : M.sections)
        (ψ : restrictToDivisor D M ≅ restrictToDivisor D M)
        (hψ : restrictSection D t ≫ ψ.hom = restrictSection D t)
        (hψe : ψ = Iso.refl _) (Z : RelativeProjSym (koszulCoker D M t)),
        (canonHom D hM hM t t ψ hψ Z Z).1 = 𝟙 Z.scheme := by
      rintro M hM t _ hψ rfl Z; exact canonHom_id D hM t Z
    { hom := (canonHom D hL hL' s s' φ hφ Y Y').1
      inv := (canonHom D hL' hL s' s φ.symm hφ' Y' Y).1
      hom_inv_id := by
        rw [← canonHom_comp D hL hL' hL s s' s φ φ.symm hφ hφ'
          (by simp only [Iso.self_symm_id, Iso.refl_hom, Category.comp_id]) Y Y' Y]
        exact hself hL s (φ ≪≫ φ.symm) _ (Iso.self_symm_id φ) Y
      inv_hom_id := by
        rw [← canonHom_comp D hL' hL hL' s' s s' φ.symm φ hφ' hφ
          (by simp only [Iso.symm_self_id, Iso.refl_hom, Category.comp_id]) Y' Y Y']
        exact hself hL' s' (φ.symm ≪≫ φ) _ (Iso.symm_self_id φ) Y' }
  refine ⟨mkIso,
    fun hL hL' s s' φ hφ Y Y' => (canonHom D hL hL' s s' φ hφ Y Y').2.choose,
    fun hL s Y => Iso.ext (canonHom_id D hL s Y),
    fun hL₁ hL₂ hL₃ s₁ s₂ s₃ φ₁ φ₂ hφ₁ hφ₂ hφ₁₂ Y₁ Y₂ Y₃ =>
      Iso.ext (canonHom_comp D hL₁ hL₂ hL₃ s₁ s₂ s₃ φ₁ φ₂ hφ₁ hφ₂ hφ₁₂ Y₁ Y₂ Y₃)⟩


/-! ### Universal existence of the relative `Proj` of `Sym(koszulCoker D L s)` -/

/-- A section `r ∈ Γ(T, U)` restricts to a unit on its basic open `T.basicOpen r ≤ U`. -/
private lemma isUnit_res_basicOpen {T : Scheme.{u}} {U : T.Opens} (r : Γ(T, U)) :
    IsUnit (resRing (T.basicOpen_le r) r) := by
  let B : T.Opens := T.basicOpen r
  have hloc : ∀ x : B, ∃ (V : T.Opens) (hVB : V ≤ B), x.1 ∈ V ∧
      ∃ v : Γ(T, V), v * resRing (hVB.trans (T.basicOpen_le r)) r = 1 := by
    intro ⟨x, hxB⟩
    have hxU : x ∈ U := T.basicOpen_le r hxB
    have hu : IsUnit (T.presheaf.germ U x hxU r) := (T.mem_basicOpen r x hxU).mp hxB
    obtain ⟨v₀, hv₀⟩ := hu.exists_left_inv
    obtain ⟨V₁, hxV₁, s₁, hs₁⟩ := T.presheaf.exists_germ_eq (x := x) v₀
    let V₂ : T.Opens := V₁ ⊓ B
    have hxV₂ : x ∈ V₂ := ⟨hxV₁, hxB⟩
    have hge : T.presheaf.germ V₂ x hxV₂
        (resRing inf_le_left s₁ * resRing (inf_le_right.trans (T.basicOpen_le r)) r) =
        T.presheaf.germ V₂ x hxV₂ 1 := by
      rw [map_mul, map_one,
        T.presheaf.germ_res_apply (homOfLE (inf_le_left : V₂ ≤ V₁)) x hxV₂ s₁,
        T.presheaf.germ_res_apply (homOfLE (inf_le_right.trans (T.basicOpen_le r) : V₂ ≤ U))
          x hxV₂ r, hs₁, hv₀]
    obtain ⟨V₃, hxV₃, iL, iR, heq⟩ := T.presheaf.germ_eq x hxV₂ hxV₂ _ _ hge
    have hV₃B : V₃ ≤ B := (leOfHom iL).trans inf_le_right
    refine ⟨V₃, hV₃B, hxV₃, resRing ((leOfHom iL).trans inf_le_left) s₁, ?_⟩
    have hone : (T.presheaf.map iR.op) (1 : Γ(T, V₂)) = 1 := map_one _
    rw [← hone, ← heq]
    have hiLR : iL = iR := Subsingleton.elim _ _
    subst hiLR
    change _ = resRing (leOfHom iL) (resRing inf_le_left s₁ * resRing _ r)
    rw [map_mul, resRing_comp, resRing_comp]
  choose V hVB hxV hv using hloc
  choose v hvr using hv
  obtain ⟨invB, hinvB, -⟩ := module_gluing (structModule T) V B hVB
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) v fun i j => by
      let Vij : T.Opens := V i ⊓ V j
      let rV : Γ(T, Vij) := resRing ((inf_le_left.trans (hVB i)).trans (T.basicOpen_le r)) r
      have hi : resRing (inf_le_left : Vij ≤ V i) (v i) * rV = 1 := by
        simpa only [rV, map_mul, resRing_comp, map_one] using
          congrArg (resRing (inf_le_left : Vij ≤ V i)) (hvr i)
      have hj : resRing (inf_le_right : Vij ≤ V j) (v j) * rV = 1 := by
        simpa only [rV, map_mul, resRing_comp, map_one] using
          congrArg (resRing (inf_le_right : Vij ≤ V j)) (hvr j)
      calc resRing inf_le_left (v i)
          = resRing inf_le_left (v i) * (rV * resRing inf_le_right (v j)) := by
              rw [mul_comm rV, hj, mul_one]
        _ = (resRing inf_le_left (v i) * rV) * resRing inf_le_right (v j) := (mul_assoc _ _ _).symm
        _ = resRing inf_le_right (v j) := by rw [hi, one_mul]
  refine IsUnit.of_mul_eq_one invB ?_
  refine module_section_ext (structModule T) V B
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩) fun i => ?_
  let invB' : Γ(T, B) := invB
  change resRing inf_le_left (resRing (T.basicOpen_le r) r * invB') = resRing inf_le_left 1
  have hle : B ⊓ V i ≤ V i := inf_le_right
  have heq : resRing (inf_le_left : B ⊓ V i ≤ B) invB = resRing hle (v i) := by
    have h0 := congrArg (resRing hle) (hinvB i)
    exact (resRing_comp hle (hVB i) invB).symm.trans h0
  rw [map_mul, map_one, heq, resRing_comp, mul_comm,
    ← resRing_comp hle ((hVB i).trans (T.basicOpen_le r)), ← map_mul, hvr i, map_one]

/-- Small (`Type u`) representative of a line-bundle quotient of `f^*(koszulCoker D L s)`. -/
private structure SmallQuot {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (f : T ⟶ X) : Type u where
  C : Cocycle T T
  q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ cocycleMod C
  epi : Epi q

private def SmallQuotRel {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (f : T ⟶ X) (a b : SmallQuot D L s f) : Prop :=
  ∃ α : cocycleMod a.C ≅ cocycleMod b.C, a.q ≫ α.hom = b.q

private lemma smallQuotRel_equiv {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (f : T ⟶ X) :
    Equivalence (SmallQuotRel D L s f) where
  refl a := ⟨Iso.refl _, Category.comp_id _⟩
  symm := fun ⟨α, hα⟩ => ⟨α.symm, by
    rw [← hα, Iso.symm_hom, Category.assoc, α.hom_inv_id, Category.comp_id]⟩
  trans := fun ⟨α, hα⟩ ⟨β, hβ⟩ => ⟨α ≪≫ β, by rw [Iso.trans_hom, ← Category.assoc, hα, hβ]⟩

private noncomputable def smallQuotSetoid {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (f : T ⟶ X) : Setoid (SmallQuot D L s f) :=
  ⟨SmallQuotRel D L s f, smallQuotRel_equiv D L s f⟩

/-- Shrink any line-bundle quotient `(Q, hQ, q, hq)` over `f : T ⟶ X` to `SmallQuot D L s f`. -/
private noncomputable def toSmallQuot {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (f : T ⟶ X)
    (Q : T.Modules) (hQ : IsLineBundle Q)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) (hq : Epi q) :
    { a : SmallQuot D L s f // ∃ α : Q ≅ cocycleMod a.C, q ≫ α.hom = a.q } := by
  choose V htV htQ using (isLineBundle_iff_localTriv Q).mp hQ
  let tQ (t : T) := (htQ t).some
  let C : Cocycle T T :=
    { V := V
      cov := fun t _ => Opens.mem_iSup.mpr ⟨t, htV t⟩
      c := fun i j => ((tQ i).res inf_le_left).transUnit ((tQ j).res inf_le_right)
      refl := fun i => by rw [LocalTriv.transUnit_refl]; rfl
      trans := fun i j k {_} hi hj hk => by
        exact LocalTriv.transUnit_cocycle (tQ i) (tQ j) (tQ k) hi hj hk }
  obtain ⟨α, -⟩ := isoOfMatchingTriv V C.cov tQ (cocycleTriv C)
    (fun i j => (cocycleTriv_transUnit C i j).symm)
  have hEpi : Epi (q ≫ α.hom) := by have := hq; exact epi_comp q α.hom
  exact ⟨⟨C, q ≫ α.hom, hEpi⟩, α, rfl⟩

/-- Presheaf `F : Scheme.{u}ᵒᵖ ⥤ Type u` of pairs `(f : T ⟶ X, [q : f^* E ↠ Q])`. -/
private abbrev KoszulPt {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (T : Scheme.{u}) : Type u :=
  Σ f : T ⟶ X, Quotient (smallQuotSetoid D L s f)

private noncomputable def mkKoszulPt {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (f : T ⟶ X)
    (Q : T.Modules) (hQ : IsLineBundle Q)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) (hq : Epi q) :
    KoszulPt D L s T :=
  ⟨f, Quotient.mk (smallQuotSetoid D L s f) (toSmallQuot D L s f Q hQ q hq).1⟩

private lemma mkKoszulPt_eq_iff {X T : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L : X.Modules} {s : L.sections} {f₁ f₂ : T ⟶ X}
    {Q₁ : T.Modules} (hQ₁ : IsLineBundle Q₁)
    {q₁ : (Scheme.Modules.pullback f₁).obj (koszulCoker D L s) ⟶ Q₁} (hq₁ : Epi q₁)
    {Q₂ : T.Modules} (hQ₂ : IsLineBundle Q₂)
    {q₂ : (Scheme.Modules.pullback f₂).obj (koszulCoker D L s) ⟶ Q₂} (hq₂ : Epi q₂) :
    mkKoszulPt D L s f₁ Q₁ hQ₁ q₁ hq₁ = mkKoszulPt D L s f₂ Q₂ hQ₂ q₂ hq₂ ↔
      ∃ (hf : f₁ = f₂) (α : Q₁ ≅ Q₂),
        (Scheme.Modules.pullbackCongr hf.symm).hom.app (koszulCoker D L s) ≫ q₁ ≫ α.hom = q₂ := by
  constructor
  · intro h
    have hf : f₁ = f₂ := congrArg Sigma.fst h
    subst hf
    have hq : Quotient.mk (smallQuotSetoid D L s f₁) (toSmallQuot D L s f₁ Q₁ hQ₁ q₁ hq₁).1 =
        Quotient.mk (smallQuotSetoid D L s f₁) (toSmallQuot D L s f₁ Q₂ hQ₂ q₂ hq₂).1 :=
      eq_of_heq (Sigma.ext_iff.mp h).2
    rcases Quotient.exact hq with ⟨β, hβ⟩
    rcases (toSmallQuot D L s f₁ Q₁ hQ₁ q₁ hq₁).2 with ⟨α₁, hα₁⟩
    rcases (toSmallQuot D L s f₁ Q₂ hQ₂ q₂ hq₂).2 with ⟨α₂, hα₂⟩
    refine ⟨rfl, α₁ ≪≫ β ≪≫ α₂.symm, ?_⟩
    change 𝟙 _ ≫ q₁ ≫ (α₁.hom ≫ β.hom ≫ α₂.inv) = q₂
    rw [Category.id_comp, ← Category.assoc, hα₁, ← Category.assoc, hβ, ← hα₂,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rintro ⟨rfl, α, hα⟩
    change 𝟙 _ ≫ q₁ ≫ α.hom = q₂ at hα
    rw [Category.id_comp] at hα
    refine Sigma.ext rfl (heq_of_eq (Quotient.sound ?_))
    rcases (toSmallQuot D L s f₁ Q₁ hQ₁ q₁ hq₁).2 with ⟨α₁, hα₁⟩
    rcases (toSmallQuot D L s f₁ Q₂ hQ₂ q₂ hq₂).2 with ⟨α₂, hα₂⟩
    refine ⟨α₁.symm ≪≫ α ≪≫ α₂, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, ← hα₁, ← hα₂, ← hα, Category.assoc,
      Iso.hom_inv_id_assoc]

private noncomputable def koszulPtMap {X S T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (g : S ⟶ T) (p : KoszulPt D L s T) : KoszulPt D L s S :=
  ⟨g ≫ p.1, Quotient.liftOn p.2
    (fun a =>
      have : Epi a.q := a.epi
      (mkKoszulPt D L s (g ≫ p.1) ((Scheme.Modules.pullback g).obj (cocycleMod a.C))
        (isLineBundle_pullback g (isLineBundle_cocycleMod a.C))
        (pullbackQuotHom a.q g rfl) (epi_pullbackQuotHom a.q g rfl)).2)
    (fun a b ⟨α, hα⟩ => by
      have : Epi a.q := a.epi
      have : Epi b.q := b.epi
      have heq : mkKoszulPt D L s (g ≫ p.1) ((Scheme.Modules.pullback g).obj (cocycleMod a.C))
          (isLineBundle_pullback g (isLineBundle_cocycleMod a.C))
          (pullbackQuotHom a.q g rfl) (epi_pullbackQuotHom a.q g rfl) =
        mkKoszulPt D L s (g ≫ p.1) ((Scheme.Modules.pullback g).obj (cocycleMod b.C))
          (isLineBundle_pullback g (isLineBundle_cocycleMod b.C))
          (pullbackQuotHom b.q g rfl) (epi_pullbackQuotHom b.q g rfl) :=
        (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨rfl, (Scheme.Modules.pullback g).mapIso α, by
          change 𝟙 _ ≫ pullbackQuotHom a.q g rfl ≫ (Scheme.Modules.pullback g).map α.hom =
            pullbackQuotHom b.q g rfl
          dsimp [pullbackQuotHom]
          simp only [Category.id_comp, Category.assoc, ← Functor.map_comp, hα]⟩
      exact eq_of_heq (Sigma.ext_iff.mp heq).2)⟩

private lemma koszulPtMap_mk {X S T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) (g : S ⟶ T) (f : T ⟶ X)
    (Q : T.Modules) (hQ : IsLineBundle Q)
    (q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q) (hq : Epi q) :
    have : Epi q := hq
    koszulPtMap D L s g (mkKoszulPt D L s f Q hQ q hq) =
      mkKoszulPt D L s (g ≫ f) ((Scheme.Modules.pullback g).obj Q)
        (isLineBundle_pullback g hQ) (pullbackQuotHom q g rfl) (epi_pullbackQuotHom q g rfl) := by
  have : Epi q := hq
  rcases (toSmallQuot D L s f Q hQ q hq).2 with ⟨α, hα⟩
  let a := (toSmallQuot D L s f Q hQ q hq).1
  have : Epi a.q := a.epi
  exact (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨rfl, ((Scheme.Modules.pullback g).mapIso α).symm, by
    change 𝟙 _ ≫ pullbackQuotHom a.q g rfl ≫ (Scheme.Modules.pullback g).map α.inv =
      pullbackQuotHom q g rfl
    dsimp [pullbackQuotHom]
    rw [Category.id_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← hα, Category.assoc, α.hom_inv_id, Category.comp_id]⟩

private noncomputable def koszulPresheaf {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections) : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := KoszulPt D L s T.unop
  map g := TypeCat.ofHom fun p => koszulPtMap D L s g.unop p
  map_id T := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨f, qv⟩ => ?_
    refine Quotient.inductionOn qv fun a => ?_
    have : Epi a.q := a.epi
    obtain ⟨α, hα⟩ := pullbackQuotHom_id_iso D hL (isLineBundle_cocycleMod a.C) a.q
    have h1 : koszulPtMap D L s (𝟙 T.unop) ⟨f, Quotient.mk _ a⟩ =
        mkKoszulPt D L s (𝟙 T.unop ≫ f) _
          (isLineBundle_pullback (𝟙 T.unop) (isLineBundle_cocycleMod a.C))
          (pullbackQuotHom a.q (𝟙 T.unop) rfl) (epi_pullbackQuotHom a.q (𝟙 T.unop) rfl) := rfl
    have h2 : (⟨f, Quotient.mk _ a⟩ : KoszulPt D L s T.unop) =
        mkKoszulPt D L s f (cocycleMod a.C) (isLineBundle_cocycleMod a.C) a.q a.epi := by
      rcases (toSmallQuot D L s f (cocycleMod a.C) (isLineBundle_cocycleMod a.C) a.q a.epi).2
        with ⟨β, hβ⟩
      exact Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨β, hβ⟩))
    change koszulPtMap D L s (𝟙 T.unop) ⟨f, Quotient.mk _ a⟩ = ⟨f, Quotient.mk _ a⟩
    rw [h1, h2]
    refine (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨Category.id_comp f, α, ?_⟩
    conv_rhs => rw [← hα]
    dsimp [pullbackQuotHom]; simp only [Category.assoc]; congr 1
  map_comp {T₁ T₂ T₃} g₁ g₂ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨f, qv⟩ => ?_
    refine Quotient.inductionOn qv fun a => ?_
    have : Epi a.q := a.epi
    have h1 : koszulPtMap D L s (g₂.unop ≫ g₁.unop) ⟨f, Quotient.mk _ a⟩ =
        mkKoszulPt D L s ((g₂.unop ≫ g₁.unop) ≫ f) _
          (isLineBundle_pullback _ (isLineBundle_cocycleMod a.C))
          (pullbackQuotHom a.q (g₂.unop ≫ g₁.unop) rfl)
          (epi_pullbackQuotHom a.q (g₂.unop ≫ g₁.unop) rfl) := rfl
    have h2 : koszulPtMap D L s g₂.unop (koszulPtMap D L s g₁.unop ⟨f, Quotient.mk _ a⟩) =
        mkKoszulPt D L s (g₂.unop ≫ g₁.unop ≫ f) _
          (isLineBundle_pullback g₂.unop
            (isLineBundle_pullback g₁.unop (isLineBundle_cocycleMod a.C)))
          (pullbackQuotHom (pullbackQuotHom a.q g₁.unop rfl) g₂.unop rfl)
          (by
            have := epi_pullbackQuotHom a.q g₁.unop rfl
            exact epi_pullbackQuotHom _ g₂.unop rfl) :=
      koszulPtMap_mk D L s g₂.unop (g₁.unop ≫ f) _ _ _ _
    change koszulPtMap D L s (g₂.unop ≫ g₁.unop) ⟨f, Quotient.mk _ a⟩ =
      koszulPtMap D L s g₂.unop (koszulPtMap D L s g₁.unop ⟨f, Quotient.mk _ a⟩)
    rw [h1, h2]
    obtain ⟨α, hα⟩ := pullbackQuotHom_comp_iso D hL (isLineBundle_cocycleMod a.C) a.q
      g₂.unop g₁.unop (rfl : g₁.unop ≫ f = g₁.unop ≫ f) rfl
    refine (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨Category.assoc _ _ _, α, ?_⟩
    conv_rhs => rw [← hα]
    dsimp [pullbackQuotHom]; simp only [Category.assoc]; congr 1

/-- On any open `W : S.Opens`, restricting `W.ι.app W r` to `⊤` agrees with `W.topIso.inv r`. -/
private lemma opens_iota_app_self {S : Scheme.{u}} (W : S.Opens)
    (htop : (⊤ : (W : Scheme.{u}).Opens) ≤ W.ι ⁻¹ᵁ W) (r : Γ(S, W)) :
    resRing htop (W.ι.app W r) = W.topIso.inv r := by
  change (S.presheaf.map _ ≫ S.presheaf.map _) r = S.presheaf.map _ r
  exact ConcreteCategory.congr_hom
    ((S.presheaf.map_comp _ _).symm.trans (congrArg S.presheaf.map (Subsingleton.elim _ _))) r

/-- Given an equality `F.map W.ι.op (mk f Q₁ q₁) = F.map W.ι.op (mk f Q₂ q₂)` and trivializations
`t₁₀ : LocalTriv Q₁ W`, `t₂ : LocalTriv Q₂ W`, there is a unique unit `u ∈ Γ(S, W)ˣ` such that
`t₁ := t₁₀.scale u.symm` has identical `(locP1, locP2)` to `t₂` on every `O ≤ W`. -/
private lemma local_unit_of_pt_eq {X S : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L : X.Modules} (hL : IsLineBundle L) {s : L.sections} {f : S ⟶ X}
    {Q₁ : S.Modules} (hQ₁ : IsLineBundle Q₁)
    {q₁ : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q₁} (hq₁ : Epi q₁)
    {Q₂ : S.Modules} (hQ₂ : IsLineBundle Q₂)
    {q₂ : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q₂} (hq₂ : Epi q₂)
    {W : S.Opens}
    (heq : koszulPtMap D L s W.ι (mkKoszulPt D L s f Q₁ hQ₁ q₁ hq₁) =
           koszulPtMap D L s W.ι (mkKoszulPt D L s f Q₂ hQ₂ q₂ hq₂))
    (t₁₀ : LocalTriv Q₁ W) (t₂ : LocalTriv Q₂ W) :
    ∃ t₁ : LocalTriv Q₁ W,
      ∀ (O : S.Opens) (hO : O ≤ W) (U : X.Opens) (tL : LocalTriv L U)
        (tD : LocalTriv D.lineBundle U) (hOU : O ≤ f ⁻¹ᵁ U),
        locP1 D q₁ tL hOU (t₁.res hO) = locP1 D q₂ tL hOU (t₂.res hO) ∧
        locP2 D q₁ tD hOU (t₁.res hO) = locP2 D q₂ tD hOU (t₂.res hO) := by
  have _ := hL
  have : Epi q₁ := hq₁; have : Epi q₂ := hq₂
  rw [koszulPtMap_mk, koszulPtMap_mk] at heq
  have hex0 := (mkKoszulPt_eq_iff _ _ _ _).mp heq
  rcases hex0 with ⟨_, α, hα0⟩
  have hα : pullbackQuotHom q₁ W.ι rfl ≫ α.hom = pullbackQuotHom q₂ W.ι rfl :=
    (Category.id_comp _).symm.trans hα0
  have htop : (⊤ : (W : Scheme.{u}).Opens) ≤ W.ι ⁻¹ᵁ W := fun y _ => y.2
  let p₁ := ((t₁₀.pullback W.ι).1.ofIso α).res htop
  let p₂ := (t₂.pullback W.ι).1.res htop
  let uTop : (Γ((W : Scheme.{u}), ⊤))ˣ := p₁.transUnit p₂
  let u : (Γ(S, W))ˣ := Units.map W.topIso.hom.hom.toMonoidHom uTop
  refine ⟨t₁₀.scale u⁻¹, fun O hO U tL tD hOU => ?_⟩
  have htr : ((t₁₀.res hO).transUnit ((t₁₀.scale u⁻¹).res hO)).val = resRing hO u.val := by
    rw [LocalTriv.transUnit_res]
    change resRing hO (resRing le_rfl u.val * t₁₀.coord le_rfl t₁₀.gen) = resRing hO u.val
    rw [t₁₀.coord_gen_self, mul_one, resRing_id]
  let VO : (W : Scheme.{u}).Opens := W.ι ⁻¹ᵁ O
  have hVOU : VO ≤ (W.ι ≫ f) ⁻¹ᵁ U := fun y hy => hOU hy
  have hVOW : VO ≤ W.ι ⁻¹ᵁ W := fun y _ => y.2
  have hVtop : VO ≤ ⊤ := le_top
  have huVO : resRing hVtop uTop.val = W.ι.app O (resRing hO u.val) := by
    have hn := ConcreteCategory.congr_hom (W.ι.naturality (homOfLE hO).op) u.val
    change W.ι.app O (resRing hO u.val) = resRing hVOW (W.ι.app W u.val) at hn
    rw [hn, ← resRing_comp hVtop htop, opens_iota_app_self W htop]
    have hti : W.topIso.inv u.val = uTop.val := W.topIso.hom_inv_id_apply uTop.val
    rw [hti]
  have htrVO : ((p₁.res hVtop).transUnit (p₂.res hVtop)).val = resRing hVtop uTop.val :=
    LocalTriv.transUnit_res p₁ p₂ hVtop
  have hp1_eq : ((((t₁₀.res hO).pullback W.ι).1.ofIso α).transUnit (p₁.res hVtop)).val = 1 := by
    change p₁.coord hVtop (α.hom.app VO ((t₁₀.res hO).pullback W.ι).1.gen) = 1
    rw [((t₁₀.res hO).pullback W.ι).2,
      show pbUnitApp W.ι Q₁ O (t₁₀.res hO).gen = resMod _ hVOW (pbUnitApp W.ι Q₁ W t₁₀.gen) from
        pbUnitApp_res W.ι Q₁ hO t₁₀.gen,
      ← (t₁₀.pullback W.ι).2, hom_res α.hom hVOW]
    exact ((t₁₀.pullback W.ι).1.ofIso α).coord_gen hVOW
  have hp2_eq : (((t₂.res hO).pullback W.ι).1.transUnit (p₂.res hVtop)).val = 1 := by
    change p₂.coord hVtop ((t₂.res hO).pullback W.ι).1.gen = 1
    rw [((t₂.res hO).pullback W.ι).2,
      show pbUnitApp W.ι Q₂ O (t₂.res hO).gen = resMod _ hVOW (pbUnitApp W.ι Q₂ W t₂.gen) from
        pbUnitApp_res W.ι Q₂ hO t₂.gen,
      ← (t₂.pullback W.ι).2]
    exact (t₂.pullback W.ι).1.coord_gen hVOW
  have inj : Function.Injective (W.ι.app O) := by
    intro a b hab
    have hIO : (W.ι ''ᵁ VO : S.Opens) = O := image_preimage_eq W hO
    have hleO : W.ι ''ᵁ VO ≤ O := Set.image_preimage_subset W.ι.base O.1
    have ha := congrArg (fun x => resRing (X := S) (le_of_eq hIO.symm) ((W.ι.appIso VO).inv x)) hab
    dsimp only at ha
    have ha1 : (W.ι.appIso VO).inv (W.ι.app O a) = resRing (X := S) hleO a :=
      ConcreteCategory.congr_hom (Scheme.Hom.app_appIso_inv W.ι O) a
    have ha2 : (W.ι.appIso VO).inv (W.ι.app O b) = resRing (X := S) hleO b :=
      ConcreteCategory.congr_hom (Scheme.Hom.app_appIso_inv W.ι O) b
    rw [ha1, ha2, resRing_comp, resRing_comp, resRing_id, resRing_id] at ha
    exact ha
  have h1tr : ((((t₁₀.res hO).pullback W.ι).1.ofIso α).transUnit (p₂.res hVtop)).val =
      resRing hVtop uTop.val := by
    rw [LocalTriv.transUnit_trans _ (p₁.res hVtop) _, htrVO, hp1_eq, mul_one]
  refine ⟨inj ?_, inj ?_⟩
  · rw [locP1_change D q₁ tL tL hOU (t₁₀.res hO) ((t₁₀.scale u⁻¹).res hO),
      htr, LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one, map_mul, ← huVO,
      ← (locP_pullback D q₁ W.ι rfl tL tD hOU (t₁₀.res hO)).1,
      ← (locP_pullback D q₂ W.ι rfl tL tD hOU (t₂.res hO)).1,
      ← (locP_ofIso D (pullbackQuotHom q₁ W.ι rfl) α tL tD hVOU ((t₁₀.res hO).pullback W.ι).1).1,
      hα]
    have hc1 := locP1_change D (pullbackQuotHom q₂ W.ι rfl) tL tL hVOU
      (((t₁₀.res hO).pullback W.ι).1.ofIso α) (p₂.res hVtop)
    have hc2 := locP1_change D (pullbackQuotHom q₂ W.ι rfl) tL tL hVOU
      ((t₂.res hO).pullback W.ι).1 (p₂.res hVtop)
    simp only [h1tr, hp2_eq, LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one,
      one_mul] at hc1 hc2
    rw [← hc2, hc1]
  · rw [locP2_change D q₁ tD tD hOU (t₁₀.res hO) ((t₁₀.scale u⁻¹).res hO),
      htr, LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one, map_mul, ← huVO,
      ← (locP_pullback D q₁ W.ι rfl tL tD hOU (t₁₀.res hO)).2,
      ← (locP_pullback D q₂ W.ι rfl tL tD hOU (t₂.res hO)).2,
      ← (locP_ofIso D (pullbackQuotHom q₁ W.ι rfl) α tL tD hVOU ((t₁₀.res hO).pullback W.ι).1).2,
      hα]
    have hc1 := locP2_change D (pullbackQuotHom q₂ W.ι rfl) tD tD hVOU
      (((t₁₀.res hO).pullback W.ι).1.ofIso α) (p₂.res hVtop)
    have hc2 := locP2_change D (pullbackQuotHom q₂ W.ι rfl) tD tD hVOU
      ((t₂.res hO).pullback W.ι).1 (p₂.res hVtop)
    simp only [h1tr, hp2_eq, LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one,
      one_mul] at hc1 hc2
    rw [← hc2, hc1]

/-- Two scalars `u₁, u₂ ∈ Γ(S, W)` multiplying `(locP1, locP2)` of an epimorphism `q` equally are
equal. -/
private lemma eq_of_mul_locP_eq {X S : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L : X.Modules} (hL : IsLineBundle L) {s : L.sections} {f : S ⟶ X}
    {Q : S.Modules} (hQ : IsLineBundle Q)
    {q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q} (hq : Epi q)
    {W : S.Opens} (tQ : LocalTriv Q W) {u₁ u₂ : Γ(S, W)}
    (hmul : ∀ (A : S.Opens) (hA : A ≤ W) (U : X.Opens) (tL : LocalTriv L U)
      (tD : LocalTriv D.lineBundle U) (hAU : A ≤ f ⁻¹ᵁ U),
      resRing hA u₁ * locP1 D q tL hAU (tQ.res hA) =
        resRing hA u₂ * locP1 D q tL hAU (tQ.res hA) ∧
      resRing hA u₁ * locP2 D q tD hAU (tQ.res hA) =
        resRing hA u₂ * locP2 D q tD hAU (tQ.res hA)) : u₁ = u₂ := by
  have haff : ∀ y : W, ∃ (A : S.Opens) (hA : A ≤ W), y.1 ∈ A ∧ resRing hA u₁ = resRing hA u₂ := by
    rintro ⟨y, hy⟩
    rcases (isLineBundle_iff_localTriv L).mp hL (f.base y) with ⟨U₁, h1, ⟨τL⟩⟩
    rcases (isLineBundle_iff_localTriv D.lineBundle).mp D.isLineBundle (f.base y) with
      ⟨U₂, h2, ⟨τD⟩⟩
    let U : X.Opens := U₁ ⊓ U₂
    obtain ⟨A, hAffA, hyA, hle⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens
      (show y ∈ W ⊓ f ⁻¹ᵁ U from ⟨hy, h1, h2⟩)
    have hA : A ≤ W := hle.trans inf_le_left
    have hAU : A ≤ f ⁻¹ᵁ U := hle.trans inf_le_right
    obtain ⟨c₁, c₂, hc⟩ := (epi_koszulQuot_iff D hL hQ q).mp hq U
      (τL.res inf_le_left) (τD.res inf_le_right) A hAffA hAU (tQ.res hA)
    rcases hmul A hA U (τL.res inf_le_left) (τD.res inf_le_right) hAU with ⟨m1, m2⟩
    exact ⟨A, hA, hyA, by
      linear_combination -resRing hA u₁ * hc + resRing hA u₂ * hc + c₁ * m1 + c₂ * m2⟩
  choose A hA hyA heq using haff
  refine module_section_ext (structModule S) A W
    (fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hyA ⟨y, hy⟩⟩) fun y => ?_
  change resRing inf_le_left u₁ = resRing inf_le_left u₂
  rw [← resRing_comp (inf_le_right : W ⊓ A y ≤ A y) (hA y), heq y, resRing_comp]

/-- Local equality on an open cover implies global equality in `KoszulPt`. -/
private lemma koszulPt_ext_on_opens {X S : Scheme.{u}} {D : EffectiveCartierDivisor X}
    {L : X.Modules} (hL : IsLineBundle L) {s : L.sections} {f : S ⟶ X}
    {Q₁ : S.Modules} (hQ₁ : IsLineBundle Q₁)
    {q₁ : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q₁} (hq₁ : Epi q₁)
    {Q₂ : S.Modules} (hQ₂ : IsLineBundle Q₂)
    {q₂ : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ Q₂} (hq₂ : Epi q₂)
    {ι : Type u} (V : ι → S.Opens) (hcov : ⊤ ≤ ⨆ i, V i)
    (hloc : ∀ i, koszulPtMap D L s (V i).ι (mkKoszulPt D L s f Q₁ hQ₁ q₁ hq₁) =
                 koszulPtMap D L s (V i).ι (mkKoszulPt D L s f Q₂ hQ₂ q₂ hq₂)) :
    mkKoszulPt D L s f Q₁ hQ₁ q₁ hq₁ = mkKoszulPt D L s f Q₂ hQ₂ q₂ hq₂ := by
  let F := koszulPresheaf D hL s
  have pt : ∀ z : S, ∃ (W : S.Opens) (_ : z ∈ W) (t₁ : LocalTriv Q₁ W) (t₂ : LocalTriv Q₂ W),
      ∀ (O : S.Opens) (hO : O ≤ W) (U : X.Opens) (tL : LocalTriv L U)
        (tD : LocalTriv D.lineBundle U) (hOU : O ≤ f ⁻¹ᵁ U),
        locP1 D q₁ tL hOU (t₁.res hO) = locP1 D q₂ tL hOU (t₂.res hO) ∧
        locP2 D q₁ tD hOU (t₁.res hO) = locP2 D q₂ tD hOU (t₂.res hO) := fun z => by
    rcases Opens.mem_iSup.mp (hcov trivial : z ∈ _) with ⟨i, hzi⟩
    rcases (isLineBundle_iff_localTriv Q₁).mp hQ₁ z with ⟨O₁, hz₁, ⟨τ₁⟩⟩
    rcases (isLineBundle_iff_localTriv Q₂).mp hQ₂ z with ⟨O₂, hz₂, ⟨τ₂⟩⟩
    let W : S.Opens := (V i ⊓ O₁) ⊓ O₂
    have hWV : W ≤ V i := inf_le_left.trans inf_le_left
    have hW : F.map W.ι.op (mkKoszulPt D L s f Q₁ hQ₁ q₁ hq₁) =
        F.map W.ι.op (mkKoszulPt D L s f Q₂ hQ₂ q₂ hq₂) := by
      rw [← S.homOfLE_ι hWV, op_comp, F.map_comp]
      exact congrArg (F.map (S.homOfLE hWV).op) (hloc i)
    obtain ⟨t₁, ht₁⟩ := local_unit_of_pt_eq hL hQ₁ hq₁ hQ₂ hq₂ hW
      (τ₁.res (inf_le_left.trans inf_le_right)) (τ₂.res inf_le_right)
    exact ⟨W, ⟨⟨hzi, hz₁⟩, hz₂⟩, t₁, τ₂.res inf_le_right, ht₁⟩
  choose W hzW t₁ t₂ hpt using pt
  have hcovW : (⊤ : S.Opens) ≤ ⨆ z : S, W z := fun z _ => Opens.mem_iSup.mpr ⟨z, hzW z⟩
  have htrans : ∀ z₁ z₂ : S,
      (((t₁ z₁).res (inf_le_left : W z₁ ⊓ W z₂ ≤ W z₁)).transUnit
        ((t₁ z₂).res inf_le_right)).val =
      (((t₂ z₁).res (inf_le_left : W z₁ ⊓ W z₂ ≤ W z₁)).transUnit
        ((t₂ z₂).res inf_le_right)).val := fun z₁ z₂ =>
    eq_of_mul_locP_eq hL hQ₁ hq₁ ((t₁ z₁).res inf_le_left) fun A hA U tL tD hAU => by
      have hA1 : A ≤ W z₁ := hA.trans inf_le_left
      have hA2 : A ≤ W z₂ := hA.trans inf_le_right
      rcases hpt z₁ A hA1 U tL tD hAU with ⟨e11, e12⟩
      rcases hpt z₂ A hA2 U tL tD hAU with ⟨e21, e22⟩
      have c11 := locP1_change D q₁ tL tL hAU ((t₁ z₁).res hA1) ((t₁ z₂).res hA2)
      have c12 := locP1_change D q₂ tL tL hAU ((t₂ z₁).res hA1) ((t₂ z₂).res hA2)
      have c21 := locP2_change D q₁ tD tD hAU ((t₁ z₁).res hA1) ((t₁ z₂).res hA2)
      have c22 := locP2_change D q₂ tD tD hAU ((t₂ z₁).res hA1) ((t₂ z₂).res hA2)
      simp only [LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one] at c11 c12 c21 c22
      rw [← LocalTriv.transUnit_res, ← LocalTriv.transUnit_res]
      simp only [LocalTriv.res_res]
      exact ⟨by rw [← c11, e21, c12, ← e11], by rw [← c21, e22, c22, ← e12]⟩
  obtain ⟨α, hα⟩ := isoOfMatchingTriv W hcovW t₁ t₂ htrans
  refine (mkKoszulPt_eq_iff hQ₁ hq₁ hQ₂ hq₂).mpr ⟨rfl, α, ?_⟩
  change 𝟙 _ ≫ q₁ ≫ α.hom = q₂; rw [Category.id_comp]
  have htr1 : ∀ (z : S) (O : S.Opens) (hO : O ≤ W z),
      ((((t₁ z).ofIso α).res hO).transUnit ((t₂ z).res hO)).val = 1 := fun z O hO => by
    rw [LocalTriv.transUnit_res]
    change resRing hO ((t₂ z).coord le_rfl (α.hom.app (W z) (t₁ z).gen)) = 1
    rw [hα z, (t₂ z).coord_gen_self, map_one]
  refine koszulQuot_eq_of_locP D hL hQ₂ (fun U tL tD O hOU tQ => ?_) (fun U tL tD O hOU tQ => ?_)
  · refine module_section_ext (structModule S) W O (le_top.trans hcovW) fun z => ?_
    have hOz : O ⊓ W z ≤ f ⁻¹ᵁ U := inf_le_left.trans hOU
    change resRing inf_le_left _ = resRing inf_le_left _
    rw [← locP1_res D (q₁ ≫ α.hom) le_rfl tL inf_le_left hOU hOz tQ,
      ← locP1_res D q₂ le_rfl tL inf_le_left hOU hOz tQ,
      locP1_change D (q₁ ≫ α.hom) (tL.res le_rfl) (tL.res le_rfl) hOz
        ((t₂ z).res inf_le_right) (tQ.res inf_le_left),
      locP1_change D q₂ (tL.res le_rfl) (tL.res le_rfl) hOz
        ((t₂ z).res inf_le_right) (tQ.res inf_le_left)]
    congr 1
    rw [locP1_change D (q₁ ≫ α.hom) (tL.res le_rfl) (tL.res le_rfl) hOz
          (((t₁ z).ofIso α).res inf_le_right) ((t₂ z).res inf_le_right),
      htr1 z _ inf_le_right, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul]
    exact ((locP_ofIso D q₁ α (tL.res le_rfl) (tD.res le_rfl) hOz
      ((t₁ z).res inf_le_right)).1).trans
      (hpt z _ inf_le_right U (tL.res le_rfl) (tD.res le_rfl) hOz).1
  · refine module_section_ext (structModule S) W O (le_top.trans hcovW) fun z => ?_
    have hOz : O ⊓ W z ≤ f ⁻¹ᵁ U := inf_le_left.trans hOU
    change resRing inf_le_left _ = resRing inf_le_left _
    rw [← locP2_res D (q₁ ≫ α.hom) le_rfl tD inf_le_left hOU hOz tQ,
      ← locP2_res D q₂ le_rfl tD inf_le_left hOU hOz tQ,
      locP2_change D (q₁ ≫ α.hom) (tD.res le_rfl) (tD.res le_rfl) hOz
        ((t₂ z).res inf_le_right) (tQ.res inf_le_left),
      locP2_change D q₂ (tD.res le_rfl) (tD.res le_rfl) hOz
        ((t₂ z).res inf_le_right) (tQ.res inf_le_left)]
    congr 1
    rw [locP2_change D (q₁ ≫ α.hom) (tD.res le_rfl) (tD.res le_rfl) hOz
          (((t₁ z).ofIso α).res inf_le_right) ((t₂ z).res inf_le_right),
      htr1 z _ inf_le_right, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul]
    exact ((locP_ofIso D q₁ α (tL.res le_rfl) (tD.res le_rfl) hOz
      ((t₁ z).res inf_le_right)).2).trans
      (hpt z _ inf_le_right U (tL.res le_rfl) (tD.res le_rfl) hOz).2

/-- `koszulPresheaf D hL s` is a sheaf for `Scheme.zariskiTopology.{u}`. -/
private lemma isSheaf_koszulPresheaf {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections) :
    Presheaf.IsSheaf Scheme.zariskiTopology.{u} (koszulPresheaf D hL s) := by
  let F := koszulPresheaf D hL s
  rw [isSheaf_iff_isSheaf_of_type,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro T S hS x hx
  obtain ⟨(𝒰 : Scheme.OpenCover T), rfl⟩ := Scheme.exists_cover_of_mem_pretopology hS
  let f : T ⟶ X := 𝒰.glueMorphisms (fun j => (x (𝒰.f j) (.mk j)).1) fun i j =>
    congrArg Sigma.fst (hx (pullback.fst (𝒰.f i) (𝒰.f j)) (pullback.snd (𝒰.f i) (𝒰.f j))
      (.mk i) (.mk j) pullback.condition)
  have hfj : ∀ j, 𝒰.f j ≫ f = (x (𝒰.f j) (.mk j)).1 := fun j => 𝒰.ι_glueMorphisms _ _ j
  -- Cover `T` by opens `W t` with local trivial-line-bundle quotients `(1, p₁, p₂)`.
  have hloc : ∀ t : T, ∃ (j : 𝒰.I₀) (U : X.Opens) (htL : Nonempty (LocalTriv L U))
      (htD : Nonempty (LocalTriv D.lineBundle U)) (W : T.Opens) (_ : t ∈ W)
      (hWU : W ≤ f ⁻¹ᵁ U) (g : (W : Scheme.{u}) ⟶ 𝒰.X j) (_ : g ≫ 𝒰.f j = W.ι)
      (p₁ p₂ : Γ(T, W)),
      pullRing f hWU (secCoord htL.some s) * p₁ +
        pullRing f hWU (homCoord htD.some D.canonicalHom) * p₂ = 0 ∧
      (∃ (qW : (Scheme.Modules.pullback (W.ι ≫ f)).obj (koszulCoker D L s) ⟶
          structModule (W : Scheme.{u})) (hqW : Epi qW),
        F.map g.op (x (𝒰.f j) (.mk j)) =
          mkKoszulPt D L s (W.ι ≫ f) (structModule (W : Scheme.{u}))
            (by rw [isLineBundle_iff_localTriv]; exact fun _ => ⟨⊤, trivial, ⟨unitLocalTriv _ ⊤⟩⟩)
            qW hqW ∧
        locP1 D qW htL.some
          (fun y _ => hWU y.2) (unitLocalTriv (W : Scheme.{u}) ⊤) = W.topIso.inv p₁ ∧
        locP2 D qW htD.some
          (fun y _ => hWU y.2) (unitLocalTriv (W : Scheme.{u}) ⊤) = W.topIso.inv p₂) := by
    intro t
    let j := 𝒰.idx t
    obtain ⟨y, hyt⟩ := 𝒰.covers t
    rcases (isLineBundle_iff_localTriv L).mp hL (f.base t) with ⟨U₁, h1, ⟨τL⟩⟩
    rcases (isLineBundle_iff_localTriv D.lineBundle).mp D.isLineBundle (f.base t) with
      ⟨U₂, h2, ⟨τD⟩⟩
    let U : X.Opens := U₁ ⊓ U₂
    let htL : Nonempty (LocalTriv L U) := ⟨τL.res inf_le_left⟩
    let htD : Nonempty (LocalTriv D.lineBundle U) := ⟨τD.res inf_le_right⟩
    let xj := x (𝒰.f j) (.mk j)
    obtain ⟨a, ha⟩ := Quotient.exists_rep xj.2
    have : Epi a.q := a.epi
    rcases Opens.mem_iSup.mp (a.C.cov trivial : y ∈ _) with ⟨k, hyk⟩
    let Vj : (𝒰.X j).Opens := a.C.V k ⊓ (𝒰.f j ≫ f) ⁻¹ᵁ U
    have hyVj : y ∈ Vj := ⟨hyk, by
      show f.base ((𝒰.f j).base y) ∈ U; rw [hyt]; exact ⟨h1, h2⟩⟩
    let W : T.Opens := (𝒰.f j) ''ᵁ Vj
    have htW : t ∈ W := ⟨y, hyVj, hyt⟩
    have hWU : W ≤ f ⁻¹ᵁ U := by
      rintro _ ⟨y', hy', rfl⟩; exact hy'.2
    have hrng : Set.range W.ι ⊆ Set.range (𝒰.f j) := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨y', -, rfl⟩; exact ⟨y', rfl⟩
    let g : (W : Scheme.{u}) ⟶ 𝒰.X j := IsOpenImmersion.lift (𝒰.f j) W.ι hrng
    have hgf : g ≫ 𝒰.f j = W.ι := IsOpenImmersion.lift_fac (𝒰.f j) W.ι hrng
    have hgV : (⊤ : (W : Scheme.{u}).Opens) ≤ g ⁻¹ᵁ a.C.V k := by
      intro z _
      have hz : (𝒰.f j).base (g.base z) ∈ W := by
        have he : (g ≫ 𝒰.f j).base z = W.ι.base z := congrArg (fun k => k.base z) hgf
        exact he.symm ▸ z.2
      rcases hz with ⟨y', hy', hy'eq⟩
      have heq : g.base z = y' := (𝒰.f j).isOpenEmbedding.injective hy'eq.symm
      change g.base z ∈ a.C.V k; rw [heq]; exact hy'.1
    have hxj_eq : xj = mkKoszulPt D L s xj.1 (cocycleMod a.C) (isLineBundle_cocycleMod a.C)
        a.q a.epi := by
      rcases (toSmallQuot D L s xj.1 (cocycleMod a.C) (isLineBundle_cocycleMod a.C) a.q a.epi).2
        with ⟨β, hβ⟩
      exact Sigma.ext rfl (heq_of_eq (ha.symm.trans (Quotient.sound ⟨β, hβ⟩)))
    let QW := (Scheme.Modules.pullback g).obj (cocycleMod a.C)
    let τW : LocalTriv QW ⊤ := ((cocycleTriv a.C k).pullback g).1.res hgV
    obtain ⟨αW, hαW⟩ := isoOfMatchingTriv (fun _ : PUnit.{u + 1} => (⊤ : (W : Scheme.{u}).Opens))
      (fun _ _ => Opens.mem_iSup.mpr ⟨PUnit.unit, trivial⟩)
      (fun _ => τW) (fun _ => unitLocalTriv (W : Scheme.{u}) ⊤)
      (fun _ _ => by simp only [LocalTriv.transUnit_refl])
    have hgfj : g ≫ xj.1 = W.ι ≫ f := by rw [← hfj j, ← Category.assoc, hgf]
    let qW : (Scheme.Modules.pullback (W.ι ≫ f)).obj (koszulCoker D L s) ⟶
        structModule (W : Scheme.{u}) :=
      pullbackQuotHom a.q g hgfj ≫ αW.hom
    have hqW : Epi qW := by
      have := epi_pullbackQuotHom a.q g hgfj
      exact epi_comp _ _
    have hLBunit : IsLineBundle (structModule (W : Scheme.{u})) :=
      (isLineBundle_iff_localTriv _).mpr fun z => ⟨⊤, trivial, ⟨unitLocalTriv _ ⊤⟩⟩
    have hpt_eq : F.map g.op xj = mkKoszulPt D L s (W.ι ≫ f) _ hLBunit qW hqW := by
      change koszulPtMap D L s g xj = _
      rw [hxj_eq, koszulPtMap_mk]
      exact (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨hgfj, αW, by
        dsimp [qW, pullbackQuotHom]; simp only [Category.assoc]; congr 1⟩
    have htopU : (⊤ : (W : Scheme.{u}).Opens) ≤ (W.ι ≫ f) ⁻¹ᵁ U := fun z _ => hWU z.2
    let p₁ := W.topIso.hom (locP1 D qW htL.some htopU (unitLocalTriv _ ⊤))
    let p₂ := W.topIso.hom (locP2 D qW htD.some htopU (unitLocalTriv _ ⊤))
    have hrelW : pullRing f hWU (secCoord htL.some s) * p₁ +
        pullRing f hWU (homCoord htD.some D.canonicalHom) * p₂ = 0 := by
      apply (ConcreteCategory.bijective_of_isIso W.topIso.inv).1
      have hr := locP_rel D qW htL.some htD.some htopU (unitLocalTriv _ ⊤)
      have hpr : ∀ r : Γ(X, U),
          W.topIso.inv (pullRing f hWU r) = pullRing (W.ι ≫ f) htopU r := fun r => by
        have htopW : (⊤ : (W : Scheme.{u}).Opens) ≤ W.ι ⁻¹ᵁ W := fun z _ => z.2
        have hWUW : W.ι ⁻¹ᵁ W ≤ W.ι ⁻¹ᵁ (f ⁻¹ᵁ U) := fun z hz => hWU hz
        rw [← opens_iota_app_self W htopW]
        have hn : W.ι.app W (resRing hWU (f.app U r)) =
            resRing (X := (W : Scheme.{u})) hWUW (W.ι.app (f ⁻¹ᵁ U) (f.app U r)) :=
          ConcreteCategory.congr_hom (W.ι.naturality (homOfLE hWU).op) (f.app U r)
        exact (congrArg (resRing htopW) hn).trans
          (resRing_comp (X := (W : Scheme.{u})) htopW hWUW _)
      simp only [p₁, p₂, map_add, map_mul, map_zero, Iso.hom_inv_id_apply, hpr]
      exact hr
    exact ⟨j, U, htL, htD, W, htW, hWU, g, hgf, p₁, p₂, hrelW,
      qW, hqW, hpt_eq, (Iso.hom_inv_id_apply W.topIso _).symm,
      (Iso.hom_inv_id_apply W.topIso _).symm⟩
  choose jt Ut htLt htDt Wt htWt hWUt gt hgft p1t p2t hrelt hqt using hloc
  let tLt (t : T) := (htLt t).some
  let tDt (t : T) := (htDt t).some
  let qWt (t : T) := (hqt t).choose
  have hqWt (t : T) := (hqt t).choose_spec.choose
  have hptWt (t : T) := (hqt t).choose_spec.choose_spec.1
  have hp1Wt (t : T) := (hqt t).choose_spec.choose_spec.2.1
  have hp2Wt (t : T) := (hqt t).choose_spec.choose_spec.2.2
  have hLBunit : ∀ S : Scheme.{u}, IsLineBundle (structModule S) := fun S =>
    (isLineBundle_iff_localTriv _).mpr fun z => ⟨⊤, trivial, ⟨unitLocalTriv S ⊤⟩⟩
  -- Overlap agreement gives unique transition units `c i j ∈ Γ(T, Wt i ⊓ Wt j)ˣ`
  have hov : ∀ i j : T, ∃ c : (Γ(T, Wt i ⊓ Wt j))ˣ,
      resRing (inf_le_right : Wt i ⊓ Wt j ≤ Wt j) (p1t j) =
        c.val * pullRing f (le_inf (inf_le_left.trans (hWUt i)) (inf_le_right.trans (hWUt j)))
          (((tLt j).res inf_le_right).transUnit ((tLt i).res inf_le_left)).val *
        resRing (inf_le_left : Wt i ⊓ Wt j ≤ Wt i) (p1t i) ∧
      resRing (inf_le_right : Wt i ⊓ Wt j ≤ Wt j) (p2t j) =
        c.val * pullRing f (le_inf (inf_le_left.trans (hWUt i)) (inf_le_right.trans (hWUt j)))
          (((tDt j).res inf_le_right).transUnit ((tDt i).res inf_le_left)).val *
        resRing (inf_le_left : Wt i ⊓ Wt j ≤ Wt i) (p2t i) := by
    intro i j
    let Wij : T.Opens := Wt i ⊓ Wt j
    let ki : (Wij : Scheme.{u}) ⟶ (Wt i : Scheme.{u}) := T.homOfLE inf_le_left
    let kj : (Wij : Scheme.{u}) ⟶ (Wt j : Scheme.{u}) := T.homOfLE inf_le_right
    have hcomm : (ki ≫ gt i) ≫ 𝒰.f (jt i) = (kj ≫ gt j) ≫ 𝒰.f (jt j) := by
      rw [Category.assoc, hgft i, T.homOfLE_ι, Category.assoc, hgft j, T.homOfLE_ι]
    have hcompat := hx (ki ≫ gt i) (kj ≫ gt j) (.mk (jt i)) (.mk (jt j)) hcomm
    rw [op_comp, F.map_comp, op_comp, F.map_comp] at hcompat
    dsimp at hcompat
    rw [hptWt i, hptWt j] at hcompat
    change koszulPtMap D L s ki _ = koszulPtMap D L s kj _ at hcompat
    rw [koszulPtMap_mk, koszulPtMap_mk] at hcompat
    have := hqWt i; have := hqWt j
    rcases (mkKoszulPt_eq_iff _ _ _ _).mp hcompat with ⟨hfij, α, hα⟩
    let τi := ((unitLocalTriv (Wt i : Scheme.{u}) ⊤).pullback ki).1.ofIso α
    let τj := ((unitLocalTriv (Wt j : Scheme.{u}) ⊤).pullback kj).1
    have htopi : (⊤ : (Wij : Scheme.{u}).Opens) ≤ ki ⁻¹ᵁ ⊤ := le_top
    have htopj : (⊤ : (Wij : Scheme.{u}).Opens) ≤ kj ⁻¹ᵁ ⊤ := le_top
    let cTop : (Γ((Wij : Scheme.{u}), ⊤))ˣ := (τi.res htopi).transUnit (τj.res htopj)
    let c : (Γ(T, Wij))ˣ := Units.map Wij.topIso.hom.hom.toMonoidHom cTop
    have htopWij : (⊤ : (Wij : Scheme.{u}).Opens) ≤ Wij.ι ⁻¹ᵁ Wij := fun z _ => z.2
    have htopWi : (⊤ : (Wt i : Scheme.{u}).Opens) ≤ (Wt i).ι ⁻¹ᵁ Wt i := fun z _ => z.2
    have htopWj : (⊤ : (Wt j : Scheme.{u}).Opens) ≤ (Wt j).ι ⁻¹ᵁ Wt j := fun z _ => z.2
    have openResEq {Z : Scheme.{u}} {g₁ g₂ : (Wij : Scheme.{u}) ⟶ Z} (hg : g₁ = g₂) {O : Z.Opens}
        (h₁ : (⊤ : (Wij : Scheme.{u}).Opens) ≤ g₁ ⁻¹ᵁ O)
        (h₂ : (⊤ : (Wij : Scheme.{u}).Opens) ≤ g₂ ⁻¹ᵁ O) (s₀ : Γ(Z, O)) :
        resRing h₁ (g₁.app O s₀) = resRing h₂ (g₂.app O s₀) := by subst hg; rfl
    have hki_top : ∀ r : Γ(T, Wt i),
        ki.app ⊤ ((Wt i).topIso.inv r) = Wij.topIso.inv (resRing inf_le_left r) := fun r => by
      rw [← opens_iota_app_self (Wt i) htopWi, ← opens_iota_app_self Wij htopWij]
      have hle1 : (⊤ : (Wij : Scheme.{u}).Opens) ≤ (ki ≫ (Wt i).ι) ⁻¹ᵁ Wt i :=
        fun z _ => @htopWi (ki.base z) trivial
      have h1 : ki.app ⊤ (resRing htopWi ((Wt i).ι.app (Wt i) r)) =
          resRing (X := (Wij : Scheme.{u})) hle1 ((ki ≫ (Wt i).ι).app (Wt i) r) :=
        ConcreteCategory.congr_hom (ki.naturality (homOfLE htopWi).op) _
      have hle2 : Wij.ι ⁻¹ᵁ Wij ≤ Wij.ι ⁻¹ᵁ Wt i := fun _ hz => hz.1
      have h3 : resRing htopWij (Wij.ι.app Wij (resRing inf_le_left r)) =
          resRing (htopWij.trans hle2) (Wij.ι.app (Wt i) r) :=
        (congrArg (resRing htopWij)
          (ConcreteCategory.congr_hom (Wij.ι.naturality (homOfLE inf_le_left).op) r)).trans
          (resRing_comp (X := (Wij : Scheme.{u})) htopWij hle2 _)
      rw [h1, h3]; exact openResEq (T.homOfLE_ι inf_le_left) hle1 _ r
    have hkj_top : ∀ r : Γ(T, Wt j),
        kj.app ⊤ ((Wt j).topIso.inv r) = Wij.topIso.inv (resRing inf_le_right r) := fun r => by
      rw [← opens_iota_app_self (Wt j) htopWj, ← opens_iota_app_self Wij htopWij]
      have hle1 : (⊤ : (Wij : Scheme.{u}).Opens) ≤ (kj ≫ (Wt j).ι) ⁻¹ᵁ Wt j :=
        fun z _ => @htopWj (kj.base z) trivial
      have h1 : kj.app ⊤ (resRing htopWj ((Wt j).ι.app (Wt j) r)) =
          resRing (X := (Wij : Scheme.{u})) hle1 ((kj ≫ (Wt j).ι).app (Wt j) r) :=
        ConcreteCategory.congr_hom (kj.naturality (homOfLE htopWj).op) _
      have hle2 : Wij.ι ⁻¹ᵁ Wij ≤ Wij.ι ⁻¹ᵁ Wt j := fun _ hz => hz.2
      have h3 : resRing htopWij (Wij.ι.app Wij (resRing inf_le_right r)) =
          resRing (htopWij.trans hle2) (Wij.ι.app (Wt j) r) :=
        (congrArg (resRing htopWij)
          (ConcreteCategory.congr_hom (Wij.ι.naturality (homOfLE inf_le_right).op) r)).trans
          (resRing_comp (X := (Wij : Scheme.{u})) htopWij hle2 _)
      rw [h1, h3]; exact openResEq (T.homOfLE_ι inf_le_right) hle1 _ r
    let Uij : X.Opens := Ut i ⊓ Ut j
    have hWijU : Wij ≤ f ⁻¹ᵁ Uij :=
      le_inf (inf_le_left.trans (hWUt i)) (inf_le_right.trans (hWUt j))
    have hpull_top : ∀ r : Γ(X, Uij),
        Wij.topIso.inv (pullRing f hWijU r) =
          pullRing (kj ≫ (Wt j).ι ≫ f) (fun z _ => by
            change ((kj ≫ (Wt j).ι) ≫ f).base z ∈ Uij
            rw [T.homOfLE_ι]; exact hWijU z.2) r := fun r => by
      have hleU : Wij.ι ⁻¹ᵁ Wij ≤ (Wij.ι ≫ f) ⁻¹ᵁ Uij := fun _ hz => hWijU hz
      rw [← opens_iota_app_self Wij htopWij]
      have hn : resRing htopWij (Wij.ι.app Wij (pullRing f hWijU r)) =
          resRing (htopWij.trans hleU) ((Wij.ι ≫ f).app Uij r) :=
        (congrArg (resRing htopWij)
          (ConcreteCategory.congr_hom (Wij.ι.naturality (homOfLE hWijU).op) (f.app Uij r))).trans
          (resRing_comp (X := (Wij : Scheme.{u})) htopWij hleU _)
      rw [hn]
      have hgf : Wij.ι ≫ f = kj ≫ (Wt j).ι ≫ f := by rw [← Category.assoc, T.homOfLE_ι]
      exact openResEq hgf (htopWij.trans hleU) _ r
    have hc_top : Wij.topIso.inv c.val = cTop.val := Wij.topIso.hom_inv_id_apply cTop.val
    refine ⟨c, ?_, ?_⟩
    · apply (ConcreteCategory.bijective_of_isIso Wij.topIso.inv).1
      rw [map_mul, map_mul, hc_top, ← hki_top, ← hkj_top, ← hp1Wt i, ← hp1Wt j, hpull_top]
      have hrj : kj.app ⊤ (locP1 D (qWt j) (tLt j) (fun z _ => hWUt j z.2) (unitLocalTriv _ ⊤)) =
          locP1 D (pullbackQuotHom (qWt j) kj rfl) ((tLt j).res (inf_le_right : Uij ≤ Ut j))
            (fun z _ => by
              change ((kj ≫ (Wt j).ι) ≫ f).base z ∈ Uij
              rw [T.homOfLE_ι]; exact hWijU z.2) (τj.res htopj) := by
        rw [← (locP_pullback D (qWt j) kj rfl (tLt j) (tDt j) (fun z _ => hWUt j z.2)
          (unitLocalTriv _ ⊤)).1]
        have hr := locP1_res D (pullbackQuotHom (qWt j) kj rfl) (inf_le_right : Uij ≤ Ut j)
          (tLt j) htopj (fun z _ => hWUt j (kj.base z).2)
          (fun z _ => by
            change ((kj ≫ (Wt j).ι) ≫ f).base z ∈ Uij
            rw [T.homOfLE_ι]; exact hWijU z.2) τj
        exact (resRing_id (⊤ : (Wij : Scheme.{u}).Opens)
          (_ : Γ((Wij : Scheme.{u}), ⊤))).symm.trans hr.symm
      have hri' : ki.app ⊤ (locP1 D (qWt i) (tLt i) (fun z _ => hWUt i z.2) (unitLocalTriv _ ⊤)) =
          locP1 D (pullbackQuotHom (qWt j) kj rfl) ((tLt i).res (inf_le_left : Uij ≤ Ut i))
            (fun z _ => by
              change ((kj ≫ (Wt j).ι) ≫ f).base z ∈ Uij
              rw [T.homOfLE_ι]; exact hWijU z.2) (τi.res htopi) := by
        rw [← (locP_pullback D (qWt i) ki rfl (tLt i) (tDt i) (fun z _ => hWUt i z.2)
              (unitLocalTriv _ ⊤)).1,
          ← (locP_ofIso D (pullbackQuotHom (qWt i) ki rfl) α (tLt i) (tDt i) _ _).1]
        have hr := locP1_res D (pullbackQuotHom (qWt i) ki rfl ≫ α.hom) (inf_le_left : Uij ≤ Ut i)
          (tLt i) htopi (fun z _ => hWUt i (ki.base z).2)
          (fun z _ => by
            change ((ki ≫ (Wt i).ι) ≫ f).base z ∈ Uij
            rw [T.homOfLE_ι]; exact hWijU z.2) τi
        rw [← hr.trans (resRing_id (⊤ : (Wij : Scheme.{u}).Opens)
          (_ : Γ((Wij : Scheme.{u}), ⊤))), ← hα]
        exact ((locP_pullbackCongr D hfij (pullbackQuotHom (qWt i) ki rfl ≫ α.hom)
          ((tLt i).res inf_le_left) ((tDt i).res inf_le_left) _ _ (τi.res htopi)).1).symm
      rw [hrj, hri']
      exact locP1_change D (pullbackQuotHom (qWt j) kj rfl)
        ((tLt i).res inf_le_left) ((tLt j).res inf_le_right) _ (τi.res htopi) (τj.res htopj)
    · apply (ConcreteCategory.bijective_of_isIso Wij.topIso.inv).1
      rw [map_mul, map_mul, hc_top, ← hki_top, ← hkj_top, ← hp2Wt i, ← hp2Wt j, hpull_top]
      have hrj : kj.app ⊤ (locP2 D (qWt j) (tDt j) (fun z _ => hWUt j z.2) (unitLocalTriv _ ⊤)) =
          locP2 D (pullbackQuotHom (qWt j) kj rfl) ((tDt j).res (inf_le_right : Uij ≤ Ut j))
            (fun z _ => by
              change ((kj ≫ (Wt j).ι) ≫ f).base z ∈ Uij
              rw [T.homOfLE_ι]; exact hWijU z.2) (τj.res htopj) := by
        rw [← (locP_pullback D (qWt j) kj rfl (tLt j) (tDt j) (fun z _ => hWUt j z.2)
          (unitLocalTriv _ ⊤)).2]
        have hr := locP2_res D (pullbackQuotHom (qWt j) kj rfl) (inf_le_right : Uij ≤ Ut j)
          (tDt j) htopj (fun z _ => hWUt j (kj.base z).2)
          (fun z _ => by
            change ((kj ≫ (Wt j).ι) ≫ f).base z ∈ Uij
            rw [T.homOfLE_ι]; exact hWijU z.2) τj
        exact (resRing_id (⊤ : (Wij : Scheme.{u}).Opens)
          (_ : Γ((Wij : Scheme.{u}), ⊤))).symm.trans hr.symm
      have hri' : ki.app ⊤ (locP2 D (qWt i) (tDt i) (fun z _ => hWUt i z.2) (unitLocalTriv _ ⊤)) =
          locP2 D (pullbackQuotHom (qWt j) kj rfl) ((tDt i).res (inf_le_left : Uij ≤ Ut i))
            (fun z _ => by
              change ((kj ≫ (Wt j).ι) ≫ f).base z ∈ Uij
              rw [T.homOfLE_ι]; exact hWijU z.2) (τi.res htopi) := by
        rw [← (locP_pullback D (qWt i) ki rfl (tLt i) (tDt i) (fun z _ => hWUt i z.2)
              (unitLocalTriv _ ⊤)).2,
          ← (locP_ofIso D (pullbackQuotHom (qWt i) ki rfl) α (tLt i) (tDt i) _ _).2]
        have hr := locP2_res D (pullbackQuotHom (qWt i) ki rfl ≫ α.hom) (inf_le_left : Uij ≤ Ut i)
          (tDt i) htopi (fun z _ => hWUt i (ki.base z).2)
          (fun z _ => by
            change ((ki ≫ (Wt i).ι) ≫ f).base z ∈ Uij
            rw [T.homOfLE_ι]; exact hWijU z.2) τi
        rw [← hr.trans (resRing_id (⊤ : (Wij : Scheme.{u}).Opens)
          (_ : Γ((Wij : Scheme.{u}), ⊤))), ← hα]
        exact ((locP_pullbackCongr D hfij (pullbackQuotHom (qWt i) ki rfl ≫ α.hom)
          ((tLt i).res inf_le_left) ((tDt i).res inf_le_left) _ _ (τi.res htopi)).2).symm
      rw [hrj, hri']
      exact locP2_change D (pullbackQuotHom (qWt j) kj rfl)
        ((tDt i).res inf_le_left) ((tDt j).res inf_le_right) _ (τi.res htopi) (τj.res htopj)
  choose cij hcij1 hcij2 using hov
  -- Uniqueness on affine sub-opens of `Wt i` gives the cocycle `refl` and `trans` laws.
  have hspan_t : ∀ (i : T) (A : T.Opens), IsAffineOpen A → ∀ hA : A ≤ Wt i,
      ∃ c₁ c₂ : Γ(T, A),
        c₁ * resRing hA (p1t i) + c₂ * resRing hA (p2t i) = 1 := fun i A hAffA hA => by
    let AV : (Wt i : Scheme.{u}).Opens := (Wt i).ι ⁻¹ᵁ A
    have hAffAV : IsAffineOpen AV := by
      have hrngA : Set.range (AV.ι ≫ (Wt i).ι) ⊆ Set.range A.ι := by
        rw [Scheme.Opens.range_ι]; rintro _ ⟨y, rfl⟩; exact y.2
      let lA : (AV : Scheme.{u}) ⟶ (A : Scheme.{u}) :=
        IsOpenImmersion.lift A.ι (AV.ι ≫ (Wt i).ι) hrngA
      have hlA : lA ≫ A.ι = AV.ι ≫ (Wt i).ι :=
        IsOpenImmersion.lift_fac A.ι (AV.ι ≫ (Wt i).ι) hrngA
      have : IsOpenImmersion lA := .of_comp lA A.ι
      have hsurj : Function.Surjective lA.base := fun ⟨z, hzA⟩ =>
        ⟨⟨⟨z, hA hzA⟩, hzA⟩, A.ι.isOpenEmbedding.injective
          (congrArg (fun k => k.base ⟨⟨z, hA hzA⟩, hzA⟩) hlA)⟩
      have : Epi lA.base := (TopCat.epi_iff_surjective _).mpr hsurj
      have : IsIso lA := IsOpenImmersion.isIso lA
      have : IsAffine (A : Scheme.{u}) := hAffA
      exact .of_isIso lA
    have := hqWt i
    obtain ⟨d₁, d₂, hd⟩ := (epi_koszulQuot_iff D hL (hLBunit _) (qWt i)).mp (hqWt i)
      (Ut i) (tLt i) (tDt i) AV hAffAV (fun z _ => hWUt i z.2) (unitLocalTriv _ AV)
    have htopW : (⊤ : (Wt i : Scheme.{u}).Opens) ≤ (Wt i).ι ⁻¹ᵁ Wt i := fun z _ => z.2
    have hAVW : AV ≤ (Wt i).ι ⁻¹ᵁ Wt i := fun z _ => z.2
    have hr1 : locP1 D (qWt i) (tLt i) (fun z _ => hWUt i z.2) (unitLocalTriv _ AV) =
        (Wt i).ι.app A (resRing hA (p1t i)) := by
      have hr := locP1_res D (qWt i) le_rfl (tLt i) (le_top : AV ≤ ⊤)
        (fun z _ => hWUt i z.2) (fun z _ => hWUt i z.2) (unitLocalTriv _ ⊤)
      simp only [LocalTriv.res_refl] at hr
      have hu : (unitLocalTriv (Wt i : Scheme.{u}) ⊤).res (le_top : AV ≤ ⊤) =
          unitLocalTriv (Wt i : Scheme.{u}) AV := by
        dsimp [LocalTriv.res, unitLocalTriv]; congr 1; exact map_one (resRing le_top)
      rw [hu] at hr
      rw [hr, hp1Wt i, ← opens_iota_app_self (Wt i) htopW,
        resRing_comp (X := (Wt i : Scheme.{u})) (le_top : AV ≤ ⊤) htopW]
      exact (ConcreteCategory.congr_hom ((Wt i).ι.naturality (homOfLE hA).op) (p1t i)).symm
    have hr2 : locP2 D (qWt i) (tDt i) (fun z _ => hWUt i z.2) (unitLocalTriv _ AV) =
        (Wt i).ι.app A (resRing hA (p2t i)) := by
      have hr := locP2_res D (qWt i) le_rfl (tDt i) (le_top : AV ≤ ⊤)
        (fun z _ => hWUt i z.2) (fun z _ => hWUt i z.2) (unitLocalTriv _ ⊤)
      simp only [LocalTriv.res_refl] at hr
      have hu : (unitLocalTriv (Wt i : Scheme.{u}) ⊤).res (le_top : AV ≤ ⊤) =
          unitLocalTriv (Wt i : Scheme.{u}) AV := by
        dsimp [LocalTriv.res, unitLocalTriv]; congr 1; exact map_one (resRing le_top)
      rw [hu] at hr
      rw [hr, hp2Wt i, ← opens_iota_app_self (Wt i) htopW,
        resRing_comp (X := (Wt i : Scheme.{u})) (le_top : AV ≤ ⊤) htopW]
      exact (ConcreteCategory.congr_hom ((Wt i).ι.naturality (homOfLE hA).op) (p2t i)).symm
    rw [hr1, hr2] at hd
    let back : Γ((Wt i : Scheme.{u}), AV) →+* Γ(T, A) :=
      (resRing (X := T) (le_of_eq (image_preimage_eq (Wt i) hA).symm)).comp
        ((Wt i).ι.appIso AV).inv.hom
    have hback : ∀ r : Γ(T, A), back ((Wt i).ι.app A r) = r := fun r => by
      have ha : ((Wt i).ι.appIso AV).inv ((Wt i).ι.app A r) =
          resRing (X := T)
            (show (Wt i).ι ''ᵁ AV ≤ A from Set.image_preimage_subset (Wt i).ι.base A.1) r :=
        ConcreteCategory.congr_hom (Scheme.Hom.app_appIso_inv (Wt i).ι A) r
      exact (congrArg (resRing (X := T) (le_of_eq (image_preimage_eq (Wt i) hA).symm)) ha).trans
        ((resRing_comp _ _ _).trans (resRing_id _ _))
    refine ⟨back d₁, back d₂, ?_⟩
    have h := congrArg back hd
    simpa only [map_add, map_mul, map_one, hback] using h
  have cancel_p : ∀ (i : T) {O : T.Opens} (hO : O ≤ Wt i) (u₁ u₂ : Γ(T, O)),
      u₁ * resRing hO (p1t i) = u₂ * resRing hO (p1t i) →
      u₁ * resRing hO (p2t i) = u₂ * resRing hO (p2t i) → u₁ = u₂ := by
    intro i O hO u₁ u₂ hm1 hm2
    have haff : ∀ z : O, ∃ (A : T.Opens) (hA : A ≤ O), z.1 ∈ A ∧ resRing hA u₁ = resRing hA u₂ := by
      rintro ⟨z, hz⟩
      obtain ⟨A, hAffA, hzA, hA⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens hz
      obtain ⟨c₁, c₂, hc⟩ := hspan_t i A hAffA (hA.trans hO)
      have m1 := congrArg (resRing hA) hm1
      have m2 := congrArg (resRing hA) hm2
      simp only [map_mul, resRing_comp] at m1 m2
      exact ⟨A, hA, hzA, by
        linear_combination -resRing hA u₁ * hc + resRing hA u₂ * hc + c₁ * m1 + c₂ * m2⟩
    choose A hA hzA heq using haff
    refine module_section_ext (structModule T) A O
      (fun z hz => Opens.mem_iSup.mpr ⟨⟨z, hz⟩, hzA ⟨z, hz⟩⟩) fun z => ?_
    change resRing inf_le_left u₁ = resRing inf_le_left u₂
    rw [← resRing_comp (inf_le_right : O ⊓ A z ≤ A z) (hA z), heq z, resRing_comp]
  let C : Cocycle T T :=
    { V := Wt
      cov := fun t _ => Opens.mem_iSup.mpr ⟨t, htWt t⟩
      c := cij
      refl := fun i => cancel_p i (inf_le_left : Wt i ⊓ Wt i ≤ Wt i) (cij i i).val 1
        (by
          have h := hcij1 i i
          simp only [LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one] at h
          rw [one_mul]; exact h.symm)
        (by
          have h := hcij2 i i
          simp only [LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one] at h
          rw [one_mul]; exact h.symm)
      trans := fun i j k {O} hOi hOj hOk =>
        cancel_p i hOi
          (resRing (le_inf hOj hOk) (cij j k).val * resRing (le_inf hOi hOj) (cij i j).val)
          (resRing (le_inf hOi hOk) (cij i k).val)
          (by
            let O' : X.Opens := (Ut i ⊓ Ut j) ⊓ Ut k
            have hOO' : O ≤ f ⁻¹ᵁ O' :=
              le_inf (le_inf (hOi.trans (hWUt i)) (hOj.trans (hWUt j))) (hOk.trans (hWUt k))
            have h1 : O' ≤ Ut i := inf_le_left.trans inf_le_left
            have h2 : O' ≤ Ut j := inf_le_left.trans inf_le_right
            have h3 : O' ≤ Ut k := inf_le_right
            have e12 := congrArg (resRing (le_inf hOi hOj)) (hcij1 i j)
            have e23 := congrArg (resRing (le_inf hOj hOk)) (hcij1 j k)
            have e13 := congrArg (resRing (le_inf hOi hOk)) (hcij1 i k)
            simp only [map_mul, resRing_comp,
              ← pullRing_res f (le_inf h1 h2) (le_inf hOi hOj)
                (le_inf (inf_le_left.trans (hWUt i)) (inf_le_right.trans (hWUt j))) hOO',
              ← pullRing_res f (le_inf h2 h3) (le_inf hOj hOk)
                (le_inf (inf_le_left.trans (hWUt j)) (inf_le_right.trans (hWUt k))) hOO',
              ← pullRing_res f (le_inf h1 h3) (le_inf hOi hOk)
                (le_inf (inf_le_left.trans (hWUt i)) (inf_le_right.trans (hWUt k))) hOO']
              at e12 e23 e13
            have htr : resRing (le_inf h2 h3)
                  (((tLt k).res inf_le_right).transUnit ((tLt j).res inf_le_left)).val *
                resRing (le_inf h1 h2)
                  (((tLt j).res inf_le_right).transUnit ((tLt i).res inf_le_left)).val =
                resRing (le_inf h1 h3)
                  (((tLt k).res inf_le_right).transUnit ((tLt i).res inf_le_left)).val := by
              exact LocalTriv.transUnit_cocycle_rev (tLt i) (tLt j) (tLt k) h1 h2 h3
            have hunit : IsUnit (pullRing f hOO' (resRing (le_inf h1 h3)
                (((tLt k).res inf_le_right).transUnit ((tLt i).res inf_le_left)).val)) :=
              (((tLt k).res inf_le_right).transUnit ((tLt i).res inf_le_left)).isUnit.map
                ((pullRing f hOO').toMonoidHom.comp (resRing (le_inf h1 h3)).toMonoidHom)
            apply hunit.mul_left_cancel
            have htr' := congrArg (pullRing f hOO') htr
            rw [map_mul] at htr'
            calc _ = resRing (le_inf hOj hOk) (cij j k).val *
                pullRing f hOO' (resRing (le_inf h2 h3)
                  (((tLt k).res inf_le_right).transUnit ((tLt j).res inf_le_left)).val) *
                (resRing (le_inf hOi hOj) (cij i j).val *
                  pullRing f hOO' (resRing (le_inf h1 h2)
                    (((tLt j).res inf_le_right).transUnit ((tLt i).res inf_le_left)).val) *
                  resRing hOi (p1t i)) := by rw [← htr']; ring
              _ = resRing hOk (p1t k) := by rw [← e12, ← e23]
              _ = _ := by rw [e13]; ring)
          (by
            let O' : X.Opens := (Ut i ⊓ Ut j) ⊓ Ut k
            have hOO' : O ≤ f ⁻¹ᵁ O' :=
              le_inf (le_inf (hOi.trans (hWUt i)) (hOj.trans (hWUt j))) (hOk.trans (hWUt k))
            have h1 : O' ≤ Ut i := inf_le_left.trans inf_le_left
            have h2 : O' ≤ Ut j := inf_le_left.trans inf_le_right
            have h3 : O' ≤ Ut k := inf_le_right
            have e12 := congrArg (resRing (le_inf hOi hOj)) (hcij2 i j)
            have e23 := congrArg (resRing (le_inf hOj hOk)) (hcij2 j k)
            have e13 := congrArg (resRing (le_inf hOi hOk)) (hcij2 i k)
            simp only [map_mul, resRing_comp,
              ← pullRing_res f (le_inf h1 h2) (le_inf hOi hOj)
                (le_inf (inf_le_left.trans (hWUt i)) (inf_le_right.trans (hWUt j))) hOO',
              ← pullRing_res f (le_inf h2 h3) (le_inf hOj hOk)
                (le_inf (inf_le_left.trans (hWUt j)) (inf_le_right.trans (hWUt k))) hOO',
              ← pullRing_res f (le_inf h1 h3) (le_inf hOi hOk)
                (le_inf (inf_le_left.trans (hWUt i)) (inf_le_right.trans (hWUt k))) hOO']
              at e12 e23 e13
            have htr : resRing (le_inf h2 h3)
                  (((tDt k).res inf_le_right).transUnit ((tDt j).res inf_le_left)).val *
                resRing (le_inf h1 h2)
                  (((tDt j).res inf_le_right).transUnit ((tDt i).res inf_le_left)).val =
                resRing (le_inf h1 h3)
                  (((tDt k).res inf_le_right).transUnit ((tDt i).res inf_le_left)).val := by
              exact LocalTriv.transUnit_cocycle_rev (tDt i) (tDt j) (tDt k) h1 h2 h3
            have hunit : IsUnit (pullRing f hOO' (resRing (le_inf h1 h3)
                (((tDt k).res inf_le_right).transUnit ((tDt i).res inf_le_left)).val)) :=
              (((tDt k).res inf_le_right).transUnit ((tDt i).res inf_le_left)).isUnit.map
                ((pullRing f hOO').toMonoidHom.comp (resRing (le_inf h1 h3)).toMonoidHom)
            apply hunit.mul_left_cancel
            have htr' := congrArg (pullRing f hOO') htr
            rw [map_mul] at htr'
            calc _ = resRing (le_inf hOj hOk) (cij j k).val *
                pullRing f hOO' (resRing (le_inf h2 h3)
                  (((tDt k).res inf_le_right).transUnit ((tDt j).res inf_le_left)).val) *
                (resRing (le_inf hOi hOj) (cij i j).val *
                  pullRing f hOO' (resRing (le_inf h1 h2)
                    (((tDt j).res inf_le_right).transUnit ((tDt i).res inf_le_left)).val) *
                  resRing hOi (p2t i)) := by rw [← htr']; ring
              _ = resRing hOk (p2t k) := by rw [← e12, ← e23]
              _ = _ := by rw [e13]; ring) }
  obtain ⟨qG, hqG⟩ := mkCocycleKoszulQuot D hL s f C Ut hWUt tLt tDt p1t p2t hrelt hcij1 hcij2
  have hEpiG : Epi qG := by
    have hpt : ∀ z : T, ∃ (A : T.Opens), z ∈ A ∧ IsAffineOpen A ∧ A ≤ Wt z := fun z => by
      obtain ⟨A, hAffA, hzA, hA⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens (htWt z)
      exact ⟨A, hzA, hAffA, hA⟩
    choose A hzA hAffA hAW using hpt
    refine epi_of_local_cancel qG A (fun z _ => Opens.mem_iSup.mpr ⟨z, hzA z⟩)
      fun z Z α β hαβ A' hA' n => ?_
    obtain ⟨c₁, c₂, hc⟩ := hspan_t z (A z) (hAffA z) (hAW z)
    have hAU : A z ≤ f ⁻¹ᵁ Ut z := (hAW z).trans (hWUt z)
    let τQ := (cocycleTriv C z).res (hAW z)
    have hp1A : locP1 D qG (tLt z) hAU τQ = resRing (hAW z) (p1t z) := by
      have hr := locP1_res D qG le_rfl (tLt z) (hAW z) (hWUt z) hAU (cocycleTriv C z)
      simp only [LocalTriv.res_refl] at hr; exact hr.trans (congrArg _ (hqG z).1)
    have hp2A : locP2 D qG (tDt z) hAU τQ = resRing (hAW z) (p2t z) := by
      have hr := locP2_res D qG le_rfl (tDt z) (hAW z) (hWUt z) hAU (cocycleTriv C z)
      simp only [LocalTriv.res_refl] at hr; exact hr.trans (congrArg _ (hqG z).2)
    rw [← hp1A, ← hp2A] at hc
    rcases quotAdj_comp D qG α with ⟨ha1, ha2⟩
    rcases quotAdj_comp D qG β with ⟨hb1, hb2⟩
    have he1 : α.app (A z)
        (resMod (cocycleMod C) hAU (pushApp (quotAdj1 D qG) (Ut z) (tLt z).gen)) =
        β.app (A z) (resMod (cocycleMod C) hAU (pushApp (quotAdj1 D qG) (Ut z) (tLt z).gen)) := by
      rw [hom_res α hAU, hom_res β hAU]
      have hq1 : quotAdj1 D qG ≫ (Scheme.Modules.pushforward f).map α =
          quotAdj1 D qG ≫ (Scheme.Modules.pushforward f).map β := by rw [← ha1, ← hb1, hαβ]
      exact congrArg (resMod Z hAU) (ConcreteCategory.congr_hom
        (congrArg (fun k : L ⟶ _ => k.app (Ut z)) hq1) (tLt z).gen)
    have he2 : α.app (A z)
        (resMod (cocycleMod C) hAU (pushApp (quotAdj2 D qG) (Ut z) (tDt z).gen)) =
        β.app (A z) (resMod (cocycleMod C) hAU (pushApp (quotAdj2 D qG) (Ut z) (tDt z).gen)) := by
      rw [hom_res α hAU, hom_res β hAU]
      have hq2 : quotAdj2 D qG ≫ (Scheme.Modules.pushforward f).map α =
          quotAdj2 D qG ≫ (Scheme.Modules.pushforward f).map β := by rw [← ha2, ← hb2, hαβ]
      exact congrArg (resMod Z hAU) (ConcreteCategory.congr_hom
        (congrArg (fun k : D.lineBundle ⟶ _ => k.app (Ut z)) hq2) (tDt z).gen)
    have hgen : τQ.gen =
        c₁ • resMod (cocycleMod C) hAU (pushApp (quotAdj1 D qG) (Ut z) (tLt z).gen) +
        c₂ • resMod (cocycleMod C) hAU (pushApp (quotAdj2 D qG) (Ut z) (tDt z).gen) := by
      rw [← τQ.smul_coord_self (resMod _ hAU (pushApp (quotAdj1 D qG) _ _)),
        ← τQ.smul_coord_self (resMod _ hAU (pushApp (quotAdj2 D qG) _ _)),
        smul_smul, smul_smul, ← add_smul]
      dsimp only [locP1, locP2] at hc; rw [hc, one_smul]
    have hgαβ : α.app (A z) τQ.gen = β.app (A z) τQ.gen := by
      rw [hgen, map_add, map_add, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
        Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, he1, he2]
    rw [← τQ.smul_coord hA' n, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      hom_res α hA', hom_res β hA', hgαβ]
  let ptG : KoszulPt D L s T :=
    mkKoszulPt D L s f (cocycleMod C) (isLineBundle_cocycleMod C) qG hEpiG
  have hresW : ∀ t : T, F.map (Wt t).ι.op ptG = F.map (gt t).op (x (𝒰.f (jt t)) (.mk (jt t))) := by
    intro t
    have := hEpiG; have := hqWt t
    rw [hptWt t]
    change koszulPtMap D L s (Wt t).ι ptG = _
    rw [koszulPtMap_mk]
    have htop : (⊤ : (Wt t : Scheme.{u}).Opens) ≤ (Wt t).ι ⁻¹ᵁ Wt t := fun z _ => z.2
    let τG := ((cocycleTriv C t).pullback (Wt t).ι).1.res htop
    obtain ⟨α, hα⟩ := isoOfMatchingTriv (fun _ : PUnit.{u + 1} => (⊤ : (Wt t : Scheme.{u}).Opens))
      (fun _ _ => Opens.mem_iSup.mpr ⟨PUnit.unit, trivial⟩)
      (fun _ => τG) (fun _ => unitLocalTriv (Wt t : Scheme.{u}) ⊤)
      (fun _ _ => by simp only [LocalTriv.transUnit_refl])
    refine (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨rfl, α, ?_⟩
    change 𝟙 _ ≫ pullbackQuotHom qG (Wt t).ι rfl ≫ α.hom = qWt t
    rw [Category.id_comp]
    have htr1 : ((τG.ofIso α).transUnit (unitLocalTriv (Wt t : Scheme.{u}) ⊤)).val = 1 := by
      change (unitLocalTriv (Wt t : Scheme.{u}) ⊤).coord le_rfl (α.hom.app ⊤ τG.gen) = 1
      rw [hα PUnit.unit]; rfl
    have htopU : (⊤ : (Wt t : Scheme.{u}).Opens) ≤ ((Wt t).ι ≫ f) ⁻¹ᵁ Ut t :=
      fun z _ => hWUt t z.2
    have he1 : locP1 D (pullbackQuotHom qG (Wt t).ι rfl ≫ α.hom) (tLt t) htopU
        (unitLocalTriv _ ⊤) = locP1 D (qWt t) (tLt t) htopU (unitLocalTriv _ ⊤) := by
      have hlr := locP1_res D (pullbackQuotHom qG (Wt t).ι rfl) le_rfl (tLt t) htop
        (fun _ hz => hWUt t hz) htopU ((cocycleTriv C t).pullback (Wt t).ι).1
      simp only [LocalTriv.res_refl] at hlr
      rw [locP1_change D _ (tLt t) (tLt t) htopU (τG.ofIso α) (unitLocalTriv _ ⊤),
        htr1, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
        (locP_ofIso D _ α (tLt t) (tDt t) htopU τG).1, hlr,
        (locP_pullback D qG (Wt t).ι rfl (tLt t) (tDt t) (hWUt t) (cocycleTriv C t)).1,
        (hqG t).1, opens_iota_app_self (Wt t) htop, hp1Wt t]
    have he2 : locP2 D (pullbackQuotHom qG (Wt t).ι rfl ≫ α.hom) (tDt t) htopU
        (unitLocalTriv _ ⊤) = locP2 D (qWt t) (tDt t) htopU (unitLocalTriv _ ⊤) := by
      have hlr := locP2_res D (pullbackQuotHom qG (Wt t).ι rfl) le_rfl (tDt t) htop
        (fun _ hz => hWUt t hz) htopU ((cocycleTriv C t).pullback (Wt t).ι).1
      simp only [LocalTriv.res_refl] at hlr
      rw [locP2_change D _ (tDt t) (tDt t) htopU (τG.ofIso α) (unitLocalTriv _ ⊤),
        htr1, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
        (locP_ofIso D _ α (tLt t) (tDt t) htopU τG).2, hlr,
        (locP_pullback D qG (Wt t).ι rfl (tLt t) (tDt t) (hWUt t) (cocycleTriv C t)).2,
        (hqG t).2, opens_iota_app_self (Wt t) htop, hp2Wt t]
    refine koszulQuot_eq_of_locP D hL (hLBunit _) (fun U tL tD V hVU tQ => ?_)
      (fun U tL tD V hVU tQ => ?_)
    · have hVU' : V ≤ ((Wt t).ι ≫ f) ⁻¹ᵁ (U ⊓ Ut t) :=
        le_inf hVU (le_top.trans htopU)
      rw [← resRing_id _ (locP1 D _ tL hVU tQ), ← resRing_id _ (locP1 D (qWt t) tL hVU tQ),
        ← locP1_res D _ (inf_le_left : U ⊓ Ut t ≤ U) tL le_rfl hVU hVU' tQ,
        ← locP1_res D (qWt t) (inf_le_left : U ⊓ Ut t ≤ U) tL le_rfl hVU hVU' tQ,
        locP1_change D _ ((tLt t).res inf_le_right) (tL.res inf_le_left) hVU'
          ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
        locP1_change D (qWt t) ((tLt t).res inf_le_right) (tL.res inf_le_left) hVU'
          ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
        locP1_res D _ inf_le_right (tLt t) le_top htopU hVU' (unitLocalTriv _ ⊤),
        locP1_res D (qWt t) inf_le_right (tLt t) le_top htopU hVU' (unitLocalTriv _ ⊤), he1]
    · have hVU' : V ≤ ((Wt t).ι ≫ f) ⁻¹ᵁ (U ⊓ Ut t) :=
        le_inf hVU (le_top.trans htopU)
      rw [← resRing_id _ (locP2 D _ tD hVU tQ), ← resRing_id _ (locP2 D (qWt t) tD hVU tQ),
        ← locP2_res D _ (inf_le_left : U ⊓ Ut t ≤ U) tD le_rfl hVU hVU' tQ,
        ← locP2_res D (qWt t) (inf_le_left : U ⊓ Ut t ≤ U) tD le_rfl hVU hVU' tQ,
        locP2_change D _ ((tDt t).res inf_le_right) (tD.res inf_le_left) hVU'
          ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
        locP2_change D (qWt t) ((tDt t).res inf_le_right) (tD.res inf_le_left) hVU'
          ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
        locP2_res D _ inf_le_right (tDt t) le_top htopU hVU' (unitLocalTriv _ ⊤),
        locP2_res D (qWt t) inf_le_right (tDt t) le_top htopU hVU' (unitLocalTriv _ ⊤), he2]
  have hvalid : ∀ j, F.map (𝒰.f j).op ptG = x (𝒰.f j) (.mk j) := by
    intro j
    have := hEpiG
    let xj := x (𝒰.f j) (.mk j)
    obtain ⟨a, ha⟩ := Quotient.exists_rep xj.2
    have : Epi a.q := a.epi
    have hxj : xj = mkKoszulPt D L s (𝒰.f j ≫ f) (cocycleMod a.C) (isLineBundle_cocycleMod a.C)
        ((Scheme.Modules.pullbackCongr (hfj j)).hom.app _ ≫ a.q)
        (epi_comp _ _) := by
      rcases (toSmallQuot D L s xj.1 (cocycleMod a.C) (isLineBundle_cocycleMod a.C) a.q a.epi).2
        with ⟨β, hβ⟩
      have h0 : xj = mkKoszulPt D L s xj.1 (cocycleMod a.C) (isLineBundle_cocycleMod a.C)
          a.q a.epi := Sigma.ext rfl (heq_of_eq (ha.symm.trans (Quotient.sound ⟨β, hβ⟩)))
      exact h0.trans ((mkKoszulPt_eq_iff _ _ _ _).mpr ⟨(hfj j).symm, Iso.refl _, by
        simp only [Iso.refl_hom, Category.comp_id]⟩)
    change koszulPtMap D L s (𝒰.f j) ptG = xj
    rw [koszulPtMap_mk, hxj]
    refine koszulPt_ext_on_opens hL _ _ _ _ (fun t : T => 𝒰.f j ⁻¹ᵁ Wt t)
      (fun y _ => Opens.mem_iSup.mpr ⟨(𝒰.f j).base y, htWt _⟩) fun t => ?_
    let V : (𝒰.X j).Opens := 𝒰.f j ⁻¹ᵁ Wt t
    have hrng : Set.range (V.ι ≫ 𝒰.f j) ⊆ Set.range (Wt t).ι := by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact z.2
    let l : (V : Scheme.{u}) ⟶ (Wt t : Scheme.{u}) :=
      IsOpenImmersion.lift (Wt t).ι (V.ι ≫ 𝒰.f j) hrng
    have hl : l ≫ (Wt t).ι = V.ι ≫ 𝒰.f j :=
      IsOpenImmersion.lift_fac (Wt t).ι (V.ι ≫ 𝒰.f j) hrng
    have h1 : koszulPtMap D L s V.ι (F.map (𝒰.f j).op ptG) =
        F.map l.op (F.map (Wt t).ι.op ptG) := by
      change (F.map (𝒰.f j).op ≫ F.map V.ι.op) ptG = (F.map (Wt t).ι.op ≫ F.map l.op) ptG
      rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hl]
    have h2 : koszulPtMap D L s V.ι xj = F.map (l ≫ gt t).op (x (𝒰.f (jt t)) (.mk (jt t))) :=
      hx V.ι (l ≫ gt t) (.mk j) (.mk (jt t)) (by rw [Category.assoc, hgft t, hl])
    rw [← koszulPtMap_mk, ← hxj, h2, op_comp, F.map_comp]
    exact h1.trans (congrArg (F.map l.op) (hresW t))
  refine ⟨ptG, ?_, ?_⟩
  · rintro Z _ ⟨j⟩; exact hvalid j
  · rintro ⟨f', qv'⟩ h'
    obtain ⟨a', ha'⟩ := Quotient.exists_rep qv'
    have : Epi a'.q := a'.epi
    have hf' : f' = f := 𝒰.hom_ext _ _ fun j =>
      (congrArg Sigma.fst (h' (𝒰.f j) (.mk j))).trans (hfj j).symm
    subst hf'
    have hpt' : (⟨f, qv'⟩ : KoszulPt D L s T) =
        mkKoszulPt D L s f (cocycleMod a'.C) (isLineBundle_cocycleMod a'.C) a'.q a'.epi := by
      rcases (toSmallQuot D L s f (cocycleMod a'.C) (isLineBundle_cocycleMod a'.C) a'.q a'.epi).2
        with ⟨β, hβ⟩
      exact Sigma.ext rfl (heq_of_eq (ha'.symm.trans (Quotient.sound ⟨β, hβ⟩)))
    rw [hpt']
    symm
    refine koszulPt_ext_on_opens hL _ _ _ _ Wt C.cov fun t => ?_
    change F.map (Wt t).ι.op ptG = F.map (Wt t).ι.op _
    rw [← hpt', hresW t, ← hgft t, op_comp, F.map_comp]
    exact congrArg (F.map (gt t).op) (h' (𝒰.f (jt t)) (.mk (jt t))).symm

/-- Affine chart `Spec(R[X] / (u + v X))` representing pairs `(g₀ : T ⟶ Spec R, y)` with
`u + v y = 0`. -/
private abbrev ChartRing (R : Type u) [CommRing R] (u₀ v₀ : R) : Type u :=
  Polynomial R ⧸
    Ideal.span ({Polynomial.C u₀ + Polynomial.C v₀ * Polynomial.X} : Set (Polynomial R))

private noncomputable def affineChart (R : Type u) [CommRing R] (u₀ v₀ : R) : Scheme.{u} :=
  Spec (CommRingCat.of (ChartRing R u₀ v₀))

private noncomputable def chartHomEquiv {R : Type u} [CommRing R] (u₀ v₀ : R) (T : Scheme.{u}) :
    (T ⟶ affineChart R u₀ v₀) ≃
      { p : (T ⟶ Spec (CommRingCat.of R)) × Γ(T, ⊤) //
          p.1.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv u₀) +
            p.1.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv v₀) * p.2 = 0 } := by
  let I : Ideal (Polynomial R) :=
    Ideal.span ({Polynomial.C u₀ + Polynomial.C v₀ * Polynomial.X} : Set (Polynomial R))
  let ringEq : (CommRingCat.of (ChartRing R u₀ v₀) ⟶ Γ(T, ⊤)) ≃
      { p : (CommRingCat.of R ⟶ Γ(T, ⊤)) × Γ(T, ⊤) // p.1 u₀ + p.1 v₀ * p.2 = 0 } :=
    { toFun := fun φ =>
        let mkP : Polynomial R →+* ChartRing R u₀ v₀ := Ideal.Quotient.mk I
        let ψ : Polynomial R →+* Γ(T, ⊤) := φ.hom.comp mkP
        ⟨(CommRingCat.ofHom (ψ.comp Polynomial.C), ψ Polynomial.X), by
          change ψ (Polynomial.C u₀) + ψ (Polynomial.C v₀) * ψ Polynomial.X = 0
          rw [← map_mul, ← map_add]
          change φ.hom (Ideal.Quotient.mk I (Polynomial.C u₀ + Polynomial.C v₀ * Polynomial.X)) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
            map_zero]⟩
      invFun := fun ⟨⟨ρ, y⟩, h⟩ =>
        let ev : Polynomial R →+* Γ(T, ⊤) := Polynomial.eval₂RingHom ρ.hom y
        CommRingCat.ofHom (Ideal.Quotient.lift I ev fun p hp => by
          rw [Ideal.mem_span_singleton] at hp
          rcases hp with ⟨q, rfl⟩
          rw [map_mul, map_add, map_mul]
          have hc1 : ev (Polynomial.C u₀) = ρ u₀ := Polynomial.eval₂_C ρ.hom y
          have hc2 : ev (Polynomial.C v₀) = ρ v₀ := Polynomial.eval₂_C ρ.hom y
          have hx : ev Polynomial.X = y := Polynomial.eval₂_X ρ.hom y
          rw [hc1, hc2, hx, h, zero_mul])
      left_inv := fun φ => CommRingCat.hom_ext (RingHom.ext fun z =>
        Quotient.inductionOn' z fun p => by
          change Polynomial.eval₂RingHom ((φ.hom.comp (Ideal.Quotient.mk I)).comp Polynomial.C)
            (φ.hom (Ideal.Quotient.mk I Polynomial.X)) p = φ.hom (Ideal.Quotient.mk I p)
          induction p using Polynomial.induction_on' with
          | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | monomial n r =>
            rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, RingHom.comp_apply,
              RingHom.comp_apply, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
              Polynomial.C_mul_X_pow_eq_monomial])
      right_inv := fun ⟨⟨ρ, y⟩, _⟩ => Subtype.ext (Prod.ext
        (CommRingCat.hom_ext (RingHom.ext fun r => Polynomial.eval₂_C ρ.hom y))
        (Polynomial.eval₂_X ρ.hom y)) }
  let specEq (S : CommRingCat.{u}) : (T ⟶ Spec S) ≃ (S ⟶ Γ(T, ⊤)) :=
    { toFun := fun g => (Scheme.ΓSpecIso S).inv ≫ g.appTop
      invFun := fun φ => T.toSpecΓ ≫ Spec.map φ
      left_inv := fun g => by
        change T.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso S).inv ≫ g.appTop) = g
        rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
          toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
      right_inv := fun φ => by
        change (Scheme.ΓSpecIso S).inv ≫ (Spec.map φ).appTop ≫ T.toSpecΓ.appTop = φ
        rw [Scheme.toSpecΓ_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc φ,
          Iso.inv_hom_id, Category.comp_id] }
  exact (specEq (CommRingCat.of (ChartRing R u₀ v₀))).trans
    (ringEq.trans
      { toFun := fun ⟨⟨ρ, y⟩, h⟩ => ⟨((specEq (CommRingCat.of R)).symm ρ, y), by
          have hr : ∀ r : R,
              ((specEq (CommRingCat.of R)).symm ρ).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) = ρ r := fun r =>
            ConcreteCategory.congr_hom ((specEq (CommRingCat.of R)).right_inv ρ) r
          rwa [hr, hr]⟩
        invFun := fun ⟨⟨g₀, y⟩, h⟩ => ⟨(specEq (CommRingCat.of R) g₀, y), h⟩
        left_inv := fun ⟨⟨ρ, y⟩, _⟩ => Subtype.ext (Prod.ext
          ((specEq (CommRingCat.of R)).right_inv ρ) rfl)
        right_inv := fun ⟨⟨g₀, y⟩, _⟩ => Subtype.ext (Prod.ext
          ((specEq (CommRingCat.of R)).left_inv g₀) rfl) })

private lemma chartHomEquiv_comp {R : Type u} [CommRing R] (u₀ v₀ : R) {S T : Scheme.{u}}
    (k : S ⟶ T) (g : T ⟶ affineChart R u₀ v₀) :
    ((chartHomEquiv u₀ v₀ S) (k ≫ g)).1 =
      (k ≫ ((chartHomEquiv u₀ v₀ T) g).1.1, k.appTop ((chartHomEquiv u₀ v₀ T) g).1.2) := by
  refine Prod.ext ?_ rfl
  let φ : CommRingCat.of (ChartRing R u₀ v₀) ⟶ Γ(T, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (ChartRing R u₀ v₀))).inv ≫ g.appTop
  let ρ : CommRingCat.of R ⟶ Γ(T, ⊤) :=
    CommRingCat.ofHom Polynomial.C ≫
      CommRingCat.ofHom
        (Ideal.Quotient.mk (Ideal.span {Polynomial.C u₀ + Polynomial.C v₀ * Polynomial.X})) ≫ φ
  change S.toSpecΓ ≫ Spec.map (ρ ≫ k.appTop) = k ≫ (T.toSpecΓ ≫ Spec.map ρ)
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc k]

/-- Affine chart index `i = (⟨U, hAff, htL, htD⟩, b)` covering `koszulPresheaf D hL s`. -/
private abbrev ChartIdx {X : Scheme.{u}} (D : EffectiveCartierDivisor X) (L : X.Modules) : Type u :=
  { U : X.Opens // IsAffineOpen U ∧ Nonempty (LocalTriv L U) ∧
      Nonempty (LocalTriv D.lineBundle U) } × Bool

private noncomputable def chartScheme {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) : ChartIdx D L → Scheme.{u}
  | (cU, false) => affineChart Γ(X, cU.1) (secCoord cU.2.2.1.some s)
      (homCoord cU.2.2.2.some D.canonicalHom)
  | (cU, true) => affineChart Γ(X, cU.1) (homCoord cU.2.2.2.some D.canonicalHom)
      (secCoord cU.2.2.1.some s)

/-- Build a global-trivial-line-bundle element of `KoszulPt D L s T` from `f : T ⟶ X` with
`⊤ ≤ f ⁻¹ᵁ U` and `(p₁, p₂) ∈ Γ(T, ⊤)²` having `1` in one coordinate. -/
private lemma exists_unitKoszulQuot {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    (f : T ⟶ X) (hfU : (⊤ : T.Opens) ≤ f ⁻¹ᵁ U) (p₁ p₂ : Γ(T, ⊤))
    (hrel : pullRing f hfU (secCoord tL s) * p₁ +
      pullRing f hfU (homCoord tD D.canonicalHom) * p₂ = 0)
    (h1 : p₁ = 1 ∨ p₂ = 1) :
    ∃ q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ structModule T,
      Epi q ∧
      locP1 D q tL hfU (unitLocalTriv T ⊤) = p₁ ∧
      locP2 D q tD hfU (unitLocalTriv T ⊤) = p₂ := by
  let C : Cocycle T (ULift.{u} Unit) :=
    { V := fun _ => ⊤
      cov := fun _ _ => Opens.mem_iSup.mpr ⟨⟨()⟩, trivial⟩
      c := fun _ _ => 1
      refl := fun _ => rfl
      trans := fun _ _ _ {_} _ _ _ => by simp only [Units.val_one, map_one, mul_one] }
  obtain ⟨qC, hqC⟩ := mkCocycleKoszulQuot D hL s f C (fun _ => U) (fun _ => hfU)
    (fun _ => tL) (fun _ => tD) (fun _ => p₁) (fun _ => p₂) (fun _ => hrel)
    (fun _ _ => by
      simp only [C, Units.val_one, LocalTriv.transUnit_refl, map_one, one_mul])
    (fun _ _ => by
      simp only [C, Units.val_one, LocalTriv.transUnit_refl, map_one, one_mul])
  obtain ⟨α, hα⟩ := isoOfMatchingTriv (fun _ : ULift.{u} Unit => (⊤ : T.Opens)) C.cov
    (cocycleTriv C) (fun _ => unitLocalTriv T ⊤)
    (fun a b => by rw [cocycleTriv_transUnit C a b, LocalTriv.transUnit_refl])
  let q := qC ≫ α.hom
  have htr1 : (((cocycleTriv C ⟨()⟩).ofIso α).transUnit (unitLocalTriv T ⊤)).val = 1 := by
    change (unitLocalTriv T ⊤).coord le_rfl (α.hom.app ⊤ (cocycleTriv C ⟨()⟩).gen) = 1
    rw [hα ⟨()⟩]; rfl
  have hp1 : locP1 D q tL hfU (unitLocalTriv T ⊤) = p₁ := by
    rw [locP1_change D q tL tL hfU ((cocycleTriv C ⟨()⟩).ofIso α) (unitLocalTriv T ⊤),
      htr1, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
      (locP_ofIso D qC α tL tD hfU (cocycleTriv C ⟨()⟩)).1, (hqC ⟨()⟩).1]
  have hp2 : locP2 D q tD hfU (unitLocalTriv T ⊤) = p₂ := by
    rw [locP2_change D q tD tD hfU ((cocycleTriv C ⟨()⟩).ofIso α) (unitLocalTriv T ⊤),
      htr1, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
      (locP_ofIso D qC α tL tD hfU (cocycleTriv C ⟨()⟩)).2, (hqC ⟨()⟩).2]
  have hEpi : Epi q := by
    refine epi_of_local_cancel q (fun _ : Unit => (⊤ : T.Opens))
      (fun _ _ => Opens.mem_iSup.mpr ⟨(), trivial⟩) fun _ Z β₁ β₂ hβ W _ n => ?_
    rcases quotAdj_comp D q β₁ with ⟨ha1, ha2⟩
    rcases quotAdj_comp D q β₂ with ⟨hb1, hb2⟩
    let oneT : Γ(T, ⊤) := 1
    have h1eq : β₁.app ⊤ oneT = β₂.app ⊤ oneT := by
      rcases h1 with hp11 | hp21
      · have hm : resMod (structModule T) hfU (pushApp (quotAdj1 D q) U tL.gen) = oneT :=
          hp1.trans hp11
        rw [← hm, hom_res β₁ hfU, hom_res β₂ hfU]
        have hq1 : quotAdj1 D q ≫ (Scheme.Modules.pushforward f).map β₁ =
            quotAdj1 D q ≫ (Scheme.Modules.pushforward f).map β₂ := by rw [← ha1, ← hb1, hβ]
        exact congrArg (resMod Z hfU) (ConcreteCategory.congr_hom
          (congrArg (fun k : L ⟶ _ => k.app U) hq1) tL.gen)
      · have hm : resMod (structModule T) hfU (pushApp (quotAdj2 D q) U tD.gen) = oneT :=
          hp2.trans hp21
        rw [← hm, hom_res β₁ hfU, hom_res β₂ hfU]
        have hq2 : quotAdj2 D q ≫ (Scheme.Modules.pushforward f).map β₂ =
            quotAdj2 D q ≫ (Scheme.Modules.pushforward f).map β₁ := by rw [← ha2, ← hb2, hβ]
        exact congrArg (resMod Z hfU) (ConcreteCategory.congr_hom
          (congrArg (fun k : D.lineBundle ⟶ _ => k.app U) hq2.symm) tD.gen)
    rw [unitHom_app_apply β₁ W n, unitHom_app_apply β₂ W n]
    have hW1 : (1 : Γ(T, W)) = resMod (structModule T) (le_top : W ≤ ⊤) oneT :=
      (map_one (resRing le_top)).symm
    have hr1 := hom_res β₁ (le_top : W ≤ ⊤) oneT
    have hr2 := hom_res β₂ (le_top : W ≤ ⊤) oneT
    rw [hW1, hr1, hr2, h1eq]
  exact ⟨q, hEpi, hp1, hp2⟩

private noncomputable def mkUnitKoszulQuot {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    (f : T ⟶ X) (hfU : (⊤ : T.Opens) ≤ f ⁻¹ᵁ U) (p₁ p₂ : Γ(T, ⊤))
    (hrel : pullRing f hfU (secCoord tL s) * p₁ +
      pullRing f hfU (homCoord tD D.canonicalHom) * p₂ = 0)
    (h1 : p₁ = 1 ∨ p₂ = 1) :
    { q : (Scheme.Modules.pullback f).obj (koszulCoker D L s) ⟶ structModule T //
        Epi q ∧
        locP1 D q tL hfU (unitLocalTriv T ⊤) = p₁ ∧
        locP2 D q tD hfU (unitLocalTriv T ⊤) = p₂ } :=
  let h := exists_unitKoszulQuot D hL s tL tD f hfU p₁ p₂ hrel h1
  ⟨h.choose, h.choose_spec⟩

private lemma pullRing_comp_fromSpec {X T : Scheme.{u}} {U : X.Opens} (hAff : IsAffineOpen U)
    (g₀ : T ⟶ Spec Γ(X, U)) (r : Γ(X, U)) :
    pullRing (g₀ ≫ hAff.fromSpec) (fun z _ => (hAff.isoSpec.inv.base (g₀.base z)).2) r =
      g₀.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv r) := by
  have heqop : (eqToHom (by rw [hAff.fromSpec_preimage_self])).op =
      (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ U ≤ ⊤)).op := Subsingleton.elim _ _
  have hf := ConcreteCategory.congr_hom hAff.fromSpec_app_self r
  rw [heqop] at hf
  have h1 : (g₀ ≫ hAff.fromSpec).app U r = g₀.app (hAff.fromSpec ⁻¹ᵁ U)
      ((Spec Γ(X, U)).presheaf.map (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ U ≤ ⊤)).op
        ((Scheme.ΓSpecIso Γ(X, U)).inv r)) :=
    (ConcreteCategory.congr_hom (Scheme.Hom.comp_app g₀ hAff.fromSpec U) r).trans
      (congrArg (g₀.app _) hf)
  have h2 : g₀.app (hAff.fromSpec ⁻¹ᵁ U)
      ((Spec Γ(X, U)).presheaf.map (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ U ≤ ⊤)).op
        ((Scheme.ΓSpecIso Γ(X, U)).inv r)) =
      resRing (fun _ _ => trivial : g₀ ⁻¹ᵁ hAff.fromSpec ⁻¹ᵁ U ≤ g₀ ⁻¹ᵁ ⊤)
        (g₀.app ⊤ ((Scheme.ΓSpecIso Γ(X, U)).inv r)) :=
    ConcreteCategory.congr_hom (g₀.naturality (homOfLE (le_top : hAff.fromSpec ⁻¹ᵁ U ≤ ⊤)).op) _
  have hle : (⊤ : T.Opens) ≤ g₀ ⁻¹ᵁ hAff.fromSpec ⁻¹ᵁ U :=
    fun z _ => (hAff.isoSpec.inv.base (g₀.base z)).2
  change resRing hle ((g₀ ≫ hAff.fromSpec).app U r) = g₀.appTop _
  rw [h1, h2]
  have hcomp := resRing_comp hle
    (show g₀ ⁻¹ᵁ hAff.fromSpec ⁻¹ᵁ U ≤ g₀ ⁻¹ᵁ ⊤ from fun _ _ => trivial)
    (g₀.app ⊤ ((Scheme.ΓSpecIso Γ(X, U)).inv r))
  have hid : resRing (hle.trans
      (show g₀ ⁻¹ᵁ hAff.fromSpec ⁻¹ᵁ U ≤ g₀ ⁻¹ᵁ ⊤ from fun _ _ => trivial))
      (g₀.app ⊤ ((Scheme.ΓSpecIso Γ(X, U)).inv r)) =
      g₀.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv r) :=
    resRing_id (⊤ : T.Opens) (g₀.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv r))
  exact hcomp.trans hid

private lemma pullRing_congr {X T : Scheme.{u}} {f₁ f₂ : T ⟶ X} (hf : f₁ = f₂)
    {U : X.Opens} {W : T.Opens} (h₁ : W ≤ f₁ ⁻¹ᵁ U) (h₂ : W ≤ f₂ ⁻¹ᵁ U) (r : Γ(X, U)) :
    pullRing f₁ h₁ r = pullRing f₂ h₂ r := by
  subst hf; rfl

private lemma mkUnitKoszulPt_congr {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    (hLBU : IsLineBundle (structModule T))
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    {f f' : T ⟶ X} (hf : f = f') (hfU : (⊤ : T.Opens) ≤ f ⁻¹ᵁ U) (hfU' : (⊤ : T.Opens) ≤ f' ⁻¹ᵁ U)
    {p₁ p₁' p₂ p₂' : Γ(T, ⊤)} (hp₁ : p₁ = p₁') (hp₂ : p₂ = p₂')
    (hrel : pullRing f hfU (secCoord tL s) * p₁ +
      pullRing f hfU (homCoord tD D.canonicalHom) * p₂ = 0)
    (hrel' : pullRing f' hfU' (secCoord tL s) * p₁' +
      pullRing f' hfU' (homCoord tD D.canonicalHom) * p₂' = 0)
    (h1 : p₁ = 1 ∨ p₂ = 1) (h1' : p₁' = 1 ∨ p₂' = 1) :
    mkKoszulPt D L s f (structModule T) hLBU
      (mkUnitKoszulQuot D hL s tL tD f hfU p₁ p₂ hrel h1).1
      (mkUnitKoszulQuot D hL s tL tD f hfU p₁ p₂ hrel h1).2.1 =
    mkKoszulPt D L s f' (structModule T) hLBU
      (mkUnitKoszulQuot D hL s tL tD f' hfU' p₁' p₂' hrel' h1').1
      (mkUnitKoszulQuot D hL s tL tD f' hfU' p₁' p₂' hrel' h1').2.1 := by
  subst hf; subst hp₁; subst hp₂; rfl

private lemma mkUnitKoszulPt_nat {X T₁ T₂ : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    (hLBU : ∀ T : Scheme.{u}, IsLineBundle (structModule T))
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    (k : T₂ ⟶ T₁) (f : T₁ ⟶ X) (hfU : (⊤ : T₁.Opens) ≤ f ⁻¹ᵁ U) (p₁ p₂ : Γ(T₁, ⊤))
    (hrel1 : pullRing f hfU (secCoord tL s) * p₁ +
      pullRing f hfU (homCoord tD D.canonicalHom) * p₂ = 0)
    (h1 : p₁ = 1 ∨ p₂ = 1)
    (hrel2 : pullRing (k ≫ f) (fun _ _ => hfU trivial) (secCoord tL s) * k.appTop p₁ +
      pullRing (k ≫ f) (fun _ _ => hfU trivial) (homCoord tD D.canonicalHom) * k.appTop p₂ = 0)
    (h2 : k.appTop p₁ = 1 ∨ k.appTop p₂ = 1) :
    mkKoszulPt D L s (k ≫ f) (structModule T₂) (hLBU T₂)
      (mkUnitKoszulQuot D hL s tL tD (k ≫ f) _ (k.appTop p₁) (k.appTop p₂) hrel2 h2).1
      (mkUnitKoszulQuot D hL s tL tD (k ≫ f) _ (k.appTop p₁) (k.appTop p₂) hrel2 h2).2.1 =
    koszulPtMap D L s k (mkKoszulPt D L s f (structModule T₁) (hLBU T₁)
      (mkUnitKoszulQuot D hL s tL tD f hfU p₁ p₂ hrel1 h1).1
      (mkUnitKoszulQuot D hL s tL tD f hfU p₁ p₂ hrel1 h1).2.1) := by
  let q₁ := mkUnitKoszulQuot D hL s tL tD f hfU p₁ p₂ hrel1 h1
  let q₂ := mkUnitKoszulQuot D hL s tL tD (k ≫ f) (fun _ _ => hfU trivial)
    (k.appTop p₁) (k.appTop p₂) hrel2 h2
  have := q₁.2.1; have := q₂.2.1
  rw [koszulPtMap_mk]; symm
  let τk := ((unitLocalTriv T₁ ⊤).pullback k).1.res (le_top : ⊤ ≤ k ⁻¹ᵁ ⊤)
  obtain ⟨α, hα⟩ := isoOfMatchingTriv (fun _ : ULift.{u} Unit => (⊤ : T₂.Opens))
    (fun _ _ => Opens.mem_iSup.mpr ⟨⟨()⟩, trivial⟩)
    (fun _ => τk) (fun _ => unitLocalTriv T₂ ⊤)
    (fun _ _ => by simp only [LocalTriv.transUnit_refl])
  refine (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨rfl, α, ?_⟩
  change 𝟙 _ ≫ pullbackQuotHom q₁.1 k rfl ≫ α.hom = q₂.1; rw [Category.id_comp]
  have htr1 : ((τk.ofIso α).transUnit (unitLocalTriv T₂ ⊤)).val = 1 := by
    change (unitLocalTriv T₂ ⊤).coord le_rfl (α.hom.app ⊤ τk.gen) = 1
    rw [hα ⟨()⟩]; rfl
  have hfU2 : (⊤ : T₂.Opens) ≤ (k ≫ f) ⁻¹ᵁ U := fun _ _ => hfU trivial
  have e1 : locP1 D (pullbackQuotHom q₁.1 k rfl ≫ α.hom) tL hfU2 (unitLocalTriv _ ⊤) =
      locP1 D q₂.1 tL hfU2 (unitLocalTriv _ ⊤) := by
    rw [locP1_change D _ tL tL hfU2 (τk.ofIso α) (unitLocalTriv _ ⊤),
      htr1, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
      (locP_ofIso D _ α tL tD hfU2 τk).1, q₂.2.2.1]
    have hr1 := locP1_res D (pullbackQuotHom q₁.1 k rfl) le_rfl tL (le_top : ⊤ ≤ k ⁻¹ᵁ ⊤)
      (fun _ hx => hfU hx) hfU2 ((unitLocalTriv T₁ ⊤).pullback k).1
    rw [LocalTriv.res_refl] at hr1
    exact hr1.trans
      ((congrArg (resRing (le_top : ⊤ ≤ k ⁻¹ᵁ ⊤))
        (((locP_pullback D q₁.1 k rfl tL tD hfU (unitLocalTriv _ ⊤)).1).trans
          (congrArg (k.app ⊤) q₁.2.2.1))).trans
        (resRing_id (⊤ : T₂.Opens) (k.appTop p₁)))
  have e2 : locP2 D (pullbackQuotHom q₁.1 k rfl ≫ α.hom) tD hfU2 (unitLocalTriv _ ⊤) =
      locP2 D q₂.1 tD hfU2 (unitLocalTriv _ ⊤) := by
    rw [locP2_change D _ tD tD hfU2 (τk.ofIso α) (unitLocalTriv _ ⊤),
      htr1, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul,
      (locP_ofIso D _ α tL tD hfU2 τk).2, q₂.2.2.2]
    have hr2 := locP2_res D (pullbackQuotHom q₁.1 k rfl) le_rfl tD (le_top : ⊤ ≤ k ⁻¹ᵁ ⊤)
      (fun _ hx => hfU hx) hfU2 ((unitLocalTriv T₁ ⊤).pullback k).1
    rw [LocalTriv.res_refl] at hr2
    exact hr2.trans
      ((congrArg (resRing (le_top : ⊤ ≤ k ⁻¹ᵁ ⊤))
        (((locP_pullback D q₁.1 k rfl tL tD hfU (unitLocalTriv _ ⊤)).2).trans
          (congrArg (k.app ⊤) q₁.2.2.2))).trans
        (resRing_id (⊤ : T₂.Opens) (k.appTop p₂)))
  refine koszulQuot_eq_of_locP D hL (hLBU T₂) (fun O tLO tDO V hVO tQ => ?_)
    (fun O tLO tDO V hVO tQ => ?_)
  · have hVO' : V ≤ (k ≫ f) ⁻¹ᵁ (O ⊓ U) := le_inf hVO (le_top.trans hfU2)
    rw [← resRing_id _ (locP1 D _ tLO hVO tQ), ← resRing_id _ (locP1 D q₂.1 tLO hVO tQ),
      ← locP1_res D _ (inf_le_left : O ⊓ U ≤ O) tLO le_rfl hVO hVO' tQ,
      ← locP1_res D q₂.1 (inf_le_left : O ⊓ U ≤ O) tLO le_rfl hVO hVO' tQ,
      locP1_change D _ (tL.res inf_le_right) (tLO.res inf_le_left) hVO'
        ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
      locP1_change D q₂.1 (tL.res inf_le_right) (tLO.res inf_le_left) hVO'
        ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
      locP1_res D _ inf_le_right tL le_top hfU2 hVO' (unitLocalTriv _ ⊤),
      locP1_res D q₂.1 inf_le_right tL le_top hfU2 hVO' (unitLocalTriv _ ⊤), e1]
  · have hVO' : V ≤ (k ≫ f) ⁻¹ᵁ (O ⊓ U) := le_inf hVO (le_top.trans hfU2)
    rw [← resRing_id _ (locP2 D _ tDO hVO tQ), ← resRing_id _ (locP2 D q₂.1 tDO hVO tQ),
      ← locP2_res D _ (inf_le_left : O ⊓ U ≤ O) tDO le_rfl hVO hVO' tQ,
      ← locP2_res D q₂.1 (inf_le_left : O ⊓ U ≤ O) tDO le_rfl hVO hVO' tQ,
      locP2_change D _ (tD.res inf_le_right) (tDO.res inf_le_left) hVO'
        ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
      locP2_change D q₂.1 (tD.res inf_le_right) (tDO.res inf_le_left) hVO'
        ((unitLocalTriv _ ⊤).res le_top) (tQ.res le_rfl),
      locP2_res D _ inf_le_right tD le_top hfU2 hVO' (unitLocalTriv _ ⊤),
      locP2_res D q₂.1 inf_le_right tD le_top hfU2 hVO' (unitLocalTriv _ ⊤), e2]

/-- Open-immersion chart morphism `chartNat i : yoneda.obj (chartScheme i) ⟶ koszulPresheaf`. -/
private noncomputable def chartNat {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections) :
    (i : ChartIdx D L) → (yoneda.obj (chartScheme D L s i) ⟶ koszulPresheaf D hL s)
  | (cU, false) =>
    let U := cU.1
    let hAff := cU.2.1
    let tL := cU.2.2.1.some
    let tD := cU.2.2.2.some
    let sU := secCoord tL s
    let fU := homCoord tD D.canonicalHom
    let hLBU : ∀ T : Scheme.{u}, IsLineBundle (structModule T) := fun T =>
      (isLineBundle_iff_localTriv _).mpr fun _ => ⟨⊤, trivial, ⟨unitLocalTriv T ⊤⟩⟩
    let mkApp (T : Scheme.{u}) (g : T ⟶ affineChart Γ(X, U) sU fU) : KoszulPt D L s T :=
      let p := chartHomEquiv sU fU T g
      let q := mkUnitKoszulQuot D hL s tL tD (p.1.1 ≫ hAff.fromSpec)
        (fun z _ => (hAff.isoSpec.inv.base (p.1.1.base z)).2) 1 p.1.2
        (by rw [pullRing_comp_fromSpec hAff, pullRing_comp_fromSpec hAff, mul_one]; exact p.2)
        (Or.inl rfl)
      mkKoszulPt D L s (p.1.1 ≫ hAff.fromSpec) (structModule T) (hLBU T) q.1 q.2.1
    { app := fun T => TypeCat.ofHom (mkApp T.unop)
      naturality := fun {T₁ T₂} k => by
        refine ConcreteCategory.hom_ext _ _ fun (g : T₁.unop ⟶ affineChart Γ(X, U) sU fU) => ?_
        change mkApp T₂.unop (k.unop ≫ g) = koszulPtMap D L s k.unop (mkApp T₁.unop g)
        let p1 := chartHomEquiv sU fU T₁.unop g
        let p2 := chartHomEquiv sU fU T₂.unop (k.unop ≫ g)
        have hc : p2.1 = (k.unop ≫ p1.1.1, k.unop.appTop p1.1.2) :=
          chartHomEquiv_comp sU fU k.unop g
        have hfa : p2.1.1 ≫ hAff.fromSpec = k.unop ≫ p1.1.1 ≫ hAff.fromSpec := by
          rw [congrArg Prod.fst hc, Category.assoc]
        have hsnd : p2.1.2 = k.unop.appTop p1.1.2 := congrArg Prod.snd hc
        have h1one : (1 : Γ(T₂.unop, ⊤)) = k.unop.appTop (1 : Γ(T₁.unop, ⊤)) := (map_one _).symm
        have hle1 : (⊤ : T₁.unop.Opens) ≤ (p1.1.1 ≫ hAff.fromSpec) ⁻¹ᵁ U :=
          fun z _ => (hAff.isoSpec.inv.base (p1.1.1.base z)).2
        have hle2 : (⊤ : T₂.unop.Opens) ≤ (k.unop ≫ p1.1.1 ≫ hAff.fromSpec) ⁻¹ᵁ U :=
          fun _ _ => hle1 trivial
        have hle2' : (⊤ : T₂.unop.Opens) ≤ (p2.1.1 ≫ hAff.fromSpec) ⁻¹ᵁ U :=
          fun z _ => (hAff.isoSpec.inv.base (p2.1.1.base z)).2
        have hrel1 : pullRing (p1.1.1 ≫ hAff.fromSpec) hle1 sU * 1 +
            pullRing (p1.1.1 ≫ hAff.fromSpec) hle1 fU * p1.1.2 = 0 := by
          rw [pullRing_comp_fromSpec hAff p1.1.1 sU, pullRing_comp_fromSpec hAff p1.1.1 fU, mul_one]
          exact p1.2
        have hrel2' : pullRing (p2.1.1 ≫ hAff.fromSpec) hle2' sU * 1 +
            pullRing (p2.1.1 ≫ hAff.fromSpec) hle2' fU * p2.1.2 = 0 := by
          rw [pullRing_comp_fromSpec hAff p2.1.1 sU, pullRing_comp_fromSpec hAff p2.1.1 fU, mul_one]
          exact p2.2
        have hrel2 : pullRing (k.unop ≫ p1.1.1 ≫ hAff.fromSpec) hle2 sU * k.unop.appTop 1 +
            pullRing (k.unop ≫ p1.1.1 ≫ hAff.fromSpec) hle2 fU * k.unop.appTop p1.1.2 = 0 := by
          rw [pullRing_congr hfa.symm hle2 hle2' sU, pullRing_congr hfa.symm hle2 hle2' fU,
            ← hsnd, ← h1one]
          exact hrel2'
        exact (mkUnitKoszulPt_congr D hL s (hLBU _) tL tD hfa hle2' hle2 h1one hsnd hrel2' hrel2
          (Or.inl rfl) (Or.inl h1one.symm)).trans
          (mkUnitKoszulPt_nat D hL s hLBU tL tD k.unop (p1.1.1 ≫ hAff.fromSpec) hle1 1 p1.1.2
            hrel1 (Or.inl rfl) hrel2 (Or.inl h1one.symm)) }
  | (cU, true) =>
    let U := cU.1
    let hAff := cU.2.1
    let tL := cU.2.2.1.some
    let tD := cU.2.2.2.some
    let sU := secCoord tL s
    let fU := homCoord tD D.canonicalHom
    let hLBU : ∀ T : Scheme.{u}, IsLineBundle (structModule T) := fun T =>
      (isLineBundle_iff_localTriv _).mpr fun _ => ⟨⊤, trivial, ⟨unitLocalTriv T ⊤⟩⟩
    let mkApp (T : Scheme.{u}) (g : T ⟶ affineChart Γ(X, U) fU sU) : KoszulPt D L s T :=
      let p := chartHomEquiv fU sU T g
      let q := mkUnitKoszulQuot D hL s tL tD (p.1.1 ≫ hAff.fromSpec)
        (fun z _ => (hAff.isoSpec.inv.base (p.1.1.base z)).2) p.1.2 1
        (by
          rw [pullRing_comp_fromSpec hAff, pullRing_comp_fromSpec hAff, mul_one, add_comm]
          exact p.2) (Or.inr rfl)
      mkKoszulPt D L s (p.1.1 ≫ hAff.fromSpec) (structModule T) (hLBU T) q.1 q.2.1
    { app := fun T => TypeCat.ofHom (mkApp T.unop)
      naturality := fun {T₁ T₂} k => by
        refine ConcreteCategory.hom_ext _ _ fun (g : T₁.unop ⟶ affineChart Γ(X, U) fU sU) => ?_
        change mkApp T₂.unop (k.unop ≫ g) = koszulPtMap D L s k.unop (mkApp T₁.unop g)
        let p1 := chartHomEquiv fU sU T₁.unop g
        let p2 := chartHomEquiv fU sU T₂.unop (k.unop ≫ g)
        have hc : p2.1 = (k.unop ≫ p1.1.1, k.unop.appTop p1.1.2) :=
          chartHomEquiv_comp fU sU k.unop g
        have hfa : p2.1.1 ≫ hAff.fromSpec = k.unop ≫ p1.1.1 ≫ hAff.fromSpec := by
          rw [congrArg Prod.fst hc, Category.assoc]
        have hsnd : p2.1.2 = k.unop.appTop p1.1.2 := congrArg Prod.snd hc
        have h1one : (1 : Γ(T₂.unop, ⊤)) = k.unop.appTop (1 : Γ(T₁.unop, ⊤)) := (map_one _).symm
        have hle1 : (⊤ : T₁.unop.Opens) ≤ (p1.1.1 ≫ hAff.fromSpec) ⁻¹ᵁ U :=
          fun z _ => (hAff.isoSpec.inv.base (p1.1.1.base z)).2
        have hle2 : (⊤ : T₂.unop.Opens) ≤ (k.unop ≫ p1.1.1 ≫ hAff.fromSpec) ⁻¹ᵁ U :=
          fun _ _ => hle1 trivial
        have hle2' : (⊤ : T₂.unop.Opens) ≤ (p2.1.1 ≫ hAff.fromSpec) ⁻¹ᵁ U :=
          fun z _ => (hAff.isoSpec.inv.base (p2.1.1.base z)).2
        have hrel1 : pullRing (p1.1.1 ≫ hAff.fromSpec) hle1 sU * p1.1.2 +
            pullRing (p1.1.1 ≫ hAff.fromSpec) hle1 fU * 1 = 0 := by
          rw [pullRing_comp_fromSpec hAff p1.1.1 sU, pullRing_comp_fromSpec hAff p1.1.1 fU,
            mul_one, add_comm]
          exact p1.2
        have hrel2' : pullRing (p2.1.1 ≫ hAff.fromSpec) hle2' sU * p2.1.2 +
            pullRing (p2.1.1 ≫ hAff.fromSpec) hle2' fU * 1 = 0 := by
          rw [pullRing_comp_fromSpec hAff p2.1.1 sU, pullRing_comp_fromSpec hAff p2.1.1 fU,
            mul_one, add_comm]
          exact p2.2
        have hrel2 : pullRing (k.unop ≫ p1.1.1 ≫ hAff.fromSpec) hle2 sU * k.unop.appTop p1.1.2 +
            pullRing (k.unop ≫ p1.1.1 ≫ hAff.fromSpec) hle2 fU * k.unop.appTop 1 = 0 := by
          rw [pullRing_congr hfa.symm hle2 hle2' sU, pullRing_congr hfa.symm hle2 hle2' fU,
            ← hsnd, ← h1one]
          exact hrel2'
        exact (mkUnitKoszulPt_congr D hL s (hLBU _) tL tD hfa hle2' hle2 hsnd h1one hrel2' hrel2
          (Or.inr rfl) (Or.inr h1one.symm)).trans
          (mkUnitKoszulPt_nat D hL s hLBU tL tD k.unop (p1.1.1 ≫ hAff.fromSpec) hle1 p1.1.2 1
            hrel1 (Or.inr rfl) hrel2 (Or.inr h1one.symm)) }

private noncomputable def chartPair {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) :
    (i : ChartIdx D L) → (S : Scheme.{u}) → (S ⟶ chartScheme D L s i) →
      (S ⟶ Spec Γ(X, i.1.1)) × Γ(S, ⊤)
  | (cU, false), S, h₁ =>
    (chartHomEquiv (secCoord cU.2.2.1.some s) (homCoord cU.2.2.2.some D.canonicalHom) S h₁).1
  | (cU, true), S, h₁ =>
    (chartHomEquiv (homCoord cU.2.2.2.some D.canonicalHom) (secCoord cU.2.2.1.some s) S h₁).1

private lemma exists_chartLift {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    (L : X.Modules) (s : L.sections) :
    ∀ (i : ChartIdx D L) (S : Scheme.{u}) (g₀ : S ⟶ Spec Γ(X, i.1.1)) (y : Γ(S, ⊤)),
      ((if i.2 then
          g₀.appTop ((Scheme.ΓSpecIso Γ(X, i.1.1)).inv (homCoord i.1.2.2.2.some D.canonicalHom)) +
            g₀.appTop ((Scheme.ΓSpecIso Γ(X, i.1.1)).inv (secCoord i.1.2.2.1.some s)) * y
        else
          g₀.appTop ((Scheme.ΓSpecIso Γ(X, i.1.1)).inv (secCoord i.1.2.2.1.some s)) +
            g₀.appTop ((Scheme.ΓSpecIso Γ(X, i.1.1)).inv (homCoord i.1.2.2.2.some D.canonicalHom)) *
              y) = 0) →
      ∃ lift : S ⟶ chartScheme D L s i, chartPair D L s i S lift = (g₀, y)
  | (cU, false), S, g₀, y, h0 =>
    ⟨(chartHomEquiv (secCoord cU.2.2.1.some s) (homCoord cU.2.2.2.some D.canonicalHom) S).symm
        ⟨(g₀, y), h0⟩,
      congrArg Subtype.val ((chartHomEquiv _ _ _).apply_symm_apply _)⟩
  | (cU, true), S, g₀, y, h0 =>
    ⟨(chartHomEquiv (homCoord cU.2.2.2.some D.canonicalHom) (secCoord cU.2.2.1.some s) S).symm
        ⟨(g₀, y), h0⟩,
      congrArg Subtype.val ((chartHomEquiv _ _ _).apply_symm_apply _)⟩

private lemma chartNat_spec_aux {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    (hLBU : ∀ S : Scheme.{u}, IsLineBundle (structModule S))
    (i : ChartIdx D L) (S : Scheme.{u}) (h₁ : S ⟶ chartScheme D L s i) :
    let p := chartPair D L s i S h₁
    let hfU : (⊤ : S.Opens) ≤ (p.1 ≫ i.1.2.1.fromSpec) ⁻¹ᵁ i.1.1 :=
      fun z _ => (i.1.2.1.isoSpec.inv.base (p.1.base z)).2
    ∃ (q : (Scheme.Modules.pullback (p.1 ≫ i.1.2.1.fromSpec)).obj (koszulCoker D L s) ⟶
        structModule S) (hq : Epi q),
      (chartNat D hL s i).app (op S) h₁ =
        mkKoszulPt D L s (p.1 ≫ i.1.2.1.fromSpec) (structModule S) (hLBU S) q hq ∧
      locP1 D q i.1.2.2.1.some hfU (unitLocalTriv S ⊤) = (if i.2 then p.2 else 1) ∧
      locP2 D q i.1.2.2.2.some hfU (unitLocalTriv S ⊤) = (if i.2 then 1 else p.2) := by
  rcases i with ⟨cU, (_ | _)⟩
  · dsimp [chartNat, chartPair, chartScheme] at h₁ ⊢
    let p0 := chartHomEquiv (secCoord cU.2.2.1.some s)
      (homCoord cU.2.2.2.some D.canonicalHom) S h₁
    let q := mkUnitKoszulQuot D hL s cU.2.2.1.some cU.2.2.2.some
      (p0.1.1 ≫ cU.2.1.fromSpec) (fun z _ => (cU.2.1.isoSpec.inv.base (p0.1.1.base z)).2)
      1 p0.1.2
      (by
        rw [pullRing_comp_fromSpec cU.2.1, pullRing_comp_fromSpec cU.2.1, mul_one]
        exact p0.2) (Or.inl rfl)
    exact ⟨q.1, q.2.1, rfl, q.2.2.1, q.2.2.2⟩
  · dsimp [chartNat, chartPair, chartScheme] at h₁ ⊢
    let p0 := chartHomEquiv (homCoord cU.2.2.2.some D.canonicalHom)
      (secCoord cU.2.2.1.some s) S h₁
    let q := mkUnitKoszulQuot D hL s cU.2.2.1.some cU.2.2.2.some
      (p0.1.1 ≫ cU.2.1.fromSpec) (fun z _ => (cU.2.1.isoSpec.inv.base (p0.1.1.base z)).2)
      p0.1.2 1
      (by
        rw [pullRing_comp_fromSpec cU.2.1, pullRing_comp_fromSpec cU.2.1, mul_one, add_comm]
        exact p0.2) (Or.inr rfl)
    exact ⟨q.1, q.2.1, rfl, q.2.2.1, q.2.2.2⟩

private lemma chartPullback_local_eq {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    {U : X.Opens} (tL : LocalTriv L U) (tD : LocalTriv D.lineBundle U)
    {f : T ⟶ X} {W : T.Opens} (hWU : W ≤ f ⁻¹ᵁ U)
    (qL' : (Scheme.Modules.pullback (W.ι ≫ f)).obj (koszulCoker D L s) ⟶
      structModule (W : Scheme.{u})) [Epi qL']
    (a : SmallQuot D L s f) (b : Bool) (yTop : Γ((W : Scheme.{u}), ⊤))
    (hqL'1 : locP1 D qL' tL (fun z _ => hWU z.2) (unitLocalTriv _ ⊤) = (if b then yTop else 1))
    (hqL'2 : locP2 D qL' tD (fun z _ => hWU z.2) (unitLocalTriv _ ⊤) = (if b then 1 else yTop))
    (k : T)
    (Bk : T.Opens) (hBkV : Bk ≤ a.C.V k ⊓ f ⁻¹ᵁ U) (hBkW : Bk ≤ W)
    (uk : (Γ(T, Bk))ˣ)
    (huk : uk.val = resRing hBkV
      (if b then locP2 D a.q tD inf_le_right ((cocycleTriv a.C k).res inf_le_left)
       else locP1 D a.q tL inf_le_right ((cocycleTriv a.C k).res inf_le_left)))
    (yk : Γ(T, Bk))
    (hyk : yk = uk.inv * resRing hBkV
      (if b then locP1 D a.q tL inf_le_right ((cocycleTriv a.C k).res inf_le_left)
       else locP2 D a.q tD inf_le_right ((cocycleTriv a.C k).res inf_le_left)))
    (yWr : Γ(T, W)) (hy0 : resRing hBkW yWr = yk) (hyTop : yTop = W.topIso.inv yWr) :
    let Ck : (W : Scheme.{u}).Opens := W.ι ⁻¹ᵁ Bk
    ∃ α : (Scheme.Modules.pullback Ck.ι).obj (structModule (W : Scheme.{u})) ≅
        (Scheme.Modules.pullback Ck.ι).obj
          ((Scheme.Modules.pullback W.ι).obj (cocycleMod a.C)),
      pullbackQuotHom qL' Ck.ι rfl ≫ α.hom =
        pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl := by
  intro Ck
  let Vk : T.Opens := a.C.V k ⊓ f ⁻¹ᵁ U
  have hCkV : Ck ≤ W.ι ⁻¹ᵁ a.C.V k := fun _ hz => (hBkV hz).1
  have hCkB : (⊤ : (Ck : Scheme.{u}).Opens) ≤ Ck.ι ⁻¹ᵁ Ck := fun z _ => z.2
  let τa₀ : LocalTriv ((Scheme.Modules.pullback Ck.ι).obj
      ((Scheme.Modules.pullback W.ι).obj (cocycleMod a.C))) ⊤ :=
    ((((cocycleTriv a.C k).pullback W.ι).1.res hCkV).pullback Ck.ι).1.res hCkB
  let toCk (r : Γ(T, Bk)) : Γ((Ck : Scheme.{u}), ⊤) :=
    resRing hCkB ((Ck.ι ≫ W.ι).app Bk r)
  let uCk : (Γ((Ck : Scheme.{u}), ⊤))ˣ :=
    Units.map ((resRing hCkB).comp ((Ck.ι ≫ W.ι).app Bk).hom).toMonoidHom uk
  let τa := τa₀.scale uCk
  let τu : LocalTriv ((Scheme.Modules.pullback Ck.ι).obj (structModule (W : Scheme.{u}))) ⊤ :=
    ((unitLocalTriv (W : Scheme.{u}) ⊤).pullback Ck.ι).1.res le_top
  obtain ⟨α, hα⟩ := isoOfMatchingTriv (fun _ : ULift.{u} Unit => (⊤ : (Ck : Scheme.{u}).Opens))
    (fun _ _ => Opens.mem_iSup.mpr ⟨⟨()⟩, trivial⟩) (fun _ => τu) (fun _ => τa)
    (fun _ _ => by simp only [LocalTriv.transUnit_refl])
  refine ⟨α, ?_⟩
  have htr_u : ((τu.ofIso α).transUnit τa).val = 1 := by
    change τa.coord le_rfl (α.hom.app ⊤ τu.gen) = 1; rw [hα ⟨()⟩, τa.coord_gen_self]
  have htr_a : (τa₀.transUnit τa).val = uCk.inv := by
    change resRing le_rfl uCk.inv * τa₀.coord le_rfl τa₀.gen = uCk.inv
    rw [τa₀.coord_gen_self, mul_one, resRing_id]
  have hCkU : (⊤ : (Ck : Scheme.{u}).Opens) ≤ (Ck.ι ≫ W.ι ≫ f) ⁻¹ᵁ U :=
    fun z _ => hWU z.1.2
  have htoCk_y : Ck.ι.app ⊤ yTop = toCk yk := by
    rw [hyTop]; change Ck.ι.app ⊤ (W.topIso.inv yWr) = resRing hCkB ((Ck.ι ≫ W.ι).app Bk yk)
    rw [← opens_iota_app_self W (fun z _ => z.2)]
    have h1 := ConcreteCategory.congr_hom (Ck.ι.naturality
      (homOfLE (fun z _ => z.2 : (⊤ : (W : Scheme.{u}).Opens) ≤ W.ι ⁻¹ᵁ W)).op) (W.ι.app W yWr)
    change Ck.ι.app ⊤ (resRing _ (W.ι.app W yWr)) =
      resRing (fun z _ => z.1.2 : (⊤ : (Ck : Scheme.{u}).Opens) ≤ (Ck.ι ≫ W.ι) ⁻¹ᵁ W)
        ((Ck.ι ≫ W.ι).app W yWr) at h1
    have h2 := ConcreteCategory.congr_hom ((Ck.ι ≫ W.ι).naturality (homOfLE hBkW).op) yWr
    change (Ck.ι ≫ W.ι).app Bk (resRing hBkW yWr) =
      resRing (fun _ hx => hBkW hx : (Ck.ι ≫ W.ι) ⁻¹ᵁ Bk ≤ (Ck.ι ≫ W.ι) ⁻¹ᵁ W)
        ((Ck.ι ≫ W.ι).app W yWr) at h2
    rw [h1, ← hy0, h2]
    have hCW : (Ck.ι ≫ W.ι) ⁻¹ᵁ Bk ≤ (Ck.ι ≫ W.ι) ⁻¹ᵁ W := fun _ hx => hBkW hx
    exact (resRing_comp hCkB hCW ((Ck.ι ≫ W.ι).app W yWr)).symm
  have hCkVk : Ck ≤ W.ι ⁻¹ᵁ Vk := fun _ hz => hBkV hz
  have hVkV : W.ι ⁻¹ᵁ Vk ≤ W.ι ⁻¹ᵁ a.C.V k := fun _ hx => hx.1
  have hCU : Ck ≤ (W.ι ≫ f) ⁻¹ᵁ U := fun z _ => hWU z.2
  have hCkCU : Ck.ι ⁻¹ᵁ Ck ≤ (Ck.ι ≫ W.ι ≫ f) ⁻¹ᵁ U := fun _ hx => hWU (hBkW hx)
  have htrV : (((((cocycleTriv a.C k).res (inf_le_left : Vk ≤ _)).pullback W.ι).1.res
      hCkVk).transUnit (((cocycleTriv a.C k).pullback W.ι).1.res hCkV)).val = 1 := by
    have hg0 : pbUnitApp W.ι (cocycleMod a.C) Vk
        ((cocycleTriv a.C k).res (inf_le_left : Vk ≤ a.C.V k)).gen =
        resMod _ hVkV (pbUnitApp W.ι (cocycleMod a.C) (a.C.V k) (cocycleTriv a.C k).gen) :=
      pbUnitApp_res W.ι (cocycleMod a.C) (inf_le_left : Vk ≤ a.C.V k) (cocycleTriv a.C k).gen
    have hg1 : resMod _ hCkVk (((cocycleTriv a.C k).res inf_le_left).pullback W.ι).1.gen =
        resMod _ hCkV ((cocycleTriv a.C k).pullback W.ι).1.gen := by
      rw [(((cocycleTriv a.C k).res inf_le_left).pullback W.ι).2, hg0,
        ((cocycleTriv a.C k).pullback W.ι).2]
      exact resMod_comp _ hCkVk hVkV _
    change ((cocycleTriv a.C k).pullback W.ι).1.coord hCkV
      (resMod _ hCkVk (((cocycleTriv a.C k).res inf_le_left).pullback W.ι).1.gen) = 1
    rw [hg1]; exact ((cocycleTriv a.C k).pullback W.ι).1.coord_gen hCkV
  have hRHS1 : locP1 D (pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl) tL hCkU τa =
      uCk.inv * toCk (resRing hBkV
        (locP1 D a.q tL inf_le_right ((cocycleTriv a.C k).res inf_le_left))) := by
    rw [locP1_change D _ tL tL hCkU τa₀ τa, htr_a, LocalTriv.transUnit_refl, Units.val_one,
      map_one, mul_one]; congr 1
    have hstep0a := locP1_res D (pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl)
      le_rfl tL hCkB hCkCU hCkU ((((cocycleTriv a.C k).pullback W.ι).1.res hCkV).pullback Ck.ι).1
    rw [LocalTriv.res_refl] at hstep0a
    have hstep0 := hstep0a.trans (congrArg (resRing hCkB)
      ((locP_pullback D (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl tL tD hCU
        (((cocycleTriv a.C k).pullback W.ι).1.res hCkV)).1))
    have hp := (locP_pullback D a.q W.ι rfl tL tD (inf_le_right : Vk ≤ f ⁻¹ᵁ U)
      ((cocycleTriv a.C k).res inf_le_left)).1
    have hlrV := locP1_res D (pullbackQuotHom a.q W.ι rfl) le_rfl tL hCkVk
      (fun _ hx => hx.2) hCU (((cocycleTriv a.C k).res (inf_le_left : Vk ≤ _)).pullback W.ι).1
    rw [LocalTriv.res_refl] at hlrV
    have heqV : locP1 D (pullbackQuotHom a.q W.ι rfl) tL hCU
        (((cocycleTriv a.C k).pullback W.ι).1.res hCkV) =
        resRing hCkVk (W.ι.app Vk
          (locP1 D a.q tL inf_le_right ((cocycleTriv a.C k).res inf_le_left))) := by
      have hcV := locP1_change D (pullbackQuotHom a.q W.ι rfl) tL tL hCU
        ((((cocycleTriv a.C k).res inf_le_left).pullback W.ι).1.res hCkVk)
        (((cocycleTriv a.C k).pullback W.ι).1.res hCkV)
      rw [htrV, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul] at hcV
      exact hcV.trans (hlrV.trans (congrArg (resRing hCkVk) hp))
    have hn := ConcreteCategory.congr_hom (W.ι.naturality (homOfLE hBkV).op)
      (locP1 D a.q tL inf_le_right ((cocycleTriv a.C k).res inf_le_left))
    change W.ι.app Bk (resRing hBkV _) = resRing hCkVk (W.ι.app Vk _) at hn
    exact hstep0.trans (congrArg (fun x => resRing hCkB (Ck.ι.app Ck x)) (heqV.trans hn.symm))
  have hRHS2 : locP2 D (pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl) tD hCkU τa =
      uCk.inv * toCk (resRing hBkV
        (locP2 D a.q tD inf_le_right ((cocycleTriv a.C k).res inf_le_left))) := by
    rw [locP2_change D _ tD tD hCkU τa₀ τa, htr_a, LocalTriv.transUnit_refl, Units.val_one,
      map_one, mul_one]; congr 1
    have hstep0a := locP2_res D (pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl)
      le_rfl tD hCkB hCkCU hCkU ((((cocycleTriv a.C k).pullback W.ι).1.res hCkV).pullback Ck.ι).1
    rw [LocalTriv.res_refl] at hstep0a
    have hstep0 := hstep0a.trans (congrArg (resRing hCkB)
      ((locP_pullback D (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl tL tD hCU
        (((cocycleTriv a.C k).pullback W.ι).1.res hCkV)).2))
    have hp := (locP_pullback D a.q W.ι rfl tL tD (inf_le_right : Vk ≤ f ⁻¹ᵁ U)
      ((cocycleTriv a.C k).res inf_le_left)).2
    have hlrV := locP2_res D (pullbackQuotHom a.q W.ι rfl) le_rfl tD hCkVk
      (fun _ hx => hx.2) hCU (((cocycleTriv a.C k).res (inf_le_left : Vk ≤ _)).pullback W.ι).1
    rw [LocalTriv.res_refl] at hlrV
    have heqV : locP2 D (pullbackQuotHom a.q W.ι rfl) tD hCU
        (((cocycleTriv a.C k).pullback W.ι).1.res hCkV) =
        resRing hCkVk (W.ι.app Vk
          (locP2 D a.q tD inf_le_right ((cocycleTriv a.C k).res inf_le_left))) := by
      have hcV := locP2_change D (pullbackQuotHom a.q W.ι rfl) tD tD hCU
        ((((cocycleTriv a.C k).res inf_le_left).pullback W.ι).1.res hCkVk)
        (((cocycleTriv a.C k).pullback W.ι).1.res hCkV)
      rw [htrV, LocalTriv.transUnit_refl, Units.val_one, map_one, one_mul, one_mul] at hcV
      exact hcV.trans (hlrV.trans (congrArg (resRing hCkVk) hp))
    have hn := ConcreteCategory.congr_hom (W.ι.naturality (homOfLE hBkV).op)
      (locP2 D a.q tD inf_le_right ((cocycleTriv a.C k).res inf_le_left))
    change W.ι.app Bk (resRing hBkV _) = resRing hCkVk (W.ι.app Vk _) at hn
    exact hstep0.trans (congrArg (fun x => resRing hCkB (Ck.ι.app Ck x)) (heqV.trans hn.symm))
  have hLHS1 : locP1 D (pullbackQuotHom qL' Ck.ι rfl ≫ α.hom) tL hCkU τa =
      locP1 D (pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl) tL hCkU τa := by
    rw [locP1_change D _ tL tL hCkU (τu.ofIso α) τa, htr_u, LocalTriv.transUnit_refl,
      Units.val_one, map_one, one_mul, one_mul, (locP_ofIso D _ α tL tD hCkU τu).1, hRHS1]
    have hlr := locP1_res D (pullbackQuotHom qL' Ck.ι rfl) le_rfl tL
      (le_top : ⊤ ≤ Ck.ι ⁻¹ᵁ ⊤) (fun z _ => hWU z.1.2) hCkU
      ((unitLocalTriv (W : Scheme.{u}) ⊤).pullback Ck.ι).1
    rw [LocalTriv.res_refl] at hlr
    have hlp := ((locP_pullback D qL' Ck.ι rfl tL tD (fun z _ => hWU z.2)
      (unitLocalTriv _ ⊤)).1).trans (congrArg (Ck.ι.app ⊤) hqL'1)
    have hid := resRing_id (⊤ : (Ck : Scheme.{u}).Opens) (Ck.ι.appTop (if b then yTop else 1))
    refine (hlr.trans ((congrArg (resRing (le_top : ⊤ ≤ Ck.ι ⁻¹ᵁ ⊤)) hlp).trans hid)).trans ?_
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · change Ck.ι.app ⊤ 1 = _; rw [map_one]
      have hu : uCk.inv * uCk.val = 1 := uCk.inv_val
      have hvu : uCk.val = toCk uk.val := rfl
      rw [hvu, huk, if_neg Bool.false_ne_true] at hu; exact hu.symm
    · change Ck.ι.app ⊤ yTop = _
      rw [htoCk_y, hyk, if_pos rfl]
      exact (congrArg (resRing hCkB) (((Ck.ι ≫ W.ι).app Bk).hom.map_mul _ _)).trans
        ((resRing hCkB).map_mul _ _)
  have hLHS2 : locP2 D (pullbackQuotHom qL' Ck.ι rfl ≫ α.hom) tD hCkU τa =
      locP2 D (pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl) tD hCkU τa := by
    rw [locP2_change D _ tD tD hCkU (τu.ofIso α) τa, htr_u, LocalTriv.transUnit_refl,
      Units.val_one, map_one, one_mul, one_mul, (locP_ofIso D _ α tL tD hCkU τu).2, hRHS2]
    have hlr := locP2_res D (pullbackQuotHom qL' Ck.ι rfl) le_rfl tD
      (le_top : ⊤ ≤ Ck.ι ⁻¹ᵁ ⊤) (fun z _ => hWU z.1.2) hCkU
      ((unitLocalTriv (W : Scheme.{u}) ⊤).pullback Ck.ι).1
    rw [LocalTriv.res_refl] at hlr
    have hlp := ((locP_pullback D qL' Ck.ι rfl tL tD (fun z _ => hWU z.2)
      (unitLocalTriv _ ⊤)).2).trans (congrArg (Ck.ι.app ⊤) hqL'2)
    have hid := resRing_id (⊤ : (Ck : Scheme.{u}).Opens) (Ck.ι.appTop (if b then 1 else yTop))
    refine (hlr.trans ((congrArg (resRing (le_top : ⊤ ≤ Ck.ι ⁻¹ᵁ ⊤)) hlp).trans hid)).trans ?_
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · change Ck.ι.app ⊤ yTop = _
      rw [htoCk_y, hyk, if_neg Bool.false_ne_true]
      exact (congrArg (resRing hCkB) (((Ck.ι ≫ W.ι).app Bk).hom.map_mul _ _)).trans
        ((resRing hCkB).map_mul _ _)
    · change Ck.ι.app ⊤ 1 = _; rw [map_one]
      have hu : uCk.inv * uCk.val = 1 := uCk.inv_val
      have hvu : uCk.val = toCk uk.val := rfl
      rw [hvu, huk, if_pos rfl] at hu; exact hu.symm
  have hLB_a : IsLineBundle ((Scheme.Modules.pullback Ck.ι).obj
      ((Scheme.Modules.pullback W.ι).obj (cocycleMod a.C))) :=
    isLineBundle_pullback _ (isLineBundle_pullback _ (isLineBundle_cocycleMod a.C))
  let q₁ := pullbackQuotHom qL' Ck.ι rfl ≫ α.hom
  let q₂ := pullbackQuotHom (pullbackQuotHom a.q W.ι rfl) Ck.ι rfl
  refine koszulQuot_eq_of_locP D hL hLB_a (fun O tLO tDO V hVO tQ => ?_)
    (fun O tLO tDO V hVO tQ => ?_)
  · have hVO' : V ≤ (Ck.ι ≫ W.ι ≫ f) ⁻¹ᵁ (O ⊓ U) := le_inf hVO (le_top.trans hCkU)
    rw [← resRing_id _ (locP1 D q₁ tLO hVO tQ), ← resRing_id _ (locP1 D q₂ tLO hVO tQ),
      ← locP1_res D q₁ (inf_le_left : O ⊓ U ≤ O) tLO le_rfl hVO hVO' tQ,
      ← locP1_res D q₂ (inf_le_left : O ⊓ U ≤ O) tLO le_rfl hVO hVO' tQ,
      locP1_change D q₁ (tL.res inf_le_right) (tLO.res inf_le_left) hVO'
        (τa.res le_top) (tQ.res le_rfl),
      locP1_change D q₂ (tL.res inf_le_right) (tLO.res inf_le_left) hVO'
        (τa.res le_top) (tQ.res le_rfl),
      locP1_res D q₁ inf_le_right tL le_top hCkU hVO' τa,
      locP1_res D q₂ inf_le_right tL le_top hCkU hVO' τa, hLHS1]
  · have hVO' : V ≤ (Ck.ι ≫ W.ι ≫ f) ⁻¹ᵁ (O ⊓ U) := le_inf hVO (le_top.trans hCkU)
    rw [← resRing_id _ (locP2 D q₁ tDO hVO tQ), ← resRing_id _ (locP2 D q₂ tDO hVO tQ),
      ← locP2_res D q₁ (inf_le_left : O ⊓ U ≤ O) tDO le_rfl hVO hVO' tQ,
      ← locP2_res D q₂ (inf_le_left : O ⊓ U ≤ O) tDO le_rfl hVO hVO' tQ,
      locP2_change D q₁ (tD.res inf_le_right) (tDO.res inf_le_left) hVO'
        (τa.res le_top) (tQ.res le_rfl),
      locP2_change D q₂ (tD.res inf_le_right) (tDO.res inf_le_left) hVO'
        (τa.res le_top) (tQ.res le_rfl),
      locP2_res D q₁ inf_le_right tD le_top hCkU hVO' τa,
      locP2_res D q₂ inf_le_right tD le_top hCkU hVO' τa, hLHS2]

private lemma chartNat_app_injective {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    (i : ChartIdx D L) (S : Scheme.{u}) {a₁ a₂ : S ⟶ chartScheme D L s i}
    (hnat : (chartNat D hL s i).app (op S) a₁ = (chartNat D hL s i).app (op S) a₂) :
    a₁ = a₂ := by
  have hLBU : ∀ R : Scheme.{u}, IsLineBundle (structModule R) := fun R =>
    (isLineBundle_iff_localTriv _).mpr fun _ => ⟨⊤, trivial, ⟨unitLocalTriv R ⊤⟩⟩
  have hinj : chartPair D L s i S a₁ = chartPair D L s i S a₂ → a₁ = a₂ := fun heq => by
    rcases i with ⟨cU, (_ | _)⟩
    · exact (chartHomEquiv _ _ S).injective (Subtype.ext heq)
    · exact (chartHomEquiv _ _ S).injective (Subtype.ext heq)
  apply hinj
  let hAff := i.1.2.1
  let tL := i.1.2.2.1.some
  let tD := i.1.2.2.2.some
  have : Mono hAff.fromSpec := by
    change Mono (hAff.isoSpec.inv ≫ i.1.1.ι); exact mono_comp _ _
  obtain ⟨qA, hqA, hA_eq, hAp1, hAp2⟩ := chartNat_spec_aux D hL s hLBU i S a₁
  obtain ⟨qS, hqS, hS_eq, hSp1, hSp2⟩ := chartNat_spec_aux D hL s hLBU i S a₂
  have := hqA; have := hqS
  rw [hA_eq, hS_eq] at hnat
  rcases (mkKoszulPt_eq_iff _ _ _ _).mp hnat with ⟨hfAS, γ, hγ⟩
  refine Prod.ext ((cancel_mono hAff.fromSpec).mp hfAS) ?_
  let τ1 := (unitLocalTriv S ⊤).ofIso γ
  let τ2 := unitLocalTriv S ⊤
  have he1 : (if i.2 then (chartPair D L s i S a₂).2 else 1) =
      (τ1.transUnit τ2).val * (if i.2 then (chartPair D L s i S a₁).2 else 1) := by
    rw [← hSp1, ← hAp1, ← hγ]
    have hc := locP1_change D (qA ≫ γ.hom) tL tL
      (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₁).1.base z)).2) τ1 τ2
    rw [LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one] at hc
    exact ((locP_pullbackCongr D hfAS (qA ≫ γ.hom) tL tD
      (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₁).1.base z)).2)
      (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₂).1.base z)).2) τ2).1).trans
      (hc.trans (congrArg ((τ1.transUnit τ2).val * ·)
        ((locP_ofIso D qA γ tL tD
          (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₁).1.base z)).2) τ2).1)))
  have he2 : (if i.2 then 1 else (chartPair D L s i S a₂).2) =
      (τ1.transUnit τ2).val * (if i.2 then 1 else (chartPair D L s i S a₁).2) := by
    rw [← hSp2, ← hAp2, ← hγ]
    have hc := locP2_change D (qA ≫ γ.hom) tD tD
      (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₁).1.base z)).2) τ1 τ2
    rw [LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one] at hc
    exact ((locP_pullbackCongr D hfAS (qA ≫ γ.hom) tL tD
      (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₁).1.base z)).2)
      (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₂).1.base z)).2) τ2).2).trans
      (hc.trans (congrArg ((τ1.transUnit τ2).val * ·)
        ((locP_ofIso D qA γ tL tD
          (fun z _ => (hAff.isoSpec.inv.base ((chartPair D L s i S a₁).1.base z)).2) τ2).2)))
  by_cases hb : i.2 = true <;>
    simp only [hb, ↓reduceIte, Bool.false_eq_true, mul_one] at he1 he2
  · rw [← he2, one_mul] at he1; exact he1.symm
  · rw [← he1, one_mul] at he2; exact he2.symm

private lemma chartPullback_comm {X T : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
    (i : ChartIdx D L) (f : T ⟶ X) (a : SmallQuot D L s f)
    (Bk : T → T.Opens) (hBkV : ∀ k, Bk k ≤ a.C.V k ⊓ f ⁻¹ᵁ i.1.1)
    (W : T.Opens) (hW : W = ⨆ k, Bk k) (hBkW : ∀ k, Bk k ≤ W) (hWU : W ≤ f ⁻¹ᵁ i.1.1)
    (uk : ∀ k, (Γ(T, Bk k))ˣ)
    (huk : ∀ k, (uk k).val = resRing (hBkV k)
      (if i.2 then locP2 D a.q i.1.2.2.2.some inf_le_right ((cocycleTriv a.C k).res inf_le_left)
       else locP1 D a.q i.1.2.2.1.some inf_le_right ((cocycleTriv a.C k).res inf_le_left)))
    (yWr : Γ(T, W))
    (hyW : ∀ k, resRing (hBkW k) yWr = (uk k).inv * resRing (hBkV k)
      (if i.2 then locP1 D a.q i.1.2.2.1.some inf_le_right ((cocycleTriv a.C k).res inf_le_left)
       else locP2 D a.q i.1.2.2.2.some inf_le_right ((cocycleTriv a.C k).res inf_le_left)))
    (g₀W : (W : Scheme.{u}) ⟶ Spec Γ(X, i.1.1)) (hg₀W : g₀W ≫ i.1.2.1.fromSpec = W.ι ≫ f)
    (liftW : (W : Scheme.{u}) ⟶ chartScheme D L s i)
    (hlift : chartPair D L s i (W : Scheme.{u}) liftW = (g₀W, W.topIso.inv yWr)) :
    (chartNat D hL s i).app (op (W : Scheme.{u})) liftW =
      koszulPtMap D L s W.ι
        (mkKoszulPt D L s f (cocycleMod a.C) (isLineBundle_cocycleMod a.C) a.q a.epi) := by
  have hLBU : ∀ R : Scheme.{u}, IsLineBundle (structModule R) := fun R =>
    (isLineBundle_iff_localTriv _).mpr fun _ => ⟨⊤, trivial, ⟨unitLocalTriv R ⊤⟩⟩
  have := a.epi
  obtain ⟨qL, hqL, hL_eq, hLp1, hLp2⟩ := chartNat_spec_aux D hL s hLBU i (W : Scheme.{u}) liftW
  have := hqL
  rw [hL_eq, koszulPtMap_mk]
  have hf_eq : (chartPair D L s i (W : Scheme.{u}) liftW).1 ≫ i.1.2.1.fromSpec = W.ι ≫ f := by
    rw [congrArg Prod.fst hlift]; exact hg₀W
  have hcp2 : (chartPair D L s i (W : Scheme.{u}) liftW).2 = W.topIso.inv yWr :=
    congrArg Prod.snd hlift
  let qL' : (Scheme.Modules.pullback (W.ι ≫ f)).obj (koszulCoker D L s) ⟶
      structModule (W : Scheme.{u}) :=
    (Scheme.Modules.pullbackCongr hf_eq.symm).hom.app _ ≫ qL
  have hqL' : Epi qL' := epi_comp _ _
  have heqL : mkKoszulPt D L s _ (structModule (W : Scheme.{u})) (hLBU _) qL hqL =
      mkKoszulPt D L s (W.ι ≫ f) (structModule (W : Scheme.{u})) (hLBU _) qL' hqL' :=
    (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨hf_eq, Iso.refl _, congrArg (_ ≫ ·) (Category.comp_id qL)⟩
  rcases locP_pullbackCongr D hf_eq qL i.1.2.2.1.some i.1.2.2.2.some
    (fun z _ => (i.1.2.1.isoSpec.inv.base
      ((chartPair D L s i (W : Scheme.{u}) liftW).1.base z)).2)
    (fun z _ => hWU z.2) (unitLocalTriv _ ⊤) with ⟨hcg1, hcg2⟩
  have hqL'1 : locP1 D qL' i.1.2.2.1.some (fun z _ => hWU z.2) (unitLocalTriv _ ⊤) =
      (if i.2 then W.topIso.inv yWr else 1) :=
    hcg1.trans (hLp1.trans (by rw [hcp2]))
  have hqL'2 : locP2 D qL' i.1.2.2.2.some (fun z _ => hWU z.2) (unitLocalTriv _ ⊤) =
      (if i.2 then 1 else W.topIso.inv yWr) :=
    hcg2.trans (hLp2.trans (by rw [hcp2]))
  rw [heqL]
  let Ck (k : T) : (W : Scheme.{u}).Opens := W.ι ⁻¹ᵁ Bk k
  have hcovC : (⊤ : (W : Scheme.{u}).Opens) ≤ ⨆ k : T, Ck k := fun z _ => by
    have hz : z.1 ∈ ⨆ k, Bk k := hW ▸ z.2
    rcases Opens.mem_iSup.mp hz with ⟨k, hzk⟩
    exact Opens.mem_iSup.mpr ⟨k, hzk⟩
  refine koszulPt_ext_on_opens hL _ _ _ _ Ck hcovC fun k => ?_
  rw [koszulPtMap_mk, koszulPtMap_mk]
  obtain ⟨α, hα⟩ := chartPullback_local_eq D hL s i.1.2.2.1.some i.1.2.2.2.some hWU qL' a i.2
    (W.topIso.inv yWr) hqL'1 hqL'2 k (Bk k) (hBkV k) (hBkW k) (uk k) (huk k) _ rfl yWr
    (hyW k) rfl
  exact (mkKoszulPt_eq_iff _ _ _ _).mpr ⟨rfl, α, (Category.id_comp _).trans hα⟩

/-- Unpack `(chartNat D hL s i).app (op S) h₁` into `(g₀, y, q)` and vice versa. -/
private lemma chartPullback_data {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections) (i : ChartIdx D L)
    (T : Scheme.{u}) (pt : KoszulPt D L s T) :
    ∃ (W : T.Opens) (liftW : (W : Scheme.{u}) ⟶ chartScheme D L s i),
      (chartNat D hL s i).app (op (W : Scheme.{u})) liftW =
        (koszulPresheaf D hL s).map W.ι.op pt ∧
      (∀ (S : Scheme.{u}) (h₁ : S ⟶ chartScheme D L s i) (h₂ : S ⟶ T),
        (chartNat D hL s i).app (op S) h₁ = (koszulPresheaf D hL s).map h₂.op pt →
        ∃! l : S ⟶ (W : Scheme.{u}), l ≫ liftW = h₁ ∧ l ≫ W.ι = h₂) ∧
      (∀ (z : T) (a : SmallQuot D L s pt.1),
        Quotient.mk (smallQuotSetoid D L s pt.1) a = pt.2 →
        ∀ (k : T), z ∈ a.C.V k → pt.1.base z ∈ i.1.1 →
          (if i.2 then
            z ∈ T.basicOpen (locP2 D a.q i.1.2.2.2.some
              (inf_le_right : a.C.V k ⊓ pt.1 ⁻¹ᵁ i.1.1 ≤ _) ((cocycleTriv a.C k).res inf_le_left))
          else
            z ∈ T.basicOpen (locP1 D a.q i.1.2.2.1.some
              (inf_le_right : a.C.V k ⊓ pt.1 ⁻¹ᵁ i.1.1 ≤ _)
              ((cocycleTriv a.C k).res inf_le_left))) →
          z ∈ W) := by
  let U := i.1.1
  let hAff := i.1.2.1
  let tL := i.1.2.2.1.some
  let tD := i.1.2.2.2.some
  let sU := secCoord tL s
  let fU := homCoord tD D.canonicalHom
  have hLBU : ∀ S : Scheme.{u}, IsLineBundle (structModule S) := fun S =>
    (isLineBundle_iff_localTriv _).mpr fun _ => ⟨⊤, trivial, ⟨unitLocalTriv S ⊤⟩⟩
  rcases pt with ⟨f, qv⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep qv
  have : Epi a.q := a.epi
  have hpt_eq : (⟨f, qv⟩ : KoszulPt D L s T) =
      mkKoszulPt D L s f (cocycleMod a.C) (isLineBundle_cocycleMod a.C) a.q a.epi := by
    rcases (toSmallQuot D L s f (cocycleMod a.C) (isLineBundle_cocycleMod a.C) a.q a.epi).2
      with ⟨β, hβ⟩
    exact Sigma.ext rfl (heq_of_eq (ha.symm.trans (Quotient.sound ⟨β, hβ⟩)))
  let Vk (k : T) : T.Opens := a.C.V k ⊓ f ⁻¹ᵁ U
  let pk (k : T) : Γ(T, Vk k) :=
    if i.2 then locP2 D a.q tD inf_le_right ((cocycleTriv a.C k).res inf_le_left)
    else locP1 D a.q tL inf_le_right ((cocycleTriv a.C k).res inf_le_left)
  let qk (k : T) : Γ(T, Vk k) :=
    if i.2 then locP1 D a.q tL inf_le_right ((cocycleTriv a.C k).res inf_le_left)
    else locP2 D a.q tD inf_le_right ((cocycleTriv a.C k).res inf_le_left)
  let Bk (k : T) : T.Opens := T.basicOpen (pk k)
  let W : T.Opens := ⨆ k : T, Bk k
  have hBkW : ∀ k, Bk k ≤ W := le_iSup Bk
  have hWU : W ≤ f ⁻¹ᵁ U := iSup_le fun k => (T.basicOpen_le (pk k)).trans inf_le_right
  -- Glue the local ratio `qk k / pk k` on `Bk k` into a section `yW ∈ Γ(T, W)`.
  let uk (k : T) : (Γ(T, Bk k))ˣ := (isUnit_res_basicOpen (pk k)).unit
  let yk (k : T) : Γ(T, Bk k) := (uk k).inv * resRing (T.basicOpen_le (pk k)) (qk k)
  have htrans_pq : ∀ k₁ k₂ : T,
      let V12 : T.Opens := Vk k₁ ⊓ Vk k₂
      let c12 : Γ(T, V12) :=
        resRing (inf_le_inf inf_le_left inf_le_left) (a.C.c k₁ k₂).val
      resRing (inf_le_right : V12 ≤ Vk k₂) (pk k₂) =
        c12 * resRing (inf_le_left : V12 ≤ Vk k₁) (pk k₁) ∧
      resRing (inf_le_right : V12 ≤ Vk k₂) (qk k₂) =
        c12 * resRing (inf_le_left : V12 ≤ Vk k₁) (qk k₁) := fun k₁ k₂ => by
    intro V12 c12
    have hV12U : V12 ≤ f ⁻¹ᵁ U := inf_le_left.trans inf_le_right
    have hc : ((((cocycleTriv a.C k₁).res inf_le_left).res (inf_le_left : V12 ≤ Vk k₁)).transUnit
        (((cocycleTriv a.C k₂).res inf_le_left).res inf_le_right)).val = c12 := by
      have hr := LocalTriv.transUnit_res
        ((cocycleTriv a.C k₁).res (inf_le_left : a.C.V k₁ ⊓ a.C.V k₂ ≤ _))
        ((cocycleTriv a.C k₂).res inf_le_right)
        (inf_le_inf inf_le_left inf_le_left : V12 ≤ a.C.V k₁ ⊓ a.C.V k₂)
      rw [cocycleTriv_transUnit] at hr
      simp only [LocalTriv.res_res] at hr ⊢
      exact hr
    have e1 : resRing (inf_le_right : V12 ≤ Vk k₂)
        (locP1 D a.q tL inf_le_right ((cocycleTriv a.C k₂).res inf_le_left)) =
        c12 * resRing (inf_le_left : V12 ≤ Vk k₁)
          (locP1 D a.q tL inf_le_right ((cocycleTriv a.C k₁).res inf_le_left)) := by
      rw [← locP1_res D a.q le_rfl tL inf_le_right inf_le_right hV12U _,
        ← locP1_res D a.q le_rfl tL inf_le_left inf_le_right hV12U _,
        locP1_change D a.q (tL.res le_rfl) (tL.res le_rfl) hV12U _ _,
        hc, LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one]
    have e2 : resRing (inf_le_right : V12 ≤ Vk k₂)
        (locP2 D a.q tD inf_le_right ((cocycleTriv a.C k₂).res inf_le_left)) =
        c12 * resRing (inf_le_left : V12 ≤ Vk k₁)
          (locP2 D a.q tD inf_le_right ((cocycleTriv a.C k₁).res inf_le_left)) := by
      rw [← locP2_res D a.q le_rfl tD inf_le_right inf_le_right hV12U _,
        ← locP2_res D a.q le_rfl tD inf_le_left inf_le_right hV12U _,
        locP2_change D a.q (tD.res le_rfl) (tD.res le_rfl) hV12U _ _,
        hc, LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one]
    by_cases hb : i.2 = true <;> simp only [pk, qk, hb, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨e2, e1⟩
    · exact ⟨e1, e2⟩
  obtain ⟨yW, hyW, -⟩ := module_gluing (structModule T) Bk W hBkW le_rfl yk fun k₁ k₂ => by
    let B12 : T.Opens := Bk k₁ ⊓ Bk k₂
    have hV : B12 ≤ Vk k₁ ⊓ Vk k₂ := inf_le_inf (T.basicOpen_le _) (T.basicOpen_le _)
    rcases htrans_pq k₁ k₂ with ⟨ep, eq⟩
    have ep' := congrArg (resRing hV) ep
    have eq' := congrArg (resRing hV) eq
    simp only [map_mul, resRing_comp] at ep' eq'
    have hu1 : resRing (inf_le_left : B12 ≤ Bk k₁) (uk k₁).inv *
        resRing (inf_le_left.trans (T.basicOpen_le (pk k₁))) (pk k₁) = 1 := by
      have h := congrArg (resRing (inf_le_left : B12 ≤ Bk k₁)) (uk k₁).inv_val
      rw [map_mul, map_one] at h
      have hv : (uk k₁).val = resRing (T.basicOpen_le (pk k₁)) (pk k₁) := IsUnit.unit_spec _
      rwa [hv, resRing_comp] at h
    have hu2 : resRing (inf_le_right : B12 ≤ Bk k₂) (uk k₂).inv *
        resRing (inf_le_right.trans (T.basicOpen_le (pk k₂))) (pk k₂) = 1 := by
      have h := congrArg (resRing (inf_le_right : B12 ≤ Bk k₂)) (uk k₂).inv_val
      rw [map_mul, map_one] at h
      have hv : (uk k₂).val = resRing (T.basicOpen_le (pk k₂)) (pk k₂) := IsUnit.unit_spec _
      rwa [hv, resRing_comp] at h
    change resRing (inf_le_left : B12 ≤ Bk k₁)
        ((uk k₁).inv * resRing (T.basicOpen_le (pk k₁)) (qk k₁)) =
      resRing (inf_le_right : B12 ≤ Bk k₂)
        ((uk k₂).inv * resRing (T.basicOpen_le (pk k₂)) (qk k₂))
    rw [map_mul, map_mul, resRing_comp, resRing_comp]
    have hmul : resRing (inf_le_right : B12 ≤ Bk k₂) (uk k₂).inv *
        (resRing (inf_le_right.trans (T.basicOpen_le (pk k₂))) (pk k₂) *
          (resRing inf_le_left (uk k₁).inv *
            resRing (inf_le_left.trans (T.basicOpen_le (pk k₁))) (qk k₁))) =
        resRing inf_le_right (uk k₂).inv *
          resRing (inf_le_right.trans (T.basicOpen_le (pk k₂))) (qk k₂) := by
      rw [ep', eq']
      linear_combination
        resRing (hV.trans (inf_le_inf inf_le_left inf_le_left)) (a.C.c k₁ k₂).val *
          resRing inf_le_right (uk k₂).inv *
          resRing (inf_le_left.trans (T.basicOpen_le (pk k₁))) (qk k₁) * hu1
    rw [← mul_assoc, hu2, one_mul] at hmul; exact hmul
  -- Build `g₀W : (W : Scheme.{u}) ⟶ Spec Γ(X, U)` lifting `W.ι ≫ f` along `hAff.fromSpec`
  have hrngW : Set.range (W.ι ≫ f) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact hWU z.2
  let g₀W : (W : Scheme.{u}) ⟶ Spec Γ(X, U) :=
    IsOpenImmersion.lift U.ι (W.ι ≫ f) hrngW ≫ hAff.isoSpec.hom
  have hg₀W : g₀W ≫ hAff.fromSpec = W.ι ≫ f := by
    change IsOpenImmersion.lift U.ι (W.ι ≫ f) hrngW ≫ hAff.isoSpec.hom ≫ hAff.isoSpec.inv ≫ U.ι = _
    rw [Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  let yWr : Γ(T, W) := yW
  let yTop : Γ((W : Scheme.{u}), ⊤) := W.topIso.inv yWr
  have hrelW : (if i.2 then pullRing f hWU fU + pullRing f hWU sU * yWr
      else pullRing f hWU sU + pullRing f hWU fU * yWr) = 0 := by
    refine module_section_ext (structModule T) Bk W le_rfl fun k =>
      (?_ : resRing (inf_le_left : W ⊓ Bk k ≤ W) _ = 0).trans
        (resMod_zero (structModule T) (inf_le_left : W ⊓ Bk k ≤ W)).symm
    have hle : W ⊓ Bk k ≤ Bk k := inf_le_right
    have hyk' : resRing (inf_le_left : W ⊓ Bk k ≤ W) yWr = resRing hle (yk k) := by
      have h0 : resRing (hBkW k) yWr = yk k := hyW k
      rw [← h0, resRing_comp]
    have hrk := congrArg (resRing (hle.trans (T.basicOpen_le (pk k))))
      (locP_rel D a.q tL tD (inf_le_right : Vk k ≤ f ⁻¹ᵁ U)
        ((cocycleTriv a.C k).res inf_le_left))
    have huk' :
        resRing hle (uk k).inv * resRing (hle.trans (T.basicOpen_le (pk k))) (pk k) = 1 := by
      have h := congrArg (resRing hle) (uk k).inv_val
      have hv : (uk k).val = resRing (T.basicOpen_le (pk k)) (pk k) := IsUnit.unit_spec _
      rw [map_mul, map_one, hv, resRing_comp] at h; exact h
    simp only [map_add, map_mul, map_zero,
      ← pullRing_res f le_rfl _ inf_le_right
        ((hle.trans (T.basicOpen_le (pk k))).trans inf_le_right), resRing_id] at hrk
    by_cases hb : i.2 = true <;>
      simp only [hb, pk, ↓reduceIte, Bool.false_eq_true] at hrk huk' ⊢
    · change resRing inf_le_left (pullRing f hWU fU + pullRing f hWU sU * yWr) = 0
      simp only [map_add, map_mul, hyk', yk, resRing_comp,
        ← pullRing_res f le_rfl (inf_le_left : W ⊓ Bk k ≤ W) hWU
          ((inf_le_left : W ⊓ Bk k ≤ W).trans hWU), resRing_id, pk, qk, hb, ↓reduceIte]
      linear_combination resRing hle (uk k).inv * hrk -
        pullRing f ((inf_le_left : W ⊓ Bk k ≤ W).trans hWU) fU * huk'
    · change resRing inf_le_left (pullRing f hWU sU + pullRing f hWU fU * yWr) = 0
      simp only [map_add, map_mul, hyk', yk, resRing_comp,
        ← pullRing_res f le_rfl (inf_le_left : W ⊓ Bk k ≤ W) hWU
          ((inf_le_left : W ⊓ Bk k ≤ W).trans hWU), resRing_id, pk, qk, hb, ↓reduceIte,
        Bool.false_eq_true]
      linear_combination resRing hle (uk k).inv * hrk -
        pullRing f ((inf_le_left : W ⊓ Bk k ≤ W).trans hWU) sU * huk'
  have hpullW : ∀ r : Γ(X, U),
      g₀W.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv r) = W.topIso.inv (pullRing f hWU r) := fun r => by
    rw [← pullRing_comp_fromSpec hAff g₀W r, ← opens_iota_app_self W (fun z _ => z.2)]
    have hn := ConcreteCategory.congr_hom (W.ι.naturality (homOfLE hWU).op) (f.app U r)
    change W.ι.app W (pullRing f hWU r) =
      resRing (fun _ hx => hWU hx : W.ι ⁻¹ᵁ W ≤ W.ι ⁻¹ᵁ f ⁻¹ᵁ U) ((W.ι ≫ f).app U r) at hn
    rw [hn]
    exact (pullRing_congr hg₀W _ (fun z _ => hWU z.2) r).trans
      (resRing_comp (show (⊤ : (W : Scheme.{u}).Opens) ≤ W.ι ⁻¹ᵁ W from fun z _ => z.2)
        (show W.ι ⁻¹ᵁ W ≤ W.ι ⁻¹ᵁ f ⁻¹ᵁ U from fun _ hx => hWU hx) ((W.ι ≫ f).app U r)).symm
  obtain ⟨liftW, chartPair_liftW⟩ := exists_chartLift D L s i (W : Scheme.{u}) g₀W yTop (by
    by_cases hb : i.2 = true <;>
      simp only [hb, ↓reduceIte, Bool.false_eq_true] at hrelW ⊢ <;>
      · change g₀W.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv _) +
            g₀W.appTop ((Scheme.ΓSpecIso Γ(X, U)).inv _) * W.topIso.inv yWr = 0
        rw [hpullW, hpullW, ← (W.topIso.inv.hom).map_mul, ← (W.topIso.inv.hom).map_add,
          hrelW, map_zero])
  have hcommW : (chartNat D hL s i).app (op (W : Scheme.{u})) liftW =
      (koszulPresheaf D hL s).map W.ι.op ⟨f, qv⟩ := by
    rw [hpt_eq]
    exact chartPullback_comm D hL s i f a Bk (fun k => T.basicOpen_le (pk k)) W rfl hBkW hWU
      uk (fun _ => IsUnit.unit_spec _) yWr (fun k => hyW k) g₀W hg₀W liftW chartPair_liftW
  -- 2. Universal property of the pullback square
  refine ⟨W, liftW, hcommW, fun S h₁ h₂ hsq => ?_, fun z a' ha' k hzk hzU hbo => ?_⟩
  · obtain ⟨qS, hqS, hS_eq, hSp1, hSp2⟩ := chartNat_spec_aux D hL s hLBU i S h₁
    have := hqS
    rw [hS_eq, hpt_eq] at hsq
    change _ = koszulPtMap D L s h₂ _ at hsq
    rw [koszulPtMap_mk] at hsq
    rcases (mkKoszulPt_eq_iff _ _ _ _).mp hsq with ⟨hfS, β, hβ⟩
    let cp (S : Scheme.{u}) (h₁ : S ⟶ chartScheme D L s i) := chartPair D L s i S h₁
    have hrngS : Set.range h₂ ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      rcases Opens.mem_iSup.mp (a.C.cov trivial : h₂.base z ∈ _) with ⟨k, hzk⟩
      have hzU : f.base (h₂.base z) ∈ U := by
        change (h₂ ≫ f).base z ∈ U; rw [← hfS]
        exact (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2
      have hzVk : z ∈ h₂ ⁻¹ᵁ Vk k := ⟨hzk, hzU⟩
      let τ1 := ((unitLocalTriv S ⊤).ofIso β).res (le_top : h₂ ⁻¹ᵁ Vk k ≤ ⊤)
      let τ2 := (((cocycleTriv a.C k).res (inf_le_left : Vk k ≤ _)).pullback h₂).1
      have hp_unit : h₂.app (Vk k) (pk k) = (τ1.transUnit τ2).val := by
        have hVU : h₂ ⁻¹ᵁ Vk k ≤ (h₂ ≫ f) ⁻¹ᵁ U := fun _ hx => hx.2
        have eq1 : locP1 D (pullbackQuotHom a.q h₂ rfl) tL hVU τ2 =
            (τ1.transUnit τ2).val * resRing (le_top : h₂ ⁻¹ᵁ Vk k ≤ ⊤)
              (if i.2 then (cp S h₁).2 else 1) := by
          rw [locP1_change D _ tL tL hVU τ1 τ2, LocalTriv.transUnit_refl, Units.val_one,
            map_one, mul_one]; congr 1
          rw [← hβ, ← hSp1]
          have hr := locP1_res D (qS ≫ β.hom) le_rfl tL (le_top : h₂ ⁻¹ᵁ Vk k ≤ ⊤)
            (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2)
            (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2)
            ((unitLocalTriv S ⊤).ofIso β)
          simp only [LocalTriv.res_refl] at hr
          exact ((locP_pullbackCongr D hfS (qS ≫ β.hom) tL tD
            (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2) hVU τ1).1).trans
            (hr.trans (congrArg (resRing (le_top : h₂ ⁻¹ᵁ Vk k ≤ ⊤))
              ((locP_ofIso D qS β tL tD
                (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2)
                (unitLocalTriv S ⊤)).1)))
        have eq2 : locP2 D (pullbackQuotHom a.q h₂ rfl) tD hVU τ2 =
            (τ1.transUnit τ2).val * resRing (le_top : h₂ ⁻¹ᵁ Vk k ≤ ⊤)
              (if i.2 then 1 else (cp S h₁).2) := by
          rw [locP2_change D _ tD tD hVU τ1 τ2, LocalTriv.transUnit_refl, Units.val_one,
            map_one, mul_one]; congr 1
          rw [← hβ, ← hSp2]
          have hr := locP2_res D (qS ≫ β.hom) le_rfl tD (le_top : h₂ ⁻¹ᵁ Vk k ≤ ⊤)
            (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2)
            (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2)
            ((unitLocalTriv S ⊤).ofIso β)
          simp only [LocalTriv.res_refl] at hr
          exact ((locP_pullbackCongr D hfS (qS ≫ β.hom) tL tD
            (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2) hVU τ1).2).trans
            (hr.trans (congrArg (resRing (le_top : h₂ ⁻¹ᵁ Vk k ≤ ⊤))
              ((locP_ofIso D qS β tL tD
                (fun z _ => (hAff.isoSpec.inv.base ((cp S h₁).1.base z)).2)
                (unitLocalTriv S ⊤)).2)))
        rw [(locP_pullback D a.q h₂ rfl tL tD inf_le_right
          ((cocycleTriv a.C k).res inf_le_left)).1] at eq1
        rw [(locP_pullback D a.q h₂ rfl tL tD inf_le_right
          ((cocycleTriv a.C k).res inf_le_left)).2] at eq2
        by_cases hb : i.2 = true <;> simp only [pk, hb, ↓reduceIte, Bool.false_eq_true,
          map_one, mul_one] at eq1 eq2 ⊢
        · exact eq2
        · exact eq1
      have hzu : z ∈ S.basicOpen (h₂.app (Vk k) (pk k)) := by
        rw [hp_unit, S.basicOpen_of_isUnit (τ1.transUnit τ2).isUnit]; exact hzVk
      rw [← Scheme.preimage_basicOpen] at hzu
      exact Opens.mem_iSup.mpr ⟨k, hzu⟩
    let l : S ⟶ (W : Scheme.{u}) := IsOpenImmersion.lift W.ι h₂ hrngS
    have hl2 : l ≫ W.ι = h₂ := IsOpenImmersion.lift_fac W.ι h₂ hrngS
    have hl1 : l ≫ liftW = h₁ := by
      refine chartNat_app_injective D hL s i S ?_
      have hc := ConcreteCategory.congr_hom ((chartNat D hL s i).naturality l.op) liftW
      change (chartNat D hL s i).app (op S) (l ≫ liftW) =
        (koszulPresheaf D hL s).map l.op ((chartNat D hL s i).app (op (W : Scheme.{u})) liftW)
        at hc
      have hmc : (koszulPresheaf D hL s).map l.op
          ((koszulPresheaf D hL s).map W.ι.op ⟨f, qv⟩) =
          (koszulPresheaf D hL s).map h₂.op ⟨f, qv⟩ := by
        rw [← hl2, op_comp]
        exact (ConcreteCategory.congr_hom ((koszulPresheaf D hL s).map_comp W.ι.op l.op)
          ⟨f, qv⟩).symm
      have hsr : (koszulPresheaf D hL s).map h₂.op ⟨f, qv⟩ = (chartNat D hL s i).app (op S) h₁ := by
        rw [hS_eq, hpt_eq]; change koszulPtMap D L s h₂ _ = _
        rw [koszulPtMap_mk]
        exact ((mkKoszulPt_eq_iff _ _ _ _).mpr ⟨hfS, β, hβ⟩).symm
      exact hc.trans ((congrArg ((koszulPresheaf D hL s).map l.op) hcommW).trans (hmc.trans hsr))
    exact ⟨l, ⟨hl1, hl2⟩, fun l' ⟨_, hl'2⟩ => (cancel_mono W.ι).mp (hl'2.trans hl2.symm)⟩
  · rcases Quotient.exact (ha'.trans ha.symm) with ⟨δ, hδ⟩
    rcases Opens.mem_iSup.mp (a.C.cov trivial : z ∈ _) with ⟨k₀, hzk₀⟩
    let V0 : T.Opens := (a'.C.V k ⊓ a.C.V k₀) ⊓ f ⁻¹ᵁ U
    have hzV0 : z ∈ V0 := ⟨⟨hzk, hzk₀⟩, hzU⟩
    let τ' := (((cocycleTriv a'.C k).res (inf_le_left.trans inf_le_left : V0 ≤ _)).ofIso δ)
    let τ₀ := ((cocycleTriv a.C k₀).res (inf_le_left.trans inf_le_right : V0 ≤ _))
    have hp0 : resRing (le_inf (inf_le_left.trans inf_le_right) inf_le_right : V0 ≤ Vk k₀)
        (pk k₀) = (τ'.transUnit τ₀).val *
        resRing (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          (if i.2 then locP2 D a'.q tD inf_le_right ((cocycleTriv a'.C k).res inf_le_left)
           else locP1 D a'.q tL inf_le_right ((cocycleTriv a'.C k).res inf_le_left)) := by
      by_cases hb : i.2 = true <;> simp only [pk, hb, ↓reduceIte, Bool.false_eq_true]
      · rw [← locP2_res D a.q le_rfl tD _ inf_le_right inf_le_right _, ← hδ]
        simp only [LocalTriv.res_res]
        rw [locP2_change D (a'.q ≫ δ.hom) (tD.res le_rfl) (tD.res le_rfl) inf_le_right τ' τ₀,
          LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one,
          (locP_ofIso D a'.q δ (tL.res le_rfl) (tD.res le_rfl) inf_le_right _).2,
          ← locP2_res D a'.q le_rfl tD _ inf_le_right inf_le_right _]
        simp only [LocalTriv.res_res]
      · rw [← locP1_res D a.q le_rfl tL _ inf_le_right inf_le_right _, ← hδ]
        simp only [LocalTriv.res_res]
        rw [locP1_change D (a'.q ≫ δ.hom) (tL.res le_rfl) (tL.res le_rfl) inf_le_right τ' τ₀,
          LocalTriv.transUnit_refl, Units.val_one, map_one, mul_one,
          (locP_ofIso D a'.q δ (tL.res le_rfl) (tD.res le_rfl) inf_le_right _).1,
          ← locP1_res D a'.q le_rfl tL _ inf_le_right inf_le_right _]
        simp only [LocalTriv.res_res]
    have hzB0 : z ∈ T.basicOpen
        (resRing (le_inf (inf_le_left.trans inf_le_right) inf_le_right : V0 ≤ Vk k₀) (pk k₀)) := by
      rw [hp0, Scheme.basicOpen_mul, T.basicOpen_of_isUnit (τ'.transUnit τ₀).isUnit]
      refine ⟨hzV0, ?_⟩
      by_cases hb : i.2 = true <;> simp only [hb, ↓reduceIte, Bool.false_eq_true] at hbo ⊢ <;>
        exact (by rw [Scheme.basicOpen_res]; exact ⟨hzV0, hbo⟩)
    rw [Scheme.basicOpen_res] at hzB0
    exact Opens.mem_iSup.mpr ⟨k₀, hzB0.2⟩

private lemma isOpenImmersion_chartNat {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections) (i : ChartIdx D L) :
    IsOpenImmersion.presheaf (chartNat D hL s i) := by
  refine MorphismProperty.relative.of_exists fun T g => ?_
  let pt : KoszulPt D L s T := yonedaEquiv g
  obtain ⟨W, liftW, hcomm, huniq, -⟩ := chartPullback_data D hL s i T pt
  have hw : yoneda.map liftW ≫ chartNat D hL s i = yoneda.map W.ι ≫ g := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact hcomm.trans (by
      simpa [pt, yonedaEquiv] using (ConcreteCategory.congr_hom (g.naturality W.ι.op) (𝟙 T)).symm)
  have hlim : IsLimit (PullbackCone.mk (yoneda.map liftW) (yoneda.map W.ι) hw) := by
    refine evaluationJointlyReflectsLimits _ fun S => ?_
    refine ((Types.isLimit_iff _).mpr fun s' hs' => ?_).some
    let h₁ : S.unop ⟶ chartScheme D L s i := s' WalkingCospan.left
    let h₂ : S.unop ⟶ T := s' WalkingCospan.right
    have heq : (chartNat D hL s i).app S h₁ = (koszulPresheaf D hL s).map h₂.op pt := by
      have hL1 := hs' WalkingCospan.Hom.inl
      have hR1 := hs' WalkingCospan.Hom.inr
      have hg : g.app S h₂ = (koszulPresheaf D hL s).map h₂.op pt := by
        simpa [pt, yonedaEquiv] using (ConcreteCategory.congr_hom (g.naturality h₂.op) (𝟙 T))
      exact (hL1.trans hR1.symm).trans hg
    obtain ⟨l, ⟨hl1, hl2⟩, hl_uniq⟩ := huniq S.unop h₁ h₂ heq
    refine ⟨l, fun j => match j with
      | some WalkingPair.left => hl1
      | some WalkingPair.right => hl2
      | none =>
        (congrArg ((chartNat D hL s i).app S) hl1).trans (hs' WalkingCospan.Hom.inl),
      fun l' hl' => hl_uniq l' ⟨hl' WalkingCospan.left, hl' WalkingCospan.right⟩⟩
  exact ⟨(W : Scheme.{u}), yoneda.map liftW, W.ι, ⟨⟨hw⟩, ⟨hlim⟩⟩, inferInstance⟩

private lemma isLocallySurjective_chartNat {X : Scheme.{u}} (D : EffectiveCartierDivisor X)
    {L : X.Modules} (hL : IsLineBundle L) (s : L.sections) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology.{u}
      (Sigma.desc (chartNat D hL s)) := by
  refine ⟨fun {T} (pt : KoszulPt D L s T) => ?_⟩
  obtain ⟨a, ha⟩ := Quotient.exists_rep pt.2
  have : Epi a.q := a.epi
  let Wof (i : ChartIdx D L) : T.Opens := (chartPullback_data D hL s i T pt).choose
  have hcover : ∀ z : T, ∃ i : ChartIdx D L, z ∈ Wof i := fun z => by
    obtain ⟨U, hzU, hAffU, htL, htD, -⟩ :=
      exists_affine_triv3 hL D.isLineBundle D.isLineBundle (pt.1.base z)
    rcases Opens.mem_iSup.mp (a.C.cov trivial : z ∈ _) with ⟨k, hzk⟩
    let Vk : T.Opens := a.C.V k ⊓ pt.1 ⁻¹ᵁ U
    obtain ⟨A, hAffA, hzA, hAV⟩ := Opens.isBasis_iff_nbhd.mp T.isBasis_affineOpens
      (show z ∈ Vk from ⟨hzk, hzU⟩)
    let c0 : { U : X.Opens // IsAffineOpen U ∧ Nonempty (LocalTriv L U) ∧
        Nonempty (LocalTriv D.lineBundle U) } := ⟨U, hAffU, htL, htD⟩
    obtain ⟨c₁, c₂, hc⟩ :=
      (epi_koszulQuot_iff D hL (isLineBundle_cocycleMod a.C) a.q).mp a.epi
        U c0.2.2.1.some c0.2.2.2.some A hAffA (hAV.trans inf_le_right)
        ((cocycleTriv a.C k).res (hAV.trans inf_le_left))
    have hbo : z ∈ A.1 ∧ (z ∈ T.basicOpen (c₁ * locP1 D a.q c0.2.2.1.some (hAV.trans inf_le_right)
          ((cocycleTriv a.C k).res (hAV.trans inf_le_left))) ∨
        z ∈ T.basicOpen (c₂ * locP2 D a.q c0.2.2.2.some (hAV.trans inf_le_right)
          ((cocycleTriv a.C k).res (hAV.trans inf_le_left)))) := by
      refine ⟨hzA, ?_⟩
      have h1 : z ∈ T.basicOpen (1 : Γ(T, A)) := by rw [T.basicOpen_one]; exact hzA
      rw [← hc] at h1
      exact T.basicOpen_add_le _ _ h1
    rcases hbo.2 with h1 | h2
    · rw [Scheme.basicOpen_mul] at h1
      have hlr1 := locP1_res D a.q le_rfl c0.2.2.1.some hAV (inf_le_right : Vk ≤ pt.1 ⁻¹ᵁ U)
        (hAV.trans inf_le_right) ((cocycleTriv a.C k).res inf_le_left)
      rw [LocalTriv.res_refl, LocalTriv.res_res] at hlr1
      have h1' : z ∈ T.basicOpen (resRing hAV (locP1 D a.q c0.2.2.1.some inf_le_right
          ((cocycleTriv a.C k).res inf_le_left))) := by
        rw [← hlr1]; exact h1.2
      rw [Scheme.basicOpen_res] at h1'
      refine ⟨(c0, false), ?_⟩
      have hmem := (chartPullback_data D hL s (c0, false) T pt).choose_spec.choose_spec.2.2
        z a ha k hzk hzU
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      exact hmem h1'.2
    · rw [Scheme.basicOpen_mul] at h2
      have hlr2 := locP2_res D a.q le_rfl c0.2.2.2.some hAV (inf_le_right : Vk ≤ pt.1 ⁻¹ᵁ U)
        (hAV.trans inf_le_right) ((cocycleTriv a.C k).res inf_le_left)
      rw [LocalTriv.res_refl, LocalTriv.res_res] at hlr2
      have h2' : z ∈ T.basicOpen (resRing hAV (locP2 D a.q c0.2.2.2.some inf_le_right
          ((cocycleTriv a.C k).res inf_le_left))) := by
        rw [← hlr2]; exact h2.2
      rw [Scheme.basicOpen_res] at h2'
      refine ⟨(c0, true), ?_⟩
      have hmem := (chartPullback_data D hL s (c0, true) T pt).choose_spec.choose_spec.2.2
        z a ha k hzk hzU
      simp only [↓reduceIte] at hmem
      exact hmem h2'.2
  let 𝒰 : T.OpenCover := Scheme.Cover.mkOfCovers (ChartIdx D L)
    (fun i => (Wof i : Scheme.{u})) (fun i => (Wof i).ι)
    (fun z => by
      rcases hcover z with ⟨i, hzi⟩
      exact ⟨i, ⟨z, hzi⟩, rfl⟩)
  refine GrothendieckTopology.superset_covering Scheme.zariskiTopology
    ((Sieve.generate_le_iff _ _).mpr ?_) 𝒰.mem_grothendieckTopology
  rintro S g ⟨i⟩
  let liftW := (chartPullback_data D hL s i T pt).choose_spec.choose
  have hcomm := (chartPullback_data D hL s i T pt).choose_spec.choose_spec.1
  have hfac : (Sigma.ι (fun j => yoneda.obj (chartScheme D L s j)) i ≫
      Sigma.desc (chartNat D hL s)) = chartNat D hL s i := Sigma.ι_desc _ i
  refine ⟨(Sigma.ι (fun j => yoneda.obj (chartScheme D L s j)) i).app (op (Wof i : Scheme.{u}))
    liftW, ?_⟩
  have happ := ConcreteCategory.congr_hom
    (NatTrans.congr_app hfac (op (Wof i : Scheme.{u}))) liftW
  exact happ.trans hcomm

private theorem main_part1 (X : Scheme.{u}) (D : EffectiveCartierDivisor X)
    (L : X.Modules) (hL : IsLineBundle L) (s : L.sections) :
    Nonempty (RelativeProjSym (koszulCoker D L s)) := by
  let F : Sheaf Scheme.zariskiTopology.{u} (Type u) :=
    ⟨koszulPresheaf D hL s, isSheaf_koszulPresheaf D hL s⟩
  have hopen := isOpenImmersion_chartNat D hL s
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology.{u}
      (Sigma.desc (chartNat D hL s)) := isLocallySurjective_chartNat D hL s
  let rep := Scheme.LocalRepresentability.representableBy (F := F) hopen
  let Y : Scheme.{u} := (Scheme.LocalRepresentability.glueData (F := F) hopen).glued
  let univ : KoszulPt D L s Y := rep.homEquiv (𝟙 Y)
  obtain ⟨aU, haU⟩ := Quotient.exists_rep univ.2
  have : Epi aU.q := aU.epi
  have huniv_eq : univ = mkKoszulPt D L s univ.1 (cocycleMod aU.C)
      (isLineBundle_cocycleMod aU.C) aU.q aU.epi := by
    rcases (toSmallQuot D L s univ.1 (cocycleMod aU.C) (isLineBundle_cocycleMod aU.C)
      aU.q aU.epi).2 with ⟨β, hβ⟩
    exact Sigma.ext rfl (heq_of_eq (haU.symm.trans (Quotient.sound ⟨β, hβ⟩)))
  refine ⟨{
    scheme := Y
    π := univ.1
    twistingSheaf := cocycleMod aU.C
    isLineBundle_twistingSheaf := isLineBundle_cocycleMod aU.C
    tautQuot := aU.q
    epi_tautQuot := aU.epi
    existsUnique_lift := fun T f Q hQ q hq => by
      have : Epi q := hq
      let pt : KoszulPt D L s T := mkKoszulPt D L s f Q hQ q hq
      have hiff : ∀ g : T ⟶ Y,
          (∃ (h : g ≫ univ.1 = f) (α : (Scheme.Modules.pullback g).obj (cocycleMod aU.C) ≅ Q),
            pullbackQuotHom aU.q g h ≫ α.hom = q) ↔ rep.homEquiv g = pt := fun g => by
        have hnat : rep.homEquiv g =
            mkKoszulPt D L s (g ≫ univ.1) ((Scheme.Modules.pullback g).obj (cocycleMod aU.C))
              (isLineBundle_pullback g (isLineBundle_cocycleMod aU.C))
              (pullbackQuotHom aU.q g rfl) (epi_pullbackQuotHom aU.q g rfl) := by
          have h0 : rep.homEquiv g = koszulPtMap D L s g univ := by
            have := rep.homEquiv_comp g (𝟙 Y)
            rw [Category.comp_id] at this; exact this
          exact h0.trans ((congrArg (koszulPtMap D L s g) huniv_eq).trans
            (koszulPtMap_mk D L s g univ.1 _ _ aU.q aU.epi))
        have heq_iff : (rep.homEquiv g = pt) ↔
            (mkKoszulPt D L s (g ≫ univ.1) ((Scheme.Modules.pullback g).obj (cocycleMod aU.C))
              (isLineBundle_pullback g (isLineBundle_cocycleMod aU.C))
              (pullbackQuotHom aU.q g rfl) (epi_pullbackQuotHom aU.q g rfl) = pt) :=
          ⟨fun h => hnat.symm.trans h, fun h => hnat.trans h⟩
        rw [heq_iff, mkKoszulPt_eq_iff]
        constructor
        · rintro ⟨h, α, hα⟩
          refine ⟨h, α, ?_⟩
          rw [← hα]; dsimp [pullbackQuotHom]; simp only [Category.assoc]; congr 1
        · rintro ⟨h, α, hα⟩
          refine ⟨h, α, ?_⟩
          rw [← hα]; dsimp [pullbackQuotHom]; simp only [Category.assoc]; congr 1
      refine ⟨rep.homEquiv.symm pt, (hiff _).mpr (rep.homEquiv.apply_symm_apply pt),
        fun g hg => rep.homEquiv.injective (((hiff g).mp hg).trans
          (rep.homEquiv.apply_symm_apply pt).symm)⟩ }⟩

theorem solution :
    (∀ (X : Scheme.{u}) (D : EffectiveCartierDivisor X)
        (L : X.Modules), IsLineBundle L →
        ∀ s : L.sections,
          Nonempty (RelativeProjSym (koszulCoker D L s))) ∧
    (∀ (X : Scheme.{u}) (D : EffectiveCartierDivisor X),
      ∃ canonIso :
        ∀ {L L' : X.Modules} (_ : IsLineBundle L) (_ : IsLineBundle L')
          (s : L.sections) (s' : L'.sections)
          (φ : restrictToDivisor D L ≅ restrictToDivisor D L'),
          restrictSection D s ≫ φ.hom = restrictSection D s' →
          ∀ (Y : RelativeProjSym (koszulCoker D L s))
            (Y' : RelativeProjSym (koszulCoker D L' s')),
            Y.scheme ≅ Y'.scheme,
        (∀ {L L' : X.Modules} (hL : IsLineBundle L) (hL' : IsLineBundle L')
            (s : L.sections) (s' : L'.sections)
            (φ : restrictToDivisor D L ≅ restrictToDivisor D L')
            (hφ : restrictSection D s ≫ φ.hom = restrictSection D s')
            (Y : RelativeProjSym (koszulCoker D L s))
            (Y' : RelativeProjSym (koszulCoker D L' s')),
            (canonIso hL hL' s s' φ hφ Y Y').hom ≫ Y'.π = Y.π) ∧
        (∀ {L : X.Modules} (hL : IsLineBundle L) (s : L.sections)
            (Y : RelativeProjSym (koszulCoker D L s)),
            canonIso hL hL s s (Iso.refl _) (Category.comp_id _) Y Y = Iso.refl Y.scheme) ∧
        (∀ {L₁ L₂ L₃ : X.Modules}
            (hL₁ : IsLineBundle L₁) (hL₂ : IsLineBundle L₂) (hL₃ : IsLineBundle L₃)
            (s₁ : L₁.sections) (s₂ : L₂.sections) (s₃ : L₃.sections)
            (φ₁ : restrictToDivisor D L₁ ≅ restrictToDivisor D L₂)
            (φ₂ : restrictToDivisor D L₂ ≅ restrictToDivisor D L₃)
            (hφ₁ : restrictSection D s₁ ≫ φ₁.hom = restrictSection D s₂)
            (hφ₂ : restrictSection D s₂ ≫ φ₂.hom = restrictSection D s₃)
            (hφ₁₂ : restrictSection D s₁ ≫ (φ₁ ≪≫ φ₂).hom = restrictSection D s₃)
            (Y₁ : RelativeProjSym (koszulCoker D L₁ s₁))
            (Y₂ : RelativeProjSym (koszulCoker D L₂ s₂))
            (Y₃ : RelativeProjSym (koszulCoker D L₃ s₃)),
            canonIso hL₁ hL₃ s₁ s₃ (φ₁ ≪≫ φ₂) hφ₁₂ Y₁ Y₃ =
              canonIso hL₁ hL₂ s₁ s₂ φ₁ hφ₁ Y₁ Y₂ ≪≫ canonIso hL₂ hL₃ s₂ s₃ φ₂ hφ₂ Y₂ Y₃)) :=
  ⟨main_part1, main_part2⟩

end Mo377232Proof

theorem OMA.solution : type_of% @OMA.S_mo_377232.main :=
  Mo377232Proof.solution
