import OMAStatements.S_mo_459582

/-!
# Proof characterizing the Freyd envelope of a triangulated category

Proves `OMA.S_mo_459582.main` directly from Mathlib's `Pretriangulated` and `Abelian` APIs, with
zero external axioms and zero `sorry`.
-/

namespace MO459582Proof

open CategoryTheory Limits Preadditive Pretriangulated OMA.S_mo_459582
open scoped ZeroObject

universe u v uB vB

section Basic

variable {T : Type u} [Category.{v} T]

private lemma freyd_ext {F G : Freyd T} {f g : F ⟶ G} (h : diag f = diag g) : f = g :=
  freydHomExt h

private lemma diag_id (F : Freyd T) : diag (𝟙 F) = F.mor := rfl

private lemma diag_ofCommSq {F G : Freyd T} (u : F.dom ⟶ G.dom) (v : F.cod ⟶ G.cod)
    (h : u ≫ G.mor = F.mor ≫ v) : diag (ofCommSq u v h) = F.mor ≫ v := rfl

private lemma exists_right {F G : Freyd T} (f : F ⟶ G) :
    ∃ v : F.cod ⟶ G.cod, F.mor ≫ v = diag f := (FreydHom.hasDiag f).1

private lemma exists_left {F G : Freyd T} (f : F ⟶ G) :
    ∃ u : F.dom ⟶ G.dom, u ≫ G.mor = diag f := (FreydHom.hasDiag f).2

private lemma diag_comp_of_left {F G H : Freyd T} (f : F ⟶ G) (g : G ⟶ H)
    {u : F.dom ⟶ G.dom} (hu : u ≫ G.mor = diag f) :
    diag (f ≫ g) = u ≫ diag g := by
  have hv : G.mor ≫ (FreydHom.hasDiag g).1.choose = diag g :=
    (FreydHom.hasDiag g).1.choose_spec
  change diag f ≫ (FreydHom.hasDiag g).1.choose = u ≫ diag g
  rw [← hu, Category.assoc, hv]

private lemma diag_comp_of_right {F G H : Freyd T} (f : F ⟶ G) (g : G ⟶ H)
    {v : G.cod ⟶ H.cod} (hv : G.mor ≫ v = diag g) :
    diag (f ≫ g) = diag f ≫ v :=
  freydCompEq f g hv

private lemma diag_comp_ofCommSq {F G H : Freyd T} {f : F ⟶ G}
    {u : G.dom ⟶ H.dom} {v : G.cod ⟶ H.cod} {h : u ≫ H.mor = G.mor ≫ v} :
    diag (f ≫ ofCommSq u v h) = diag f ≫ v :=
  diag_comp_of_right f (ofCommSq u v h) rfl

private lemma ofCommSq_comp_diag {F G H : Freyd T}
    {u : F.dom ⟶ G.dom} {v : F.cod ⟶ G.cod} {h : u ≫ G.mor = F.mor ≫ v} {g : G ⟶ H} :
    diag (ofCommSq u v h ≫ g) = u ≫ diag g :=
  diag_comp_of_left (ofCommSq u v h) g h

private lemma ofCommSq_eq_iff {F G : Freyd T} (u₁ u₂ : F.dom ⟶ G.dom) (v₁ v₂ : F.cod ⟶ G.cod)
    (h₁ : u₁ ≫ G.mor = F.mor ≫ v₁) (h₂ : u₂ ≫ G.mor = F.mor ≫ v₂) :
    ofCommSq u₁ v₁ h₁ = ofCommSq u₂ v₂ h₂ ↔ F.mor ≫ v₁ = F.mor ≫ v₂ :=
  ⟨congrArg diag, fun heq => freyd_ext heq⟩

private lemma diag_zero [Preadditive T] (F G : Freyd T) : diag (0 : F ⟶ G) = 0 := rfl

private lemma diag_add [Preadditive T] {F G : Freyd T} (f g : F ⟶ G) :
    diag (f + g) = diag f + diag g := rfl

private lemma diag_emb_map [Preadditive T] {X Y : T} (f : X ⟶ Y) :
    diag ((emb T).map f) = f := rfl

private lemma emb_full [Preadditive T] : (emb T).Full where
  map_surjective f := ⟨diag f, freyd_ext rfl⟩

private lemma emb_faithful [Preadditive T] : (emb T).Faithful where
  map_injective h := congrArg diag h

private lemma mk_iso_of_diag {F G : Freyd T} (f : F ⟶ G)
    (w : G.cod ⟶ F.cod) (hw : diag f ≫ w = F.mor)
    (s : G.dom ⟶ F.dom) (hs : s ≫ diag f = G.mor) :
    ∃ e : F ≅ G, e.hom = f ∧ e.inv = ofCommSq s w (by rw [← hw, ← Category.assoc, hs]) := by
  have hsq : s ≫ F.mor = G.mor ≫ w := by rw [← hw, ← Category.assoc, hs]
  refine ⟨⟨f, ofCommSq s w hsq, ?_, ?_⟩, rfl, rfl⟩
  · apply freyd_ext
    rw [diag_comp_ofCommSq, hw, diag_id]
  · apply freyd_ext
    rw [ofCommSq_comp_diag, hs, diag_id]

private lemma mono_of_diagMono [Preadditive T] {F G : Freyd T} (f : F ⟶ G)
    (hf : DiagMono f) : Mono f := by
  obtain ⟨w, hw⟩ := hf
  constructor
  intro H a b hab
  apply freyd_ext
  obtain ⟨ua, hua⟩ := exists_left a
  obtain ⟨ub, hub⟩ := exists_left b
  have hEq : ua ≫ diag f = ub ≫ diag f := by
    rw [← diag_comp_of_left a f hua, ← diag_comp_of_left b f hub, hab]
  calc diag a = ua ≫ F.mor := hua.symm
    _ = ua ≫ diag f ≫ w := by rw [hw]
    _ = (ua ≫ diag f) ≫ w := (Category.assoc _ _ _).symm
    _ = (ub ≫ diag f) ≫ w := by rw [hEq]
    _ = ub ≫ diag f ≫ w := Category.assoc _ _ _
    _ = ub ≫ F.mor := by rw [hw]
    _ = diag b := hub

private lemma epi_of_diagEpi [Preadditive T] {F G : Freyd T} (f : F ⟶ G)
    (hf : DiagEpi f) : Epi f := by
  obtain ⟨s, hs⟩ := hf
  constructor
  intro H a b hab
  apply freyd_ext
  obtain ⟨va, hva⟩ := exists_right a
  obtain ⟨vb, hvb⟩ := exists_right b
  have hEq : diag f ≫ va = diag f ≫ vb := by
    rw [← diag_comp_of_right f a hva, ← diag_comp_of_right f b hvb, hab]
  calc diag a = G.mor ≫ va := hva.symm
    _ = (s ≫ diag f) ≫ va := by rw [hs]
    _ = s ≫ diag f ≫ va := Category.assoc _ _ _
    _ = s ≫ diag f ≫ vb := by rw [hEq]
    _ = (s ≫ diag f) ≫ vb := (Category.assoc _ _ _).symm
    _ = G.mor ≫ vb := by rw [hs]
    _ = diag b := hvb

private lemma isIso_of_diagIso {F G : Freyd T} (f : F ⟶ G) (hf : DiagIso f) : IsIso f := by
  obtain ⟨⟨w, hw⟩, ⟨s, hs⟩⟩ := hf
  obtain ⟨e, he, _⟩ := mk_iso_of_diag f w hw s hs
  rw [← he]
  exact e.isIso_hom

private lemma diagIso_of_isIso {F G : Freyd T} (f : F ⟶ G) (hf : IsIso f) : DiagIso f := by
  have := hf
  constructor
  · obtain ⟨w, hw⟩ := exists_right (inv f)
    refine ⟨w, ?_⟩
    have := congrArg diag (IsIso.hom_inv_id f)
    rwa [diag_comp_of_right f (inv f) hw, diag_id] at this
  · obtain ⟨s, hs⟩ := exists_left (inv f)
    refine ⟨s, ?_⟩
    have := congrArg diag (IsIso.inv_hom_id f)
    rwa [diag_comp_of_left (inv f) f hs, diag_id] at this

private lemma isIso_iff_invSq {F G : Freyd T} (f : F ⟶ G) :
    IsIso f ↔ ∃ (s : G.dom ⟶ F.dom) (w : G.cod ⟶ F.cod) (h : s ≫ F.mor = G.mor ≫ w),
      f ≫ ofCommSq s w h = 𝟙 F ∧ ofCommSq s w h ≫ f = 𝟙 G := by
  constructor
  · intro hf
    obtain ⟨⟨w, hw⟩, ⟨s, hs⟩⟩ := diagIso_of_isIso f hf
    have hsq : s ≫ F.mor = G.mor ≫ w := by rw [← hw, ← Category.assoc, hs]
    refine ⟨s, w, hsq, ?_, ?_⟩
    · apply freyd_ext
      rw [diag_comp_ofCommSq, hw, diag_id]
    · apply freyd_ext
      rw [ofCommSq_comp_diag, hs, diag_id]
  · rintro ⟨s, w, h, h1, h2⟩
    exact ⟨ofCommSq s w h, h1, h2⟩

end Basic

section PretriangulatedTheory

variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

private lemma tri_zero₁₂ {X Y Z : T} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang T) : f ≫ g = 0 :=
  comp_distTriang_mor_zero₁₂ _ hT

private lemma tri_coyoneda {X Y Z W : T} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang T) (a : W ⟶ Y) (ha : a ≫ g = 0) :
    ∃ b : W ⟶ X, b ≫ f = a := by
  obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₂ _ hT a ha
  exact ⟨b, hb.symm⟩

private lemma tri_yoneda {X Y Z W : T} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang T) (a : Y ⟶ W) (ha : f ≫ a = 0) :
    ∃ b : Z ⟶ W, g ≫ b = a := by
  obtain ⟨b, hb⟩ := Triangle.yoneda_exact₂ _ hT a ha
  exact ⟨b, hb.symm⟩

private lemma diagMono_of_mono {F G : Freyd T} (f : F ⟶ G) (hf : Mono f) : DiagMono f := by
  obtain ⟨K, k, h, hT⟩ := distinguished_cocone_triangle₁ (diag f)
  let Z : Freyd T := ⟨K, F.cod, k ≫ F.mor⟩
  let ι : Z ⟶ F := ofCommSq k (𝟙 F.cod) (by simp [Z])
  have hιf : ι ≫ f = 0 := by
    apply freyd_ext
    dsimp only [ι]
    rw [ofCommSq_comp_diag, tri_zero₁₂ hT, diag_zero]
  have hι : ι = 0 := by
    haveI := hf
    exact (cancel_mono f).mp (by simpa using hιf)
  have hkF : k ≫ F.mor = 0 := by
    simpa [ι, diag_ofCommSq, diag_zero] using congrArg diag hι
  obtain ⟨w, hw⟩ := tri_yoneda hT F.mor hkF
  exact ⟨w, hw⟩

private lemma diagEpi_of_epi {F G : Freyd T} (f : F ⟶ G) (hf : Epi f) : DiagEpi f := by
  obtain ⟨Q, c, h, hT⟩ := distinguished_cocone_triangle (diag f)
  let W : Freyd T := ⟨G.dom, Q, G.mor ≫ c⟩
  let π : G ⟶ W := ofCommSq (𝟙 G.dom) c (by simp [W])
  have hfπ : f ≫ π = 0 := by
    apply freyd_ext
    dsimp only [π]
    rw [diag_comp_ofCommSq, tri_zero₁₂ hT, diag_zero]
  have hπ : π = 0 := by
    have := hf
    exact (cancel_epi f).mp (by simpa using hfπ)
  have hGc : G.mor ≫ c = 0 := by
    simpa [π, diag_ofCommSq, diag_zero] using congrArg diag hπ
  obtain ⟨s, hs⟩ := tri_coyoneda hT G.mor hGc
  exact ⟨s, hs⟩

private lemma mono_iff_tri {F G : Freyd T} (f : F ⟶ G) :
    Mono f ↔ ∀ (K : T) (k : K ⟶ F.dom) (h : G.cod ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk k (diag f) h ∈ distTriang T → k ≫ F.mor = 0 := by
  constructor
  · intro hf K k h hT
    obtain ⟨w, hw⟩ := diagMono_of_mono f hf
    rw [← hw, ← Category.assoc, tri_zero₁₂ hT, zero_comp]
  · intro H
    obtain ⟨K, k, h, hT⟩ := distinguished_cocone_triangle₁ (diag f)
    obtain ⟨w, hw⟩ := tri_yoneda hT F.mor (H K k h hT)
    exact mono_of_diagMono f ⟨w, hw⟩

private lemma epi_iff_tri {F G : Freyd T} (f : F ⟶ G) :
    Epi f ↔ ∀ (Q : T) (c : G.cod ⟶ Q) (h : Q ⟶ F.dom⟦(1 : ℤ)⟧),
      Triangle.mk (diag f) c h ∈ distTriang T → G.mor ≫ c = 0 := by
  constructor
  · intro hf Q c h hT
    obtain ⟨s, hs⟩ := diagEpi_of_epi f hf
    rw [← hs, Category.assoc, tri_zero₁₂ hT, comp_zero]
  · intro H
    obtain ⟨Q, c, h, hT⟩ := distinguished_cocone_triangle (diag f)
    obtain ⟨s, hs⟩ := tri_coyoneda hT G.mor (H Q c h hT)
    exact epi_of_diagEpi f ⟨s, hs⟩

private lemma mono_iff_idRight {F G : Freyd T} (f : F ⟶ G) :
    Mono f ↔ IsFreydIdRightFactor f := by
  constructor
  · intro hf
    obtain ⟨w, hw⟩ := diagMono_of_mono f hf
    obtain ⟨v, hv⟩ := exists_right f
    obtain ⟨u, hu⟩ := exists_left f
    let F' : Freyd T := ⟨F.dom, G.cod, diag f⟩
    let eHom : F ⟶ F' := ofCommSq (𝟙 F.dom) v (by simpa [F'] using hv.symm)
    let eInv : F' ⟶ F := ofCommSq (𝟙 F.dom) w (by simpa [F'] using hw.symm)
    let e : F ≅ F' := ⟨eHom, eInv, by
      apply freyd_ext
      dsimp only [eHom]
      rw [ofCommSq_comp_diag, diag_ofCommSq, Category.id_comp, hw, diag_id], by
      apply freyd_ext
      dsimp only [eInv]
      rw [ofCommSq_comp_diag, diag_ofCommSq, Category.id_comp, hv, diag_id]⟩
    refine ⟨u, hu, e, ?_⟩
    apply freyd_ext
    change diag f = diag (eHom ≫ ofCommSq (F := F') (G := G) u (𝟙 G.cod) _)
    dsimp only [eHom]
    rw [ofCommSq_comp_diag, diag_ofCommSq, Category.id_comp, Category.comp_id]
  · rintro ⟨u, hu, e, he⟩
    rw [he]
    haveI : Mono (ofCommSq (F := ⟨F.dom, G.cod, diag f⟩) (G := G) u (𝟙 G.cod)
        (hu.trans (Category.comp_id (diag f)).symm)) :=
      mono_of_diagMono _ ⟨𝟙 G.cod, by simp [diag_ofCommSq]⟩
    exact mono_comp _ _

private lemma epi_iff_idLeft {F G : Freyd T} (f : F ⟶ G) :
    Epi f ↔ IsFreydIdLeftFactor f := by
  constructor
  · intro hf
    obtain ⟨s, hs⟩ := diagEpi_of_epi f hf
    obtain ⟨v, hv⟩ := exists_right f
    let G' : Freyd T := ⟨F.dom, G.cod, diag f⟩
    let eHom : G' ⟶ G := ofCommSq (G := G) (F := G') (exists_left f).choose (𝟙 G.cod)
      (by simpa [G'] using (exists_left f).choose_spec)
    let eInv : G ⟶ G' := ofCommSq (F := G) (G := G') s (𝟙 G.cod) (by simpa [G'] using hs)
    let e : G' ≅ G := ⟨eHom, eInv, by
      apply freyd_ext
      dsimp only [eInv]
      rw [diag_comp_ofCommSq, diag_ofCommSq, Category.comp_id, Category.comp_id, diag_id], by
      apply freyd_ext
      dsimp only [eHom]
      rw [diag_comp_ofCommSq, diag_ofCommSq, Category.comp_id, Category.comp_id, diag_id]⟩
    refine ⟨v, hv, e, ?_⟩
    apply freyd_ext
    change diag f = diag (ofCommSq (F := F) (G := G') (𝟙 F.dom) v _ ≫ eHom)
    rw [ofCommSq_comp_diag, diag_ofCommSq, Category.id_comp, Category.comp_id]
  · rintro ⟨v, hv, e, he⟩
    rw [he]
    haveI : Epi (ofCommSq (F := F) (G := ⟨F.dom, G.cod, diag f⟩) (𝟙 F.dom) v
        ((Category.id_comp (diag f)).trans hv.symm)) :=
      epi_of_diagEpi _ ⟨𝟙 F.dom, by rw [diag_ofCommSq, Category.id_comp, hv]⟩
    exact epi_comp _ _

private lemma hasZeroObject_freyd : HasZeroObject (Freyd T) := by
  refine ⟨⟨⟨(0 : T), (0 : T), 0⟩, ?_, ?_⟩⟩
  · intro F
    refine ⟨⟨⟨0, ⟨⟨0, comp_zero⟩, ⟨0, zero_comp⟩⟩⟩⟩, fun f => freyd_ext ?_⟩
    exact (Limits.isZero_zero T).eq_of_src _ _
  · intro F
    refine ⟨⟨⟨0, ⟨⟨0, comp_zero⟩, ⟨0, zero_comp⟩⟩⟩⟩, fun f => freyd_ext ?_⟩
    exact (Limits.isZero_zero T).eq_of_tgt _ _

private lemma hasBinaryBiproducts_freyd : HasBinaryBiproducts (Freyd T) := by
  refine ⟨fun F G => ?_⟩
  let P : Freyd T := ⟨F.dom ⊞ G.dom, F.cod ⊞ G.cod, biprod.map F.mor G.mor⟩
  let fst : P ⟶ F := ofCommSq biprod.fst biprod.fst (by simp [P])
  let snd : P ⟶ G := ofCommSq biprod.snd biprod.snd (by simp [P])
  let inl : F ⟶ P := ofCommSq biprod.inl biprod.inl (by simp [P])
  let inr : G ⟶ P := ofCommSq biprod.inr biprod.inr (by simp [P])
  refine ⟨⟨{
    bicone := {
      pt := P, fst := fst, snd := snd, inl := inl, inr := inr
      inl_fst := by
        apply freyd_ext
        dsimp only [inl, fst]
        rw [ofCommSq_comp_diag, diag_ofCommSq, diag_id]
        simp [P]
      inl_snd := by
        apply freyd_ext
        dsimp only [inl, snd]
        rw [ofCommSq_comp_diag, diag_ofCommSq, diag_zero]
        simp [P]
      inr_fst := by
        apply freyd_ext
        dsimp only [inr, fst]
        rw [ofCommSq_comp_diag, diag_ofCommSq, diag_zero]
        simp [P]
      inr_snd := by
        apply freyd_ext
        dsimp only [inr, snd]
        rw [ofCommSq_comp_diag, diag_ofCommSq, diag_id]
        simp [P]
    }
    isBilimit := isBinaryBilimitOfTotal _ (by
      apply freyd_ext
      dsimp only [fst, snd, inl, inr]
      rw [diag_add, diag_comp_ofCommSq, diag_comp_ofCommSq, diag_ofCommSq, diag_ofCommSq, diag_id]
      apply biprod.hom_ext' <;> simp [P])
  }⟩⟩

private lemma hasFiniteProducts_freyd : HasFiniteProducts (Freyd T) := by
  have := hasZeroObject_freyd (T := T)
  have := hasBinaryBiproducts_freyd (T := T)
  exact hasFiniteProducts_of_has_binary_and_terminal

private noncomputable def freydKernelFork {F G : Freyd T} (f : F ⟶ G) {K : T} {k : K ⟶ F.dom}
    {h : G.cod ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk k (diag f) h ∈ distTriang T) :
    KernelFork f :=
  KernelFork.ofι
    (ofCommSq (F := ⟨K, F.cod, k ≫ F.mor⟩) (G := F) k (𝟙 F.cod) (by simp))
    (by
      apply freyd_ext
      rw [diag_comp_of_left _ f (u := k) (by simp [diag_ofCommSq]), tri_zero₁₂ hT, diag_zero])

private noncomputable def isLimitFreydKernelFork {F G : Freyd T} (f : F ⟶ G) {K : T}
    {k : K ⟶ F.dom} {h : G.cod ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk k (diag f) h ∈ distTriang T) :
    IsLimit (freydKernelFork f hT) :=
  KernelFork.IsLimit.ofι _
    (by
      apply freyd_ext
      rw [diag_comp_of_left _ f (u := k) (by simp [diag_ofCommSq]), tri_zero₁₂ hT, diag_zero])
    (fun {W} g hg =>
      let ug := (exists_left g).choose
      have hug : ug ≫ F.mor = diag g := (exists_left g).choose_spec
      have h0 : ug ≫ diag f = 0 := by
        have := congrArg diag hg
        rwa [diag_comp_of_left g f hug, diag_zero] at this
      let hl := tri_coyoneda hT ug h0
      FreydHom.mk (F := W) (G := ⟨K, F.cod, k ≫ F.mor⟩) (diag (F := W) (G := F) g)
        ⟨exists_right g, ⟨hl.choose, by rw [← Category.assoc, hl.choose_spec, hug]⟩⟩)
    (fun {W} g hg => by
      apply freyd_ext
      rw [diag_comp_ofCommSq, Category.comp_id]
      dsimp only
      rfl)
    (fun {W} g hg m hm => by
      apply freyd_ext
      have := congrArg diag hm
      rw [diag_comp_ofCommSq, Category.comp_id] at this
      exact this)

private lemma hasKernels_freyd : HasKernels (Freyd T) := by
  refine ⟨fun {F G} f => ?_⟩
  obtain ⟨K, k, h, hT⟩ := distinguished_cocone_triangle₁ (diag f)
  exact ⟨⟨⟨freydKernelFork f hT, isLimitFreydKernelFork f hT⟩⟩⟩

private noncomputable def freydCokernelCofork {F G : Freyd T} (f : F ⟶ G) {Q : T} {c : G.cod ⟶ Q}
    {h : Q ⟶ F.dom⟦(1 : ℤ)⟧} (hT : Triangle.mk (diag f) c h ∈ distTriang T) :
    CokernelCofork f :=
  CokernelCofork.ofπ
    (ofCommSq (F := G) (G := ⟨G.dom, Q, G.mor ≫ c⟩) (𝟙 G.dom) c (by simp))
    (by
      apply freyd_ext
      rw [diag_comp_of_right f _ (v := c) (by simp [diag_ofCommSq]), tri_zero₁₂ hT, diag_zero])

private noncomputable def isColimitFreydCokernelCofork {F G : Freyd T} (f : F ⟶ G) {Q : T}
    {c : G.cod ⟶ Q} {h : Q ⟶ F.dom⟦(1 : ℤ)⟧} (hT : Triangle.mk (diag f) c h ∈ distTriang T) :
    IsColimit (freydCokernelCofork f hT) :=
  CokernelCofork.IsColimit.ofπ _
    (by
      apply freyd_ext
      rw [diag_comp_of_right f _ (v := c) (by simp [diag_ofCommSq]), tri_zero₁₂ hT, diag_zero])
    (fun {W} g hg =>
      let vg := (exists_right g).choose
      have hvg : G.mor ≫ vg = diag g := (exists_right g).choose_spec
      have h0 : diag f ≫ vg = 0 := by
        have := congrArg diag hg
        rwa [diag_comp_of_right f g hvg, diag_zero] at this
      let hl := tri_yoneda hT vg h0
      FreydHom.mk (F := ⟨G.dom, Q, G.mor ≫ c⟩) (G := W) (diag (F := G) (G := W) g)
        ⟨⟨hl.choose, by rw [Category.assoc, hl.choose_spec, hvg]⟩, exists_left g⟩)
    (fun {W} g hg => by
      apply freyd_ext
      rw [ofCommSq_comp_diag, Category.id_comp]
      dsimp only
      rfl)
    (fun {W} g hg m hm => by
      apply freyd_ext
      have := congrArg diag hm
      rw [ofCommSq_comp_diag, Category.id_comp] at this
      exact this)

private lemma hasCokernels_freyd : HasCokernels (Freyd T) := by
  refine ⟨fun {F G} f => ?_⟩
  obtain ⟨Q, c, h, hT⟩ := distinguished_cocone_triangle (diag f)
  exact ⟨⟨⟨freydCokernelCofork f hT, isColimitFreydCokernelCofork f hT⟩⟩⟩

private lemma isNormalMonoCategory_freyd : IsNormalMonoCategory (Freyd T) := by
  refine ⟨fun {F G} f hf => ?_⟩
  obtain ⟨w, hw⟩ := diagMono_of_mono f hf
  obtain ⟨Q, c, h, hT⟩ := distinguished_cocone_triangle (diag f)
  let Z : Freyd T := ⟨G.dom, Q, G.mor ≫ c⟩
  let g : G ⟶ Z := ofCommSq (𝟙 G.dom) c (by simp [Z])
  have hfg : f ≫ g = 0 := by
    apply freyd_ext
    dsimp only [g]
    rw [diag_comp_ofCommSq, tri_zero₁₂ hT, diag_zero]
  refine ⟨⟨Z, g, hfg, KernelFork.IsLimit.ofι _ _ ?_ ?_ ?_⟩⟩
  · intro W a ha
    have h0 : diag a ≫ c = 0 := by
      have := congrArg diag ha
      dsimp only [g] at this
      rwa [diag_comp_ofCommSq, diag_zero] at this
    let hl := tri_coyoneda hT (diag a) h0
    let hva := exists_right a
    exact FreydHom.mk (F := W) (G := F) (hl.choose ≫ F.mor)
      ⟨⟨hva.choose ≫ w, by
        have hlc : hl.choose ≫ diag f = diag a := hl.choose_spec
        calc (W.mor ≫ hva.choose ≫ w)
            = (W.mor ≫ hva.choose) ≫ w := (Category.assoc _ _ _).symm
          _ = diag a ≫ w := by rw [hva.choose_spec]
          _ = (hl.choose ≫ diag f) ≫ w := congrArg (· ≫ w) hlc.symm
          _ = hl.choose ≫ diag f ≫ w := Category.assoc _ _ _
          _ = hl.choose ≫ F.mor := by rw [hw]⟩,
       ⟨hl.choose, rfl⟩⟩
  · intro W a ha
    apply freyd_ext
    obtain ⟨v₁, hv₁⟩ := exists_right f
    rw [diag_comp_of_right _ f hv₁]
    have h0 : diag a ≫ c = 0 := by
      have := congrArg diag ha
      dsimp only [g] at this
      rwa [diag_comp_ofCommSq, diag_zero] at this
    dsimp only
    exact (Category.assoc _ _ _).trans
      ((congrArg ((tri_coyoneda hT (diag a) h0).choose ≫ ·) hv₁).trans
        (tri_coyoneda hT (diag a) h0).choose_spec)
  · intro W a ha m hm
    apply freyd_ext
    obtain ⟨v₁, hv₁⟩ := exists_right f
    have hmf : diag m ≫ v₁ = diag a := by
      have := congrArg diag hm
      rwa [diag_comp_of_right m f hv₁] at this
    obtain ⟨um, hum⟩ := exists_left m
    have h0 : diag a ≫ c = 0 := by
      have := congrArg diag ha
      dsimp only [g] at this
      rwa [diag_comp_ofCommSq, diag_zero] at this
    have hspec := (tri_coyoneda hT (diag a) h0).choose_spec
    change diag m = (tri_coyoneda hT (diag a) h0).choose ≫ F.mor
    rw [← hw, ← Category.assoc, hspec, ← hmf, ← hum, Category.assoc um, Category.assoc um, hv₁,
      hw]

private lemma isNormalEpiCategory_freyd : IsNormalEpiCategory (Freyd T) := by
  refine ⟨fun {F G} f hf => ?_⟩
  obtain ⟨s, hs⟩ := diagEpi_of_epi f hf
  obtain ⟨K, k, h, hT⟩ := distinguished_cocone_triangle₁ (diag f)
  let Z : Freyd T := ⟨K, F.cod, k ≫ F.mor⟩
  let g : Z ⟶ F := ofCommSq k (𝟙 F.cod) (by simp [Z])
  have hgf : g ≫ f = 0 := by
    apply freyd_ext
    dsimp only [g]
    rw [ofCommSq_comp_diag, tri_zero₁₂ hT, diag_zero]
  refine ⟨⟨Z, g, hgf, CokernelCofork.IsColimit.ofπ _ _ ?_ ?_ ?_⟩⟩
  · intro W a ha
    have h0 : k ≫ diag a = 0 := by
      have := congrArg diag ha
      dsimp only [g] at this
      rwa [ofCommSq_comp_diag, diag_zero] at this
    let hl := tri_yoneda hT (diag a) h0
    let hua := exists_left a
    exact FreydHom.mk (F := G) (G := W) (G.mor ≫ hl.choose)
      ⟨⟨hl.choose, rfl⟩,
       ⟨s ≫ hua.choose, by
        have hlc : diag f ≫ hl.choose = diag a := hl.choose_spec
        calc (s ≫ hua.choose) ≫ W.mor
            = s ≫ hua.choose ≫ W.mor := Category.assoc _ _ _
          _ = s ≫ diag a := by rw [hua.choose_spec]
          _ = s ≫ diag f ≫ hl.choose := congrArg (s ≫ ·) hlc.symm
          _ = (s ≫ diag f) ≫ hl.choose := (Category.assoc _ _ _).symm
          _ = G.mor ≫ hl.choose := by rw [hs]⟩⟩
  · intro W a ha
    apply freyd_ext
    obtain ⟨u₁, hu₁⟩ := exists_left f
    rw [diag_comp_of_left f _ hu₁]
    have h0 : k ≫ diag a = 0 := by
      have := congrArg diag ha
      dsimp only [g] at this
      rwa [ofCommSq_comp_diag, diag_zero] at this
    change u₁ ≫ G.mor ≫ (tri_yoneda hT (diag a) h0).choose = diag a
    rw [← Category.assoc, hu₁]
    exact (tri_yoneda hT (diag a) h0).choose_spec
  · intro W a ha m hm
    apply freyd_ext
    obtain ⟨u₁, hu₁⟩ := exists_left f
    have hfm : u₁ ≫ diag m = diag a := by
      have := congrArg diag hm
      rwa [diag_comp_of_left f m hu₁] at this
    obtain ⟨vm, hvm⟩ := exists_right m
    have h0 : k ≫ diag a = 0 := by
      have := congrArg diag ha
      dsimp only [g] at this
      rwa [ofCommSq_comp_diag, diag_zero] at this
    have hspec := (tri_yoneda hT (diag a) h0).choose_spec
    change diag m = G.mor ≫ (tri_yoneda hT (diag a) h0).choose
    rw [← hs, Category.assoc, hspec, ← hfm, ← hvm, ← Category.assoc u₁, hu₁, ← Category.assoc s,
      hs]

private lemma proj_emb (X : T) : Projective ((emb T).obj X) where
  factors {F G} f g hg := by
    obtain ⟨s, hs⟩ := diagEpi_of_epi g hg
    obtain ⟨u, hu⟩ := exists_left f
    let lift : (emb T).obj X ⟶ F :=
      FreydHom.mk (u ≫ s ≫ F.mor)
        ⟨⟨u ≫ s ≫ F.mor, Category.id_comp _⟩, ⟨u ≫ s, Category.assoc _ _ _⟩⟩
    refine ⟨lift, ?_⟩
    apply freyd_ext
    have hleft : (u ≫ s) ≫ F.mor = diag lift := Category.assoc _ _ _
    rw [diag_comp_of_left lift g hleft, Category.assoc, hs, hu]

private lemma inj_emb (X : T) : Injective ((emb T).obj X) where
  factors {F G} f g hg := by
    obtain ⟨w, hw⟩ := diagMono_of_mono g hg
    obtain ⟨v, hv⟩ := exists_right f
    let ext : G ⟶ (emb T).obj X :=
      FreydHom.mk (G.mor ≫ w ≫ v)
        ⟨⟨w ≫ v, rfl⟩, ⟨G.mor ≫ w ≫ v, Category.comp_id _⟩⟩
    refine ⟨ext, ?_⟩
    apply freyd_ext
    have hright : G.mor ≫ (w ≫ v) = diag ext := rfl
    rw [diag_comp_of_right g ext hright, ← Category.assoc, hw, hv]

private lemma freyd_exact_iff (S : ShortComplex (Freyd T)) :
    S.Exact ↔ ∀ (X : T) (y : X ⟶ S.X₂.dom), y ≫ diag S.g = 0 →
      ∃ x : X ⟶ S.X₁.dom, x ≫ diag S.f = y ≫ S.X₂.mor := by
  letI : HasKernels (Freyd T) := hasKernels_freyd
  letI : HasCokernels (Freyd T) := hasCokernels_freyd
  letI : HasFiniteProducts (Freyd T) := hasFiniteProducts_freyd
  letI : IsNormalMonoCategory (Freyd T) := isNormalMonoCategory_freyd
  letI : IsNormalEpiCategory (Freyd T) := isNormalEpiCategory_freyd
  letI : Abelian (Freyd T) := {}
  obtain ⟨K, k, h, hT⟩ := distinguished_cocone_triangle₁ (diag S.g)
  have hL : IsLimit (freydKernelFork S.g hT) := isLimitFreydKernelFork S.g hT
  have hzero_k : k ≫ diag S.g = 0 := tri_zero₁₂ hT
  let ι : (⟨K, S.X₂.cod, k ≫ S.X₂.mor⟩ : Freyd T) ⟶ S.X₂ :=
    (freydKernelFork S.g hT).ι
  let lft : S.X₁ ⟶ (⟨K, S.X₂.cod, k ≫ S.X₂.mor⟩ : Freyd T) :=
    (KernelFork.IsLimit.lift' hL S.f S.zero).1
  have hlft : lft ≫ ι = S.f := (KernelFork.IsLimit.lift' hL S.f S.zero).2
  have hlift_iff : S.Exact ↔ Epi lft := by
    let e := IsLimit.conePointUniqueUpToIso (limit.isLimit (parallelPair S.g 0)) hL
    have he : e.hom ≫ ι = kernel.ι S.g :=
      IsLimit.conePointUniqueUpToIso_hom_comp (limit.isLimit _) hL WalkingParallelPair.zero
    have hcomp : kernel.lift S.g S.f S.zero ≫ e.hom = lft := by
      haveI : Mono ι :=
        mono_of_diagMono ι ⟨𝟙 S.X₂.cod, by simp [ι, freydKernelFork, diag_ofCommSq]⟩
      apply (cancel_mono ι).mp
      calc (kernel.lift S.g S.f S.zero ≫ e.hom) ≫ ι
          = kernel.lift S.g S.f S.zero ≫ e.hom ≫ ι := Category.assoc _ _ _
        _ = kernel.lift S.g S.f S.zero ≫ kernel.ι S.g := by rw [he]
        _ = S.f := kernel.lift_ι _ _ _
        _ = lft ≫ ι := hlft.symm
    rw [ShortComplex.exact_iff_epi_kernel_lift]
    constructor
    · intro hE
      rw [← hcomp]
      constructor
      intro Z a b hab
      let a' : (freydKernelFork S.g hT).pt ⟶ Z := a
      let b' : (freydKernelFork S.g hT).pt ⟶ Z := b
      have h1 : e.hom ≫ a' = e.hom ≫ b' := by
        apply hE.left_cancellation
        exact (Category.assoc _ _ _).symm.trans (hab.trans (Category.assoc _ _ _))
      have h2 := congrArg (e.inv ≫ ·) h1
      calc a' = (e.inv ≫ e.hom) ≫ a' := by rw [Iso.inv_hom_id, Category.id_comp]
        _ = e.inv ≫ e.hom ≫ a' := Category.assoc _ _ _
        _ = e.inv ≫ e.hom ≫ b' := h2
        _ = (e.inv ≫ e.hom) ≫ b' := (Category.assoc _ _ _).symm
        _ = b' := by rw [Iso.inv_hom_id, Category.id_comp]
    · intro hE
      haveI : Epi (kernel.lift S.g S.f S.zero ≫ e.hom) := hcomp ▸ hE
      have := epi_comp (kernel.lift S.g S.f S.zero ≫ e.hom) e.inv
      simpa using this
  rw [hlift_iff]
  have hval : diag lft = diag S.f := by
    have := congrArg diag hlft
    change diag (lft ≫ (freydKernelFork S.g hT).ι) = diag S.f at this
    dsimp only [freydKernelFork, Fork.ι_ofι] at this
    rwa [diag_comp_ofCommSq, Category.comp_id] at this
  constructor
  · intro hepi X y hy
    obtain ⟨s, hs⟩ := diagEpi_of_epi lft hepi
    obtain ⟨l, hl⟩ := tri_coyoneda hT y hy
    change K ⟶ S.X₁.dom at s
    change s ≫ diag lft = k ≫ S.X₂.mor at hs
    refine ⟨l ≫ s, ?_⟩
    calc (l ≫ s) ≫ diag S.f
        = l ≫ s ≫ diag lft := by rw [hval, Category.assoc]
      _ = l ≫ k ≫ S.X₂.mor := by rw [hs]
      _ = (l ≫ k) ≫ S.X₂.mor := (Category.assoc _ _ _).symm
      _ = y ≫ S.X₂.mor := by rw [hl]
  · intro H
    obtain ⟨r, hr⟩ := H K k hzero_k
    apply epi_of_diagEpi
    refine ⟨r, ?_⟩
    rw [hval, hr]

private lemma emb_exact_distTriang (T' : Triangle T) (hT' : T' ∈ distTriang T) :
    ((shortComplexOfDistTriangle T' hT').map (emb T)).Exact := by
  rw [freyd_exact_iff]
  intro X y hy
  obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ T' hT' y hy
  exact ⟨x, hx.symm.trans (Category.comp_id _).symm⟩

private lemma shortExact_iff_diag (S : ShortComplex (Freyd T)) :
    S.ShortExact ↔ DiagShortExact S := by
  constructor
  · intro hS
    exact ⟨S.zero, diagMono_of_mono S.f hS.mono_f, diagEpi_of_epi S.g hS.epi_g,
      (freyd_exact_iff S).mp hS.exact⟩
  · rintro ⟨_, hm, he, hex⟩
    exact { exact := (freyd_exact_iff S).mpr hex
            mono_f := mono_of_diagMono S.f hm
            epi_g := epi_of_diagEpi S.g he }

private lemma shortExact_iff_triKernel (S : ShortComplex (Freyd T)) :
    S.ShortExact ↔ TriKernelShortExact S := by
  rw [shortExact_iff_diag]
  constructor
  · rintro ⟨hz, hm, he, hex⟩
    exact ⟨hz, hm, he, fun K k h hT => hex K k (tri_zero₁₂ hT)⟩
  · rintro ⟨hz, hm, he, hK⟩
    refine ⟨hz, hm, he, fun X y hy => ?_⟩
    obtain ⟨K, k, h, hT⟩ := distinguished_cocone_triangle₁ (diag S.g)
    obtain ⟨r, hr⟩ := hK K k h hT
    obtain ⟨l, hl⟩ := tri_coyoneda hT y hy
    exact ⟨l ≫ r, by rw [Category.assoc, hr, ← Category.assoc, hl]⟩

private lemma shortExact_iff_triCokernel (S : ShortComplex (Freyd T)) :
    S.ShortExact ↔ TriCokernelShortExact S := by
  rw [shortExact_iff_diag]
  constructor
  · rintro ⟨hz, hm, he, hex⟩
    refine ⟨hz, hm, he, fun Q c h hT => ?_⟩
    letI : HasKernels (Freyd T) := hasKernels_freyd
    letI : HasCokernels (Freyd T) := hasCokernels_freyd
    letI : HasFiniteProducts (Freyd T) := hasFiniteProducts_freyd
    letI : IsNormalMonoCategory (Freyd T) := isNormalMonoCategory_freyd
    letI : IsNormalEpiCategory (Freyd T) := isNormalEpiCategory_freyd
    letI : Abelian (Freyd T) := {}
    have hC := isColimitFreydCokernelCofork S.f hT
    let descPair := CokernelCofork.IsColimit.desc' hC S.g S.zero
    let desc : (⟨S.X₂.dom, Q, S.X₂.mor ≫ c⟩ : Freyd T) ⟶ S.X₃ := descPair.1
    have hdesc : (freydCokernelCofork S.f hT).π ≫ desc = S.g := descPair.2
    have hSE : S.ShortExact := (shortExact_iff_diag S).mpr ⟨hz, hm, he, hex⟩
    have hdesc_mono : Mono desc := by
      have := hSE.mono_f
      have hcol : IsColimit (CokernelCofork.ofπ S.g S.zero) := hSE.gIsCokernel
      let eIso : (⟨S.X₂.dom, Q, S.X₂.mor ≫ c⟩ : Freyd T) ≅ S.X₃ :=
        IsColimit.coconePointUniqueUpToIso hC hcol
      have hhom : eIso.hom = desc := by
        apply Cofork.IsColimit.hom_ext hC
        have h1 : (freydCokernelCofork S.f hT).π ≫ eIso.hom = S.g :=
          IsColimit.comp_coconePointUniqueUpToIso_hom hC hcol WalkingParallelPair.one
        exact h1.trans hdesc.symm
      rw [← hhom]
      infer_instance
    obtain ⟨r', hr'⟩ := diagMono_of_mono desc hdesc_mono
    have hval : diag desc = diag S.g := by
      have := congrArg diag hdesc
      dsimp only [freydCokernelCofork, Cofork.π_ofπ] at this
      rwa [ofCommSq_comp_diag, Category.id_comp] at this
    exact ⟨r', by rwa [hval] at hr'⟩
  · rintro ⟨hz, hm, he, hQ⟩
    refine ⟨hz, hm, he, fun X y hy => ?_⟩
    obtain ⟨Q, c, h, hT⟩ := distinguished_cocone_triangle (diag S.f)
    obtain ⟨r', hr'⟩ := hQ Q c h hT
    have hyc : y ≫ S.X₂.mor ≫ c = 0 := by
      rw [← hr', ← Category.assoc, hy, zero_comp]
    obtain ⟨x, hx⟩ := tri_coyoneda hT (y ≫ S.X₂.mor)
      (by simpa [Category.assoc] using hyc)
    exact ⟨x, hx⟩

private lemma shortExact_iff_canonical (S : ShortComplex (Freyd T)) :
    S.ShortExact ↔ CanonicalTriShortExact S := by
  constructor
  · intro hSE
    letI : HasKernels (Freyd T) := hasKernels_freyd
    letI : HasCokernels (Freyd T) := hasCokernels_freyd
    letI : HasFiniteProducts (Freyd T) := hasFiniteProducts_freyd
    letI : IsNormalMonoCategory (Freyd T) := isNormalMonoCategory_freyd
    letI : IsNormalEpiCategory (Freyd T) := isNormalEpiCategory_freyd
    letI : Abelian (Freyd T) := {}
    obtain ⟨Q, c, h, hT⟩ := distinguished_cocone_triangle (diag S.f)
    obtain ⟨u₁, hu₁⟩ := exists_left S.f
    obtain ⟨v₁, hv₁⟩ := exists_right S.f
    obtain ⟨w₁, hw₁⟩ := diagMono_of_mono S.f hSE.mono_f
    let F' : Freyd T := ⟨S.X₁.dom, S.X₂.cod, diag S.f⟩
    let e₁Hom : S.X₁ ⟶ F' := ofCommSq (𝟙 S.X₁.dom) v₁ (by simpa [F'] using hv₁.symm)
    let e₁Inv : F' ⟶ S.X₁ := ofCommSq (𝟙 S.X₁.dom) w₁ (by simpa [F'] using hw₁.symm)
    let e₁ : S.X₁ ≅ F' := ⟨e₁Hom, e₁Inv, by
      apply freyd_ext
      dsimp only [e₁Hom]
      rw [ofCommSq_comp_diag, diag_ofCommSq, Category.id_comp, hw₁, diag_id],
      by
      apply freyd_ext
      dsimp only [e₁Inv]
      rw [ofCommSq_comp_diag, diag_ofCommSq, Category.id_comp, hv₁, diag_id]⟩
    have hC := isColimitFreydCokernelCofork S.f hT
    have := hSE.epi_g
    have hcol : IsColimit (CokernelCofork.ofπ S.g S.zero) := hSE.gIsCokernel
    let e₃ : (⟨S.X₂.dom, Q, S.X₂.mor ≫ c⟩ : Freyd T) ≅ S.X₃ :=
      IsColimit.coconePointUniqueUpToIso hC hcol
    refine ⟨Q, c, h, hT, u₁, hu₁, e₁, e₃, ?_, ?_⟩
    · apply freyd_ext
      change diag S.f = diag (e₁Hom ≫ ofCommSq (F := F') (G := S.X₂) u₁ (𝟙 S.X₂.cod) _)
      dsimp only [e₁Hom]
      rw [ofCommSq_comp_diag, diag_ofCommSq, Category.id_comp, Category.comp_id]
    · have := IsColimit.comp_coconePointUniqueUpToIso_hom hC hcol WalkingParallelPair.one
      exact this.symm
  · rintro ⟨Q, c, h, hT, u₁, hu₁, e₁, e₃, hf, hg⟩
    let S' : ShortComplex (Freyd T) :=
      ShortComplex.mk
        (ofCommSq (F := ⟨S.X₁.dom, S.X₂.cod, diag S.f⟩) (G := S.X₂) u₁ (𝟙 S.X₂.cod)
          (hu₁.trans (Category.comp_id (diag S.f)).symm))
        (ofCommSq (F := S.X₂) (G := ⟨S.X₂.dom, Q, S.X₂.mor ≫ c⟩) (𝟙 S.X₂.dom) c
          (Category.id_comp (S.X₂.mor ≫ c)))
        (by
          apply freyd_ext
          rw [diag_comp_ofCommSq, diag_ofCommSq, Category.comp_id,
            tri_zero₁₂ hT, diag_zero])
    have hS' : S'.ShortExact := by
      rw [shortExact_iff_diag]
      refine ⟨S'.zero, ⟨𝟙 S.X₂.cod, by simp [S', diag_ofCommSq]⟩,
        ⟨𝟙 S.X₂.dom, by simp [S', diag_ofCommSq]⟩, fun X y hy => ?_⟩
      have hyc : (y ≫ S.X₂.mor) ≫ c = 0 := by simpa [S', diag_ofCommSq, Category.assoc] using hy
      obtain ⟨x, hx⟩ := tri_coyoneda hT (y ≫ S.X₂.mor) hyc
      exact ⟨x, by simpa [S', diag_ofCommSq] using hx⟩
    let iso : S' ≅ S :=
      ShortComplex.isoMk e₁.symm (Iso.refl S.X₂) e₃
        (by simp [S', hf]) (by simp [S', hg])
    exact ShortComplex.shortExact_of_iso iso hS'

private lemma extObj_mor_fst (A C : Freyd T) (v : C.dom ⟶ A.cod) :
    (extObj A C v).mor ≫ biprod.fst = biprod.fst ≫ A.mor + biprod.snd ≫ v := by
  apply biprod.hom_ext' <;> simp [extObj]

private lemma extObj_mor_snd (A C : Freyd T) (v : C.dom ⟶ A.cod) :
    (extObj A C v).mor ≫ biprod.snd = biprod.snd ≫ C.mor := by
  apply biprod.hom_ext' <;> simp [extObj]

private lemma extObj_inl_mor (A C : Freyd T) (v : C.dom ⟶ A.cod) :
    biprod.inl ≫ (extObj A C v).mor = A.mor ≫ biprod.inl := by
  simp [extObj]

private lemma extObj_inr_mor (A C : Freyd T) (v : C.dom ⟶ A.cod) :
    biprod.inr ≫ (extObj A C v).mor = biprod.lift v C.mor := by
  simp [extObj]

private lemma extSC_shortExact (A C : Freyd T) {K : T} {k : K ⟶ C.dom}
    {h : C.cod ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk k C.mor h ∈ distTriang T)
    (u : K ⟶ A.dom) (v : C.dom ⟶ A.cod) (hsq : k ≫ v = u ≫ A.mor) :
    (extSC A C v).ShortExact := by
  let emor : A.dom ⊞ C.dom ⟶ A.cod ⊞ C.cod := (extObj A C v).mor
  have h1 : biprod.inl ≫ emor = A.mor ≫ biprod.inl := extObj_inl_mor A C v
  have h2' : biprod.inr ≫ emor = biprod.lift v C.mor := extObj_inr_mor A C v
  have hsnd : emor ≫ biprod.snd = biprod.snd ≫ C.mor := extObj_mor_snd A C v
  rw [shortExact_iff_diag]
  refine ⟨(extSC A C v).zero, ?_, ?_, ?_⟩
  · refine ⟨biprod.fst, ?_⟩
    change (A.mor ≫ biprod.inl) ≫ biprod.fst = A.mor
    simp
  · refine ⟨biprod.inr, ?_⟩
    change biprod.inr ≫ emor ≫ biprod.snd = C.mor
    rw [hsnd, biprod.inr_snd_assoc]
  · intro X y hy
    change X ⟶ A.dom ⊞ C.dom at y
    have hy' : y ≫ emor ≫ biprod.snd = 0 := hy
    have h2 : (y ≫ biprod.snd) ≫ C.mor = 0 := by
      rwa [hsnd, ← Category.assoc] at hy'
    obtain ⟨z, hz⟩ := tri_coyoneda hT (y ≫ biprod.snd) h2
    refine ⟨y ≫ biprod.fst + z ≫ u, ?_⟩
    change (y ≫ biprod.fst + z ≫ u) ≫ A.mor ≫ biprod.inl = y ≫ emor
    have hsplit : y = (y ≫ biprod.fst) ≫ biprod.inl + (y ≫ biprod.snd) ≫ biprod.inr := by
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
    have hlift : biprod.lift v C.mor = v ≫ biprod.inl + C.mor ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp
    calc (y ≫ biprod.fst + z ≫ u) ≫ A.mor ≫ biprod.inl
        = (y ≫ biprod.fst) ≫ A.mor ≫ biprod.inl + z ≫ (u ≫ A.mor) ≫ biprod.inl := by
          rw [Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc]
      _ = (y ≫ biprod.fst) ≫ A.mor ≫ biprod.inl + z ≫ (k ≫ v) ≫ biprod.inl := by rw [← hsq]
      _ = (y ≫ biprod.fst) ≫ A.mor ≫ biprod.inl +
          (y ≫ biprod.snd) ≫ (v ≫ biprod.inl) := by
          rw [← Category.assoc z (k ≫ v), ← Category.assoc z k, hz, Category.assoc, Category.assoc]
      _ = (y ≫ biprod.fst) ≫ (biprod.inl ≫ emor) +
          (y ≫ biprod.snd) ≫ (biprod.inr ≫ emor) := by
          rw [h1, h2', hlift, Preadditive.comp_add,
            ← Category.assoc (y ≫ biprod.snd) C.mor, h2, zero_comp, add_zero]
      _ = y ≫ emor := by
          rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, ← hsplit]

private lemma extSC_split_iff (A C : Freyd T) {K : T} {k : K ⟶ C.dom}
    {h : C.cod ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk k C.mor h ∈ distTriang T)
    (u : K ⟶ A.dom) (v : C.dom ⟶ A.cod) (hsq : k ≫ v = u ≫ A.mor) :
    (∃ r : extObj A C v ⟶ A, extInl A C v ≫ r = 𝟙 A) ↔
      ∃ t : C.dom ⟶ A.dom, k ≫ t ≫ A.mor = k ≫ v := by
  let emor : A.dom ⊞ C.dom ⟶ A.cod ⊞ C.cod := (extObj A C v).mor
  have h1 : biprod.inl ≫ emor = A.mor ≫ biprod.inl := extObj_inl_mor A C v
  have h2' : biprod.inr ≫ emor = biprod.lift v C.mor := extObj_inr_mor A C v
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨ur, hur⟩ := exists_left r
    obtain ⟨vr, hvr⟩ := exists_right r
    change A.dom ⊞ C.dom ⟶ A.dom at ur
    change A.cod ⊞ C.cod ⟶ A.cod at vr
    have hur' : ur ≫ A.mor = diag r := hur
    have hvr' : emor ≫ vr = diag r := hvr
    have h1' : A.mor ≫ (biprod.inl ≫ vr) = A.mor := by
      have := congrArg diag hr
      rw [diag_comp_of_right (extInl A C v) r hvr, diag_id] at this
      change (A.mor ≫ biprod.inl) ≫ vr = A.mor at this
      exact (Category.assoc _ _ _).symm.trans this
    have hv : emor ≫ vr = ur ≫ A.mor := hvr'.trans hur'.symm
    have hinr : biprod.lift v C.mor ≫ vr = (biprod.inr ≫ ur) ≫ A.mor := by
      have := congrArg (biprod.inr ≫ ·) hv
      rw [← Category.assoc, h2'] at this
      exact this.trans (Category.assoc _ _ _).symm
    have hli : biprod.lift v C.mor = v ≫ biprod.inl + C.mor ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp
    rw [hli, Preadditive.add_comp, Category.assoc, Category.assoc] at hinr
    have := congrArg (k ≫ ·) hinr
    rw [Preadditive.comp_add, ← Category.assoc k C.mor, tri_zero₁₂ hT, zero_comp, add_zero,
      ← Category.assoc k v, hsq, Category.assoc u A.mor, h1', ← hsq] at this
    exact ⟨biprod.inr ≫ ur, by simpa [Category.assoc] using this.symm⟩
  · rintro ⟨t, ht⟩
    have hkv : k ≫ (v - t ≫ A.mor) = 0 := by
      rw [Preadditive.comp_sub, ht, sub_self]
    obtain ⟨q, hq⟩ := tri_yoneda hT (v - t ≫ A.mor) hkv
    have hcomm : biprod.desc (𝟙 A.dom) t ≫ A.mor =
        emor ≫ biprod.desc (𝟙 A.cod) (-q) := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc_assoc, Category.id_comp, ← Category.assoc, h1,
          Category.assoc, biprod.inl_desc, Category.comp_id]
      · rw [biprod.inr_desc_assoc, ← Category.assoc, h2', biprod.lift_desc, Category.comp_id,
          Preadditive.comp_neg, hq, sub_eq_add_neg]
        abel
    let ret : extObj A C v ⟶ A :=
      ofCommSq (F := ⟨A.dom ⊞ C.dom, A.cod ⊞ C.cod, emor⟩)
        (biprod.desc (𝟙 A.dom) t) (biprod.desc (𝟙 A.cod) (-q)) hcomm
    refine ⟨ret, ?_⟩
    apply freyd_ext
    have h1' : (biprod.inl : A.dom ⟶ A.dom ⊞ C.dom) ≫ emor = diag (extInl A C v) := h1
    rw [diag_comp_of_left (extInl A C v) ret h1', diag_id,
      show diag ret = biprod.desc (𝟙 A.dom) t ≫ A.mor from hcomm.symm]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ A.mor) (biprod.inl_desc (𝟙 A.dom) t)).trans (Category.id_comp A.mor))

private lemma extSC_classify (A C : Freyd T) {K : T} {k : K ⟶ C.dom}
    {h : C.cod ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk k C.mor h ∈ distTriang T)
    (S : ShortComplex (Freyd T)) (hSE : S.ShortExact)
    (e₁ : S.X₁ ≅ A) (e₃ : S.X₃ ≅ C) :
    ∃ (u : K ⟶ A.dom) (v : C.dom ⟶ A.cod) (_ : k ≫ v = u ≫ A.mor)
      (e : S ≅ extSC A C v),
      e.hom.τ₁ = e₁.hom ∧ e.hom.τ₃ = e₃.hom := by
  let f : A ⟶ S.X₂ := e₁.inv ≫ S.f
  let g : S.X₂ ⟶ C := S.g ≫ e₃.hom
  have hfg : f ≫ g = 0 := by simp [f, g]
  let S' : ShortComplex (Freyd T) := ShortComplex.mk f g hfg
  have hS' : S'.ShortExact :=
    ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk e₁ (Iso.refl S.X₂) e₃ (by simp [S', f]) (by simp [S', g])) hSE
  obtain ⟨_, ⟨w, hw⟩, ⟨s, hs⟩, hex⟩ := (shortExact_iff_diag S').mp hS'
  obtain ⟨uf, huf⟩ := exists_left f
  obtain ⟨vf, hvf⟩ := exists_right f
  obtain ⟨sg, hsg⟩ := exists_left g
  have hks0 : (k ≫ s) ≫ diag g = 0 := by
    rw [Category.assoc, hs, tri_zero₁₂ hT]
  obtain ⟨u, hu⟩ := hex K (k ≫ s) hks0
  change u ≫ diag f = (k ≫ s) ≫ S.X₂.mor at hu
  let v : C.dom ⟶ A.cod := s ≫ S.X₂.mor ≫ w
  have hsq : k ≫ v = u ≫ A.mor := by
    change k ≫ s ≫ S.X₂.mor ≫ w = u ≫ A.mor
    rw [← Category.assoc k s, ← Category.assoc (k ≫ s) S.X₂.mor, ← hu, Category.assoc, hw]
  let emor : A.dom ⊞ C.dom ⟶ A.cod ⊞ C.cod := (extObj A C v).mor
  have hfst : emor ≫ biprod.fst = biprod.fst ≫ A.mor + biprod.snd ≫ v := extObj_mor_fst A C v
  have hsnd : emor ≫ biprod.snd = biprod.snd ≫ C.mor := extObj_mor_snd A C v
  obtain ⟨L, l, hlh, hTL⟩ := distinguished_cocone_triangle₁ emor
  have hl1 : l ≫ biprod.fst ≫ A.mor + l ≫ biprod.snd ≫ v = 0 := by
    have := congrArg (· ≫ biprod.fst) (tri_zero₁₂ hTL)
    rw [Category.assoc, hfst, Preadditive.comp_add, zero_comp] at this
    exact this
  have hl2 : (l ≫ biprod.snd) ≫ C.mor = 0 := by
    have := congrArg (· ≫ biprod.snd) (tri_zero₁₂ hTL)
    rw [Category.assoc, hsnd, zero_comp, ← Category.assoc] at this
    exact this
  obtain ⟨z, hz⟩ := tri_coyoneda hT (l ≫ biprod.snd) hl2
  have hlA : (l ≫ biprod.fst + z ≫ u) ≫ A.mor = 0 := by
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, ← hsq, ← Category.assoc z k v, hz]
    simpa [Category.assoc] using hl1
  have hlB : l ≫ (biprod.desc uf s ≫ S.X₂.mor) = 0 := by
    have hsplit : l = (l ≫ biprod.fst) ≫ biprod.inl + (l ≫ biprod.snd) ≫ biprod.inr := by
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
    calc l ≫ biprod.desc uf s ≫ S.X₂.mor
        = (l ≫ biprod.fst) ≫ (uf ≫ S.X₂.mor) + (l ≫ biprod.snd) ≫ (s ≫ S.X₂.mor) := by
          conv_lhs => rw [hsplit]
          simp only [Preadditive.add_comp, Category.assoc, biprod.inl_desc_assoc,
            biprod.inr_desc_assoc]
      _ = (l ≫ biprod.fst) ≫ diag f + (z ≫ k) ≫ s ≫ S.X₂.mor := by rw [huf, hz]
      _ = (l ≫ biprod.fst) ≫ diag f + z ≫ (u ≫ diag f) := by
          congr 1; rw [hu]; simp only [Category.assoc]
      _ = (l ≫ biprod.fst + z ≫ u) ≫ (A.mor ≫ vf) := by
          rw [hvf, Preadditive.add_comp, Category.assoc, Category.assoc]
      _ = 0 := by rw [← Category.assoc, hlA, zero_comp]
  obtain ⟨vφ, hvφ⟩ := tri_yoneda hTL (biprod.desc uf s ≫ S.X₂.mor) hlB
  let φ : extObj A C v ⟶ S.X₂ :=
    ofCommSq (F := ⟨A.dom ⊞ C.dom, A.cod ⊞ C.cod, emor⟩) (biprod.desc uf s) vφ hvφ.symm
  have hφ_inl : extInl A C v ≫ φ = f := by
    apply freyd_ext
    have h1' : (biprod.inl : A.dom ⟶ A.dom ⊞ C.dom) ≫ emor = diag (extInl A C v) :=
      extObj_inl_mor A C v
    rw [diag_comp_of_left (extInl A C v) φ h1']
    change biprod.inl ≫ emor ≫ vφ = diag f
    rw [hvφ, biprod.inl_desc_assoc, huf]
  have hφ_g : φ ≫ g = extSnd A C v := by
    apply freyd_ext
    have hφ_l : biprod.desc uf s ≫ S.X₂.mor = diag φ := hvφ.symm
    rw [diag_comp_of_left φ g hφ_l]
    change biprod.desc uf s ≫ diag g = emor ≫ biprod.snd
    rw [hsnd]
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc, biprod.inl_snd_assoc, zero_comp]
      have hfg0 : uf ≫ diag g = 0 := by
        have := congrArg diag hfg
        rwa [diag_comp_of_left f g huf, diag_zero] at this
      exact hfg0
    · rw [biprod.inr_desc_assoc, biprod.inr_snd_assoc, hs]
  have hφ_mono : Mono φ := by
    apply mono_of_diagMono
    obtain ⟨L', l', hl'h, hTL'⟩ := distinguished_cocone_triangle₁ (diag φ)
    change L' ⟶ A.dom ⊞ C.dom at l'
    have hl'2 : (l' ≫ biprod.snd) ≫ C.mor = 0 := by
      have hzero : l' ≫ diag (φ ≫ g) = 0 := by
        obtain ⟨vg, hvg⟩ := exists_right g
        rw [diag_comp_of_right φ g hvg]
        have h10 : l' ≫ (diag φ : A.dom ⊞ C.dom ⟶ S.X₂.cod) = 0 := tri_zero₁₂ hTL'
        calc l' ≫ (diag φ : A.dom ⊞ C.dom ⟶ S.X₂.cod) ≫ vg
            = (l' ≫ (diag φ : A.dom ⊞ C.dom ⟶ S.X₂.cod)) ≫ vg := (Category.assoc _ _ _).symm
          _ = 0 ≫ vg := by rw [h10]
          _ = 0 := zero_comp
      rw [hφ_g] at hzero
      change l' ≫ emor ≫ biprod.snd = 0 at hzero
      rwa [hsnd, ← Category.assoc] at hzero
    obtain ⟨z', hz'⟩ := tri_coyoneda hT (l' ≫ biprod.snd) hl'2
    have hsum_f : (l' ≫ biprod.fst + z' ≫ u) ≫ diag f = 0 := by
      have h0 : l' ≫ biprod.desc uf s ≫ S.X₂.mor = 0 := by
        have h10 : l' ≫ diag φ = 0 := tri_zero₁₂ hTL'
        rwa [show diag φ = biprod.desc uf s ≫ S.X₂.mor from hvφ] at h10
      have hsplit : l' = (l' ≫ biprod.fst) ≫ biprod.inl + (l' ≫ biprod.snd) ≫ biprod.inr := by
        rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, biprod.total, Category.comp_id]
      calc (l' ≫ biprod.fst + z' ≫ u) ≫ diag f
          = (l' ≫ biprod.fst) ≫ (uf ≫ S.X₂.mor) + z' ≫ (u ≫ diag f) := by
            rw [Preadditive.add_comp, huf]
            exact congrArg₂ (· + ·) rfl (Category.assoc _ _ _)
        _ = (l' ≫ biprod.fst) ≫ (uf ≫ S.X₂.mor) + (z' ≫ k) ≫ s ≫ S.X₂.mor := by
            congr 1
            rw [hu]
            simp only [Category.assoc]
        _ = l' ≫ biprod.desc uf s ≫ S.X₂.mor := by
            rw [hz']
            conv_rhs => rw [hsplit]
            simp only [Preadditive.add_comp, Category.assoc, biprod.inl_desc_assoc,
              biprod.inr_desc_assoc]
        _ = 0 := h0
    have hsum_A : (l' ≫ biprod.fst + z' ≫ u) ≫ A.mor = 0 := by
      rw [← hw, ← Category.assoc, hsum_f, zero_comp]
    have hl'E : l' ≫ emor = 0 := by
      apply biprod.hom_ext
      · rw [Category.assoc, hfst, Preadditive.comp_add, ← Category.assoc l' biprod.snd v,
          ← hz', Category.assoc z' k v, hsq]
        simpa [Preadditive.add_comp, Category.assoc] using hsum_A
      · rw [Category.assoc, hsnd, ← Category.assoc, hl'2, zero_comp]
    obtain ⟨wφ, hwφ⟩ := tri_yoneda hTL' emor hl'E
    exact ⟨wφ, hwφ⟩
  have hφ_epi : Epi φ := by
    apply epi_of_diagEpi
    have hker : (𝟙 S.X₂.dom - sg ≫ s) ≫ diag g = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, hsg, sub_self]
    obtain ⟨a, ha⟩ := hex S.X₂.dom (𝟙 S.X₂.dom - sg ≫ s) hker
    refine ⟨(biprod.lift a sg : S.X₂.dom ⟶ (extObj A C v).dom), ?_⟩
    have hd : diag φ = biprod.desc uf s ≫ S.X₂.mor := hvφ
    rw [hd]
    change biprod.lift a sg ≫ biprod.desc uf s ≫ S.X₂.mor = S.X₂.mor
    rw [← Category.assoc, biprod.lift_desc]
    calc (a ≫ uf + sg ≫ s) ≫ S.X₂.mor
        = a ≫ (uf ≫ S.X₂.mor) + sg ≫ s ≫ S.X₂.mor := by
          simp [Preadditive.add_comp, Category.assoc]
      _ = a ≫ diag f + sg ≫ s ≫ S.X₂.mor := by rw [huf]
      _ = (𝟙 S.X₂.dom - sg ≫ s) ≫ S.X₂.mor + sg ≫ s ≫ S.X₂.mor := by rw [ha]
      _ = S.X₂.mor := by
          rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, sub_add_cancel]
  have hφ_iso : IsIso φ := isIso_of_diagIso φ ⟨diagMono_of_mono φ hφ_mono, diagEpi_of_epi φ hφ_epi⟩
  let eIso : extSC A C v ≅ S :=
    ShortComplex.isoMk e₁.symm (@asIso _ _ _ _ φ hφ_iso) e₃.symm
      (by change e₁.inv ≫ S.f = extInl A C v ≫ φ; exact hφ_inl.symm)
      (by change φ ≫ S.g = extSnd A C v ≫ e₃.inv
          rw [← hφ_g]; dsimp only [g]
          rw [Category.assoc φ, Category.assoc S.g, Iso.hom_inv_id, Category.comp_id])
  exact ⟨u, v, hsq, eIso.symm, rfl, rfl⟩

section UniversalProperty

variable {B : Type uB} [Category.{vB} B] [Abelian B] (H : T ⥤ B) [H.Additive] [H.IsHomological]

private lemma freydExtMap_exists {F G : Freyd T} (f : F ⟶ G) :
    ∃! m : Limits.image (H.map F.mor) ⟶ Limits.image (H.map G.mor),
      factorThruImage (H.map F.mor) ≫ m ≫ image.ι (H.map G.mor) = H.map (diag f) := by
  obtain ⟨u, hu⟩ := exists_left f
  obtain ⟨v, hv⟩ := exists_right f
  have hsq : factorThruImage (H.map F.mor) ≫ (image.ι (H.map F.mor) ≫ H.map v) =
      (H.map u ≫ factorThruImage (H.map G.mor)) ≫ image.ι (H.map G.mor) := by
    rw [← Category.assoc, image.fac, Category.assoc, image.fac, ← H.map_comp, ← H.map_comp, hv, hu]
  have : Epi (factorThruImage (H.map F.mor)) := inferInstance
  have : Mono (image.ι (H.map G.mor)) := inferInstance
  let cs : CommSq (H.map u ≫ factorThruImage (H.map G.mor))
      (factorThruImage (H.map F.mor)) (image.ι (H.map G.mor))
      (image.ι (H.map F.mor) ≫ H.map v) := ⟨hsq.symm⟩
  refine ⟨cs.lift, ?_, ?_⟩
  · dsimp only
    rw [cs.fac_right, ← Category.assoc, image.fac, ← H.map_comp, hv]
  · intro m hm
    apply (cancel_epi (factorThruImage (H.map F.mor))).mp
    apply (cancel_mono (image.ι (H.map G.mor))).mp
    calc (factorThruImage (H.map F.mor) ≫ m) ≫ image.ι (H.map G.mor)
        = factorThruImage (H.map F.mor) ≫ m ≫ image.ι (H.map G.mor) := Category.assoc _ _ _
      _ = H.map (diag f) := hm
      _ = H.map (F.mor ≫ v) := by rw [hv]
      _ = H.map F.mor ≫ H.map v := H.map_comp _ _
      _ = (factorThruImage (H.map F.mor) ≫ image.ι (H.map F.mor)) ≫ H.map v := by rw [image.fac]
      _ = factorThruImage (H.map F.mor) ≫ (image.ι (H.map F.mor) ≫ H.map v) := Category.assoc _ _ _
      _ = factorThruImage (H.map F.mor) ≫ cs.lift ≫ image.ι (H.map G.mor) := by rw [cs.fac_right]
      _ = (factorThruImage (H.map F.mor) ≫ cs.lift) ≫ image.ι (H.map G.mor) :=
          (Category.assoc _ _ _).symm

private noncomputable def freydExtMap {F G : Freyd T} (f : F ⟶ G) :
    Limits.image (H.map F.mor) ⟶ Limits.image (H.map G.mor) :=
  (freydExtMap_exists H f).choose

private lemma freydExtMap_spec {F G : Freyd T} (f : F ⟶ G) :
    factorThruImage (H.map F.mor) ≫ freydExtMap H f ≫ image.ι (H.map G.mor) = H.map (diag f) :=
  (freydExtMap_exists H f).choose_spec.1

private lemma freydExtMap_uniq {F G : Freyd T} (f : F ⟶ G)
    (m : Limits.image (H.map F.mor) ⟶ Limits.image (H.map G.mor))
    (hm : factorThruImage (H.map F.mor) ≫ m ≫ image.ι (H.map G.mor) = H.map (diag f)) :
    m = freydExtMap H f :=
  (freydExtMap_exists H f).choose_spec.2 m hm

private noncomputable def freydExtFunctor : Freyd T ⥤ B where
  obj F := Limits.image (H.map F.mor)
  map f := freydExtMap H f
  map_id F :=
    (freydExtMap_uniq H (𝟙 F) (𝟙 _) (by simp [diag_id])).symm
  map_comp {F G K} f g :=
    (freydExtMap_uniq H (f ≫ g) (freydExtMap H f ≫ freydExtMap H g) (by
      obtain ⟨u, hu⟩ := exists_left f
      obtain ⟨v, hv⟩ := exists_right g
      have hleft : factorThruImage (H.map F.mor) ≫ freydExtMap H f =
          H.map u ≫ factorThruImage (H.map G.mor) := by
        apply (cancel_mono (image.ι (H.map G.mor))).mp
        rw [Category.assoc, freydExtMap_spec H f, Category.assoc, image.fac, ← H.map_comp, hu]
      calc factorThruImage (H.map F.mor) ≫ (freydExtMap H f ≫ freydExtMap H g) ≫
              image.ι (H.map K.mor)
          = (factorThruImage (H.map F.mor) ≫ freydExtMap H f) ≫
              freydExtMap H g ≫ image.ι (H.map K.mor) := by simp [Category.assoc]
        _ = H.map u ≫ (factorThruImage (H.map G.mor) ≫
              freydExtMap H g ≫ image.ι (H.map K.mor)) := by rw [hleft, Category.assoc]
        _ = H.map u ≫ H.map (diag g) := by rw [freydExtMap_spec H g]
        _ = H.map (diag (f ≫ g)) := by rw [← H.map_comp, diag_comp_of_left f g hu])).symm

private lemma freydExtFunctor_additive : (freydExtFunctor H).Additive where
  map_add {F G} f g :=
    (freydExtMap_uniq H (f + g) (freydExtMap H f + freydExtMap H g) (by
      rw [Preadditive.add_comp, Preadditive.comp_add, freydExtMap_spec H f, freydExtMap_spec H g,
        ← H.map_add, diag_add])).symm

private lemma freydExtFunctor_map_mono {F G : Freyd T} (f : F ⟶ G) (hf : Mono f) :
    Mono ((freydExtFunctor H).map f) := by
  obtain ⟨w, hw⟩ := diagMono_of_mono f hf
  obtain ⟨v, hv⟩ := exists_right f
  have hright : freydExtMap H f ≫ image.ι (H.map G.mor) =
      image.ι (H.map F.mor) ≫ H.map v := by
    apply (cancel_epi (factorThruImage (H.map F.mor))).mp
    rw [freydExtMap_spec H f, ← Category.assoc, image.fac, ← H.map_comp, hv]
  have hret : image.ι (H.map F.mor) ≫ H.map v ≫ H.map w = image.ι (H.map F.mor) := by
    apply (cancel_epi (factorThruImage (H.map F.mor))).mp
    rw [← Category.assoc, image.fac, ← Category.assoc, ← H.map_comp, hv, ← H.map_comp, hw]
  constructor
  intro Z a b hab
  change Z ⟶ Limits.image (H.map F.mor) at a b
  change a ≫ freydExtMap H f = b ≫ freydExtMap H f at hab
  apply (cancel_mono (image.ι (H.map F.mor))).mp
  calc a ≫ image.ι (H.map F.mor)
      = a ≫ image.ι (H.map F.mor) ≫ H.map v ≫ H.map w := by rw [hret]
    _ = a ≫ (freydExtMap H f ≫ image.ι (H.map G.mor)) ≫ H.map w := by
        rw [← Category.assoc (image.ι _), ← hright, Category.assoc]
    _ = (a ≫ freydExtMap H f) ≫ image.ι (H.map G.mor) ≫ H.map w := by simp [Category.assoc]
    _ = (b ≫ freydExtMap H f) ≫ image.ι (H.map G.mor) ≫ H.map w := by rw [hab]
    _ = b ≫ (freydExtMap H f ≫ image.ι (H.map G.mor)) ≫ H.map w := by simp [Category.assoc]
    _ = b ≫ image.ι (H.map F.mor) ≫ H.map v ≫ H.map w := by
        rw [hright, Category.assoc]
    _ = b ≫ image.ι (H.map F.mor) := by rw [hret]

private lemma freydExtFunctor_map_epi {F G : Freyd T} (f : F ⟶ G) (hf : Epi f) :
    Epi ((freydExtFunctor H).map f) := by
  obtain ⟨s, hs⟩ := diagEpi_of_epi f hf
  obtain ⟨u, hu⟩ := exists_left f
  have hleft : factorThruImage (H.map F.mor) ≫ freydExtMap H f =
      H.map u ≫ factorThruImage (H.map G.mor) := by
    apply (cancel_mono (image.ι (H.map G.mor))).mp
    rw [Category.assoc, freydExtMap_spec H f, Category.assoc, image.fac, ← H.map_comp, hu]
  have hsec : (H.map s ≫ factorThruImage (H.map F.mor)) ≫ (freydExtFunctor H).map f =
      factorThruImage (H.map G.mor) := by
    apply (cancel_mono (image.ι (H.map G.mor))).mp
    change ((H.map s ≫ factorThruImage (H.map F.mor)) ≫ freydExtMap H f) ≫
        image.ι (H.map G.mor) = factorThruImage (H.map G.mor) ≫ image.ι (H.map G.mor)
    rw [Category.assoc, Category.assoc, freydExtMap_spec H f, ← H.map_comp, hs, image.fac]
  have hE : Epi (factorThruImage (H.map G.mor)) :=
    (inferInstance : StrongEpi (factorThruImage (H.map G.mor))).epi
  exact @epi_of_epi_fac B _ _ _ _ _ _ _ hE hsec

private lemma freydExtFunctor_map_shortExact (S : ShortComplex (Freyd T)) (hSE : S.ShortExact) :
    letI := freydExtFunctor_additive H
    (S.map (freydExtFunctor H)).ShortExact := by
  letI := freydExtFunctor_additive H
  refine { exact := ?_,
           mono_f := freydExtFunctor_map_mono H S.f hSE.mono_f,
           epi_g := freydExtFunctor_map_epi H S.g hSE.epi_g }
  rw [ShortComplex.exact_iff_epi_kernel_lift]
  obtain ⟨K, k, h, hT⟩ := distinguished_cocone_triangle₁ (diag S.g)
  obtain ⟨_, _, _, hK⟩ := (shortExact_iff_triKernel S).mp hSE
  obtain ⟨r, hr⟩ := hK K k h hT
  have hH_exact : ((shortComplexOfDistTriangle _ hT).map H).Exact :=
    H.map_distinguished_exact _ hT
  let fG := (freydExtFunctor H).map S.f
  let gG := (freydExtFunctor H).map S.g
  let pG : H.obj S.X₂.dom ⟶ (freydExtFunctor H).obj S.X₂ := factorThruImage (H.map S.X₂.mor)
  haveI : Epi pG := (inferInstance : StrongEpi (factorThruImage (H.map S.X₂.mor))).epi
  let P := pullback pG (kernel.ι gG)
  haveI : Epi (pullback.snd pG (kernel.ι gG)) := inferInstance
  have hp1_zero : pullback.fst pG (kernel.ι gG) ≫ H.map (diag S.g) = 0 := by
    rw [← freydExtMap_spec H S.g, ← Category.assoc]
    change (pullback.fst pG (kernel.ι gG) ≫ pG) ≫ gG ≫ image.ι (H.map S.X₃.mor) = 0
    rw [pullback.condition, Category.assoc]
    have hgi : kernel.ι gG ≫ gG ≫ image.ι (H.map S.X₃.mor) = 0 := by
      let gi : (freydExtFunctor H).obj S.X₃ ⟶ H.obj S.X₃.cod := image.ι (H.map S.X₃.mor)
      change kernel.ι gG ≫ gG ≫ gi = 0
      rw [← Category.assoc, kernel.condition, zero_comp]
    rw [hgi, comp_zero]
  let kliftP : P ⟶ kernel (H.map (diag S.g)) :=
    kernel.lift (H.map (diag S.g)) (pullback.fst pG (kernel.ι gG)) hp1_zero
  have hkg : H.map k ≫ H.map (diag S.g) = 0 := by
    rw [← H.map_comp, tri_zero₁₂ hT, H.map_zero]
  let kliftK : H.obj K ⟶ kernel (H.map (diag S.g)) :=
    kernel.lift (H.map (diag S.g)) (H.map k) hkg
  haveI : Epi kliftK := (ShortComplex.exact_iff_epi_kernel_lift _).mp hH_exact
  let pF : H.obj S.X₁.dom ⟶ (freydExtFunctor H).obj S.X₁ := factorThruImage (H.map S.X₁.mor)
  let iG : (freydExtFunctor H).obj S.X₂ ⟶ H.obj S.X₂.cod := image.ι (H.map S.X₂.mor)
  haveI : Epi (pullback.fst kliftP kliftK) := inferInstance
  have hRk : pullback.snd kliftP kliftK ≫ H.map k =
      pullback.fst kliftP kliftK ≫ pullback.fst pG (kernel.ι gG) := by
    have h1 := congrArg (· ≫ kernel.ι (H.map (diag S.g)))
      (pullback.condition (f := kliftP) (g := kliftK))
    rw [Category.assoc, Category.assoc] at h1
    change pullback.fst kliftP kliftK ≫ kliftP ≫ kernel.ι (H.map (diag S.g)) =
      pullback.snd kliftP kliftK ≫ kliftK ≫ kernel.ι (H.map (diag S.g)) at h1
    rw [kernel.lift_ι, kernel.lift_ι] at h1
    exact h1.symm
  haveI : Mono iG := inferInstanceAs (Mono (image.ι (H.map S.X₂.mor)))
  have hfac : H.map k ≫ pG = H.map r ≫ pF ≫ fG := by
    apply (cancel_mono iG).mp
    calc (H.map k ≫ pG) ≫ iG
        = H.map k ≫ pG ≫ iG := Category.assoc _ _ _
      _ = H.map k ≫ H.map S.X₂.mor := congrArg (H.map k ≫ ·) (image.fac (H.map S.X₂.mor))
      _ = H.map (k ≫ S.X₂.mor) := (H.map_comp _ _).symm
      _ = H.map (r ≫ diag S.f) := by rw [hr]
      _ = H.map r ≫ H.map (diag S.f) := H.map_comp _ _
      _ = H.map r ≫ pF ≫ fG ≫ iG := congrArg (H.map r ≫ ·) (freydExtMap_spec H S.f).symm
      _ = (H.map r ≫ pF ≫ fG) ≫ iG := by simp only [Category.assoc]
  have hcomp :
      (pullback.snd kliftP kliftK ≫ H.map r ≫ pF) ≫
      kernel.lift gG fG ((S.map (freydExtFunctor H)).zero) =
      pullback.fst kliftP kliftK ≫ pullback.snd pG (kernel.ι gG) := by
    apply (cancel_mono (kernel.ι gG)).mp
    calc ((pullback.snd kliftP kliftK ≫ H.map r ≫ pF) ≫
            kernel.lift gG fG ((S.map (freydExtFunctor H)).zero)) ≫ kernel.ι gG
        = (pullback.snd kliftP kliftK ≫ H.map r ≫ pF) ≫
            kernel.lift gG fG ((S.map (freydExtFunctor H)).zero) ≫ kernel.ι gG :=
          Category.assoc _ _ _
      _ = (pullback.snd kliftP kliftK ≫ H.map r ≫ pF) ≫ fG := by
          rw [kernel.lift_ι gG fG ((S.map (freydExtFunctor H)).zero)]
      _ = pullback.snd kliftP kliftK ≫ H.map r ≫ pF ≫ fG := by simp only [Category.assoc]
      _ = pullback.snd kliftP kliftK ≫ H.map k ≫ pG := by rw [← hfac]
      _ = (pullback.snd kliftP kliftK ≫ H.map k) ≫ pG := (Category.assoc _ _ _).symm
      _ = (pullback.fst kliftP kliftK ≫ pullback.fst pG (kernel.ι gG)) ≫ pG := by rw [hRk]
      _ = pullback.fst kliftP kliftK ≫ pullback.fst pG (kernel.ι gG) ≫ pG :=
          Category.assoc _ _ _
      _ = pullback.fst kliftP kliftK ≫ pullback.snd pG (kernel.ι gG) ≫ kernel.ι gG := by
          rw [pullback.condition]
      _ = (pullback.fst kliftP kliftK ≫ pullback.snd pG (kernel.ι gG)) ≫ kernel.ι gG :=
          (Category.assoc _ _ _).symm
  have hEpi : Epi (pullback.fst kliftP kliftK ≫ pullback.snd pG (kernel.ι gG)) := epi_comp _ _
  exact @epi_of_epi_fac B _ _ _ _ _ _ _ hEpi hcomp

private lemma freydExtFunctor_preservesFiniteLimits :
    letI := freydExtFunctor_additive H
    PreservesFiniteLimits (freydExtFunctor H) := by
  letI := freydExtFunctor_additive H
  letI : HasKernels (Freyd T) := hasKernels_freyd
  letI : HasCokernels (Freyd T) := hasCokernels_freyd
  letI : HasFiniteProducts (Freyd T) := hasFiniteProducts_freyd
  letI : IsNormalMonoCategory (Freyd T) := isNormalMonoCategory_freyd
  letI : IsNormalEpiCategory (Freyd T) := isNormalEpiCategory_freyd
  letI : Abelian (Freyd T) := {}
  haveI : ∀ {X Y : Freyd T} (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) (freydExtFunctor H) := by
    intro X Y f
    let p : X ⟶ Abelian.image f := Abelian.factorThruImage f
    let i : Abelian.image f ⟶ Y := kernel.ι (cokernel.π f)
    have hfac : p ≫ i = f := by simp [p, i]
    have hp0 : kernel.ι f ≫ p = 0 := by
      apply (cancel_mono i).mp; simp [hfac]
    have hSE : (ShortComplex.mk (kernel.ι f) p hp0).ShortExact := by
      refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
      have hc : IsLimit (KernelFork.ofι (kernel.ι f) hp0) :=
        KernelFork.IsLimit.ofι _ _
          (fun g hg => kernel.lift f g (by rw [← hfac, ← Category.assoc, hg, zero_comp]))
          (fun g hg => kernel.lift_ι f g _)
          (fun g hg m hm => by apply (cancel_mono (kernel.ι f)).mp; simpa using hm)
      exact ShortComplex.exact_of_f_is_kernel _ hc
    have hG := freydExtFunctor_map_shortExact H _ hSE
    haveI : Mono ((freydExtFunctor H).map i) := freydExtFunctor_map_mono H i inferInstance
    have hG_ker : IsLimit (KernelFork.ofι ((freydExtFunctor H).map (kernel.ι f))
        (by rw [← (freydExtFunctor H).map_comp, kernel.condition,
                (freydExtFunctor H).map_zero])) :=
      KernelFork.IsLimit.ofι _ _
        (fun {W} a ha =>
          have hap : a ≫ (freydExtFunctor H).map p = 0 :=
            (cancel_mono ((freydExtFunctor H).map i)).mp (by
              change (a ≫ (freydExtFunctor H).map p) ≫ (freydExtFunctor H).map i =
                0 ≫ (freydExtFunctor H).map i
              rw [Category.assoc, ← (freydExtFunctor H).map_comp, hfac, ha, zero_comp])
          (KernelFork.IsLimit.lift' hG.fIsKernel a hap).1)
        (fun {W} a ha =>
          (KernelFork.IsLimit.lift' hG.fIsKernel a
            ((cancel_mono ((freydExtFunctor H).map i)).mp (by
              change (a ≫ (freydExtFunctor H).map p) ≫ (freydExtFunctor H).map i =
                0 ≫ (freydExtFunctor H).map i
              rw [Category.assoc, ← (freydExtFunctor H).map_comp, hfac, ha, zero_comp]))).2)
        (fun {W} a ha m hm => by
          haveI : Mono ((freydExtFunctor H).map (kernel.ι f)) := hG.mono_f
          apply (cancel_mono ((freydExtFunctor H).map (kernel.ι f))).mp
          have h2 := (KernelFork.IsLimit.lift' hG.fIsKernel a
            ((cancel_mono ((freydExtFunctor H).map i)).mp (by
              change (a ≫ (freydExtFunctor H).map p) ≫ (freydExtFunctor H).map i =
                0 ≫ (freydExtFunctor H).map i
              rw [Category.assoc, ← (freydExtFunctor H).map_comp, hfac, ha, zero_comp]))).2
          exact hm.trans h2.symm)
    exact preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
      ((KernelFork.isLimitMapConeEquiv
        (KernelFork.ofι (kernel.ι f) (kernel.condition f)) (freydExtFunctor H)).symm hG_ker)
  exact Functor.preservesFiniteLimits_of_preservesKernels (freydExtFunctor H)

private lemma freydExtFunctor_preservesFiniteColimits :
    letI := freydExtFunctor_additive H
    PreservesFiniteColimits (freydExtFunctor H) := by
  letI := freydExtFunctor_additive H
  letI : HasKernels (Freyd T) := hasKernels_freyd
  letI : HasCokernels (Freyd T) := hasCokernels_freyd
  letI : HasFiniteProducts (Freyd T) := hasFiniteProducts_freyd
  letI : IsNormalMonoCategory (Freyd T) := isNormalMonoCategory_freyd
  letI : IsNormalEpiCategory (Freyd T) := isNormalEpiCategory_freyd
  letI : Abelian (Freyd T) := {}
  haveI : ∀ {X Y : Freyd T} (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) (freydExtFunctor H) := by
    intro X Y f
    let p : X ⟶ Abelian.coimage f := cokernel.π (kernel.ι f)
    let i : Abelian.coimage f ⟶ Y := Abelian.factorThruCoimage f
    have hfac : p ≫ i = f := by simp [p, i]
    have hi0 : i ≫ cokernel.π f = 0 := by
      apply (cancel_epi p).mp
      rw [← Category.assoc, hfac, cokernel.condition, comp_zero]
    have hSE : (ShortComplex.mk i (cokernel.π f) hi0).ShortExact := by
      refine { exact := ?_, mono_f := inferInstance, epi_g := inferInstance }
      have hc : IsColimit (CokernelCofork.ofπ (cokernel.π f) hi0) :=
        CokernelCofork.IsColimit.ofπ _ _
          (fun g hg => cokernel.desc f g (by rw [← hfac, Category.assoc, hg, comp_zero]))
          (fun g hg => cokernel.π_desc f g _)
          (fun g hg m hm => by apply (cancel_epi (cokernel.π f)).mp; simpa using hm)
      exact ShortComplex.exact_of_g_is_cokernel _ hc
    have hG := freydExtFunctor_map_shortExact H _ hSE
    haveI : Epi ((freydExtFunctor H).map p) := freydExtFunctor_map_epi H p inferInstance
    have hG_coker : IsColimit (CokernelCofork.ofπ ((freydExtFunctor H).map (cokernel.π f))
        (by rw [← (freydExtFunctor H).map_comp, cokernel.condition,
                (freydExtFunctor H).map_zero])) :=
      CokernelCofork.IsColimit.ofπ _ _
        (fun {W} a ha =>
          have hai : (freydExtFunctor H).map i ≫ a = 0 :=
            (cancel_epi ((freydExtFunctor H).map p)).mp (by
              change (freydExtFunctor H).map p ≫ (freydExtFunctor H).map i ≫ a =
                (freydExtFunctor H).map p ≫ 0
              rw [← Category.assoc, ← (freydExtFunctor H).map_comp, hfac, ha, comp_zero])
          (CokernelCofork.IsColimit.desc' hG.gIsCokernel a hai).1)
        (fun {W} a ha =>
          (CokernelCofork.IsColimit.desc' hG.gIsCokernel a
            ((cancel_epi ((freydExtFunctor H).map p)).mp (by
              change (freydExtFunctor H).map p ≫ (freydExtFunctor H).map i ≫ a =
                (freydExtFunctor H).map p ≫ 0
              rw [← Category.assoc, ← (freydExtFunctor H).map_comp, hfac, ha, comp_zero]))).2)
        (fun {W} a ha m hm => by
          haveI : Epi ((freydExtFunctor H).map (cokernel.π f)) := hG.epi_g
          apply (cancel_epi ((freydExtFunctor H).map (cokernel.π f))).mp
          have h2 := (CokernelCofork.IsColimit.desc' hG.gIsCokernel a
            ((cancel_epi ((freydExtFunctor H).map p)).mp (by
              change (freydExtFunctor H).map p ≫ (freydExtFunctor H).map i ≫ a =
                (freydExtFunctor H).map p ≫ 0
              rw [← Category.assoc, ← (freydExtFunctor H).map_comp, hfac, ha, comp_zero]))).2
          exact hm.trans h2.symm)
    exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
      ((CokernelCofork.isColimitMapCoconeEquiv
        (CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)) (freydExtFunctor H)).symm
        hG_coker)
  exact Functor.preservesFiniteColimits_of_preservesCokernels (freydExtFunctor H)

private lemma universal_property :
    ∃ (G : Freyd T ⥤ B) (_ : G.Additive)
      (_ : PreservesFiniteLimits G) (_ : PreservesFiniteColimits G)
      (e₀ : emb T ⋙ G ≅ H),
      ∀ (G' : Freyd T ⥤ B) [G'.Additive]
        [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
        (e : emb T ⋙ G' ≅ H),
        ∃! η : G' ≅ G,
          ∀ X : T, η.hom.app ((emb T).obj X) ≫ e₀.hom.app X = e.hom.app X := by
  let G := freydExtFunctor H
  letI := freydExtFunctor_additive H
  haveI hFL := freydExtFunctor_preservesFiniteLimits H
  haveI hFC := freydExtFunctor_preservesFiniteColimits H
  have hIsoObj : ∀ X : T, IsIso (image.ι (H.map (𝟙 X))) := by
    intro X
    have hfac : factorThruImage (H.map (𝟙 X)) ≫ image.ι (H.map (𝟙 X)) = 𝟙 (H.obj X) := by
      simp
    refine ⟨factorThruImage (H.map (𝟙 X)), ?_, hfac⟩
    apply (cancel_mono (image.ι (H.map (𝟙 X)))).mp
    rw [Category.assoc, hfac, Category.comp_id, Category.id_comp]
  let e₀ : emb T ⋙ G ≅ H :=
    NatIso.ofComponents
      (fun X => @asIso _ _ _ _
        (show G.obj ((emb T).obj X) ⟶ H.obj X from image.ι (H.map (𝟙 X))) (hIsoObj X))
      (fun {X Y} f => by
        apply (cancel_epi (factorThruImage (H.map (𝟙 X)))).mp
        dsimp only [Functor.comp_obj, Functor.comp_map, G, freydExtFunctor, asIso_hom]
        have h1 : factorThruImage (H.map (𝟙 X)) ≫ freydExtMap H ((emb T).map f) ≫
            image.ι (H.map (𝟙 Y)) = H.map f := freydExtMap_spec H ((emb T).map f)
        have h2 : factorThruImage (H.map (𝟙 X)) ≫ image.ι (H.map (𝟙 X)) ≫ H.map f = H.map f := by
          rw [← Category.assoc, image.fac, H.map_id, Category.id_comp]
        exact h1.trans h2.symm)
  refine ⟨G, inferInstance, hFL, hFC, e₀, ?_⟩
  intro G' _ _ _ e
  let pOf (F : Freyd T) : (emb T).obj F.dom ⟶ F :=
    ofCommSq (F := ⟨F.dom, F.dom, 𝟙 F.dom⟩) (𝟙 F.dom) F.mor (by simp)
  let iOf (F : Freyd T) : F ⟶ (emb T).obj F.cod :=
    ofCommSq (G := ⟨F.cod, F.cod, 𝟙 F.cod⟩) F.mor (𝟙 F.cod) (by simp)
  have hpEpi (F : Freyd T) : Epi (pOf F) := epi_of_diagEpi _ ⟨𝟙 F.dom, by
    change 𝟙 F.dom ≫ (𝟙 F.dom ≫ F.mor) = F.mor; rw [Category.id_comp, Category.id_comp]⟩
  have hiMono (F : Freyd T) : Mono (iOf F) := mono_of_diagMono _ ⟨𝟙 F.cod, by
    change (F.mor ≫ 𝟙 F.cod) ≫ 𝟙 F.cod = F.mor; rw [Category.comp_id, Category.comp_id]⟩
  have hpi (F : Freyd T) : pOf F ≫ iOf F = (emb T).map F.mor := by
    apply freyd_ext
    have hpl : (𝟙 F.dom : F.dom ⟶ F.dom) ≫ F.mor = diag (pOf F) := rfl
    rw [diag_comp_of_left (pOf F) (iOf F) hpl]
    change 𝟙 F.dom ≫ F.mor ≫ 𝟙 F.cod = F.mor
    simp
  have hgpEpi (F : Freyd T) : Epi (G'.map (pOf F)) := by
    haveI := hpEpi F; infer_instance
  have hgiMono (F : Freyd T) : Mono (G'.map (iOf F)) := by
    haveI := hiMono F; infer_instance
  have hfac_eq (F : Freyd T) :
      G'.map (pOf F) ≫ (G'.map (iOf F) ≫ e.hom.app F.cod) =
      (e.hom.app F.dom ≫ factorThruImage (H.map F.mor)) ≫ image.ι (H.map F.mor) := by
    rw [← Category.assoc, ← G'.map_comp, hpi F, Category.assoc, image.fac]
    exact e.hom.naturality F.mor
  have hLift (F : Freyd T) :
      ∃ m : G'.obj F ⟶ Limits.image (H.map F.mor),
        G'.map (pOf F) ≫ m = e.hom.app F.dom ≫ factorThruImage (H.map F.mor) ∧
        m ≫ image.ι (H.map F.mor) = G'.map (iOf F) ≫ e.hom.app F.cod := by
    haveI := hgpEpi F
    haveI : StrongEpi (G'.map (pOf F)) := strongEpi_of_epi _
    let cs : CommSq (e.hom.app F.dom ≫ factorThruImage (H.map F.mor))
        (G'.map (pOf F)) (image.ι (H.map F.mor))
        (G'.map (iOf F) ≫ e.hom.app F.cod) := ⟨(hfac_eq F).symm⟩
    exact ⟨cs.lift, cs.fac_left, cs.fac_right⟩
  have hInvLift (F : Freyd T) :
      ∃ m : Limits.image (H.map F.mor) ⟶ G'.obj F,
        factorThruImage (H.map F.mor) ≫ m = e.inv.app F.dom ≫ G'.map (pOf F) ∧
        m ≫ G'.map (iOf F) = image.ι (H.map F.mor) ≫ e.inv.app F.cod := by
    haveI := hgiMono F
    have hsq : (e.inv.app F.dom ≫ G'.map (pOf F)) ≫ G'.map (iOf F) =
        factorThruImage (H.map F.mor) ≫ (image.ι (H.map F.mor) ≫ e.inv.app F.cod) := by
      rw [Category.assoc, ← G'.map_comp, hpi F, ← Category.assoc, image.fac]
      exact (e.inv.naturality F.mor).symm
    let cs : CommSq (e.inv.app F.dom ≫ G'.map (pOf F))
        (factorThruImage (H.map F.mor)) (G'.map (iOf F))
        (image.ι (H.map F.mor) ≫ e.inv.app F.cod) := ⟨hsq⟩
    exact ⟨cs.lift, cs.fac_left, cs.fac_right⟩
  let ηHom (F : Freyd T) : G'.obj F ⟶ Limits.image (H.map F.mor) := (hLift F).choose
  let ηInv (F : Freyd T) : Limits.image (H.map F.mor) ⟶ G'.obj F := (hInvLift F).choose
  have hη_iso (F : Freyd T) : IsIso (ηHom F) := by
    refine ⟨ηInv F, ?_, ?_⟩
    · haveI := hgpEpi F
      apply (cancel_epi (G'.map (pOf F))).mp
      calc G'.map (pOf F) ≫ ηHom F ≫ ηInv F
          = (G'.map (pOf F) ≫ ηHom F) ≫ ηInv F := (Category.assoc _ _ _).symm
        _ = (e.hom.app F.dom ≫ factorThruImage (H.map F.mor)) ≫ ηInv F := by
            rw [(hLift F).choose_spec.1]
        _ = e.hom.app F.dom ≫ factorThruImage (H.map F.mor) ≫ ηInv F := Category.assoc _ _ _
        _ = e.hom.app F.dom ≫ e.inv.app F.dom ≫ G'.map (pOf F) := by
            rw [(hInvLift F).choose_spec.1]
        _ = G'.map (pOf F) ≫ 𝟙 (G'.obj F) := by
            rw [Iso.hom_inv_id_app_assoc, Category.comp_id]
    · apply (cancel_epi (factorThruImage (H.map F.mor))).mp
      calc factorThruImage (H.map F.mor) ≫ ηInv F ≫ ηHom F
          = (factorThruImage (H.map F.mor) ≫ ηInv F) ≫ ηHom F := (Category.assoc _ _ _).symm
        _ = (e.inv.app F.dom ≫ G'.map (pOf F)) ≫ ηHom F := by
            rw [(hInvLift F).choose_spec.1]
        _ = e.inv.app F.dom ≫ G'.map (pOf F) ≫ ηHom F := Category.assoc _ _ _
        _ = e.inv.app F.dom ≫ e.hom.app F.dom ≫ factorThruImage (H.map F.mor) := by
            rw [(hLift F).choose_spec.1]
        _ = factorThruImage (H.map F.mor) ≫ 𝟙 (Limits.image (H.map F.mor)) := by
            rw [Iso.inv_hom_id_app_assoc, Category.comp_id]
  let η : G' ≅ G :=
    NatIso.ofComponents (fun F => @asIso _ _ _ _ (ηHom F) (hη_iso F)) (fun {F K} f => by
      obtain ⟨u, hu⟩ := exists_left f
      obtain ⟨v, hv⟩ := exists_right f
      haveI := hgpEpi F
      apply (cancel_epi (G'.map (pOf F))).mp
      apply (cancel_mono (image.ι (H.map K.mor))).mp
      have hcomm1 : pOf F ≫ f ≫ iOf K = (emb T).map (diag f) := by
        apply freyd_ext
        have hpl : (𝟙 F.dom : F.dom ⟶ F.dom) ≫ F.mor = diag (pOf F) := rfl
        have hir : K.mor ≫ (𝟙 K.cod : K.cod ⟶ K.cod) = diag (iOf K) := rfl
        rw [diag_comp_of_left (pOf F) (f ≫ iOf K) hpl, diag_comp_of_right f (iOf K) hir]
        exact (Category.id_comp _).trans (Category.comp_id _)
      have hGnat : G'.map (pOf F) ≫ G'.map f ≫ ηHom K ≫ image.ι (H.map K.mor) =
          e.hom.app F.dom ≫ H.map (diag f) := by
        calc G'.map (pOf F) ≫ G'.map f ≫ ηHom K ≫ image.ι (H.map K.mor)
            = G'.map (pOf F) ≫ G'.map f ≫ G'.map (iOf K) ≫ e.hom.app K.cod := by
              rw [(hLift K).choose_spec.2]
          _ = G'.map (pOf F ≫ f ≫ iOf K) ≫ e.hom.app K.cod := by
              simp only [G'.map_comp, Category.assoc]
          _ = G'.map ((emb T).map (diag f)) ≫ e.hom.app K.cod := by rw [hcomm1]
          _ = e.hom.app F.dom ≫ H.map (diag f) := e.hom.naturality (diag f)
      have hHnat : G'.map (pOf F) ≫ ηHom F ≫ freydExtMap H f ≫ image.ι (H.map K.mor) =
          e.hom.app F.dom ≫ H.map (diag f) := by
        calc G'.map (pOf F) ≫ ηHom F ≫ freydExtMap H f ≫ image.ι (H.map K.mor)
            = (G'.map (pOf F) ≫ ηHom F) ≫ freydExtMap H f ≫ image.ι (H.map K.mor) :=
              (Category.assoc _ _ _).symm
          _ = e.hom.app F.dom ≫ (factorThruImage (H.map F.mor) ≫
                freydExtMap H f ≫ image.ι (H.map K.mor)) := by
              rw [(hLift F).choose_spec.1, Category.assoc]
          _ = e.hom.app F.dom ≫ H.map (diag f) := by rw [freydExtMap_spec H f]
      exact (by
        change (G'.map (pOf F) ≫ G'.map f ≫ ηHom K) ≫ image.ι (H.map K.mor) =
          (G'.map (pOf F) ≫ ηHom F ≫ freydExtMap H f) ≫ image.ι (H.map K.mor)
        simp only [Category.assoc]
        exact hGnat.trans hHnat.symm))
  refine ⟨η, ?_, ?_⟩
  · intro X
    have hp_id : pOf ((emb T).obj X) = 𝟙 ((emb T).obj X) := freyd_ext (Category.id_comp _)
    have h1 : G'.map (pOf ((emb T).obj X)) ≫ ηHom ((emb T).obj X) =
        e.hom.app X ≫ factorThruImage (H.map (𝟙 X)) := (hLift ((emb T).obj X)).choose_spec.1
    have hmap : G'.map (pOf ((emb T).obj X)) = 𝟙 (G'.obj ((emb T).obj X)) := by
      rw [hp_id]; exact G'.map_id _
    have h1' : ηHom ((emb T).obj X) = e.hom.app X ≫ factorThruImage (H.map (𝟙 X)) := by
      have hL : 𝟙 (G'.obj ((emb T).obj X)) ≫ ηHom ((emb T).obj X) =
          e.hom.app X ≫ factorThruImage (H.map (𝟙 X)) := by
        rw [← hmap]; exact h1
      exact (Category.id_comp _).symm.trans hL
    change ηHom ((emb T).obj X) ≫ image.ι (H.map ((emb T).obj X).mor) = e.hom.app X
    rw [h1']
    change (e.hom.app X ≫ factorThruImage (H.map (𝟙 X))) ≫ image.ι (H.map (𝟙 X)) = e.hom.app X
    rw [Category.assoc, image.fac, H.map_id, Category.comp_id]
  · intro η' hη'
    apply Iso.ext
    apply NatTrans.ext
    funext F
    haveI := hgpEpi F
    apply (cancel_epi (G'.map (pOf F))).mp
    apply (cancel_mono (image.ι (H.map F.mor))).mp
    have hnat : G'.map (pOf F) ≫ η'.hom.app F =
        η'.hom.app ((emb T).obj F.dom) ≫ freydExtMap H (pOf F) :=
      η'.hom.naturality (pOf F)
    change (G'.map (pOf F) ≫ η'.hom.app F) ≫ image.ι (H.map F.mor) =
      (G'.map (pOf F) ≫ ηHom F) ≫ image.ι (H.map F.mor)
    rw [hnat]
    have h_app : η'.hom.app ((emb T).obj F.dom) ≫ image.ι (H.map (𝟙 F.dom)) = e.hom.app F.dom :=
      hη' F.dom
    have hG_p : freydExtMap H (pOf F) ≫ image.ι (H.map F.mor) =
        image.ι (H.map (𝟙 F.dom)) ≫ H.map F.mor := by
      apply (cancel_epi (factorThruImage (H.map (𝟙 F.dom)))).mp
      change factorThruImage (H.map ((emb T).obj F.dom).mor) ≫
          freydExtMap H (pOf F) ≫ image.ι (H.map F.mor) =
        factorThruImage (H.map (𝟙 F.dom)) ≫ image.ι (H.map (𝟙 F.dom)) ≫ H.map F.mor
      rw [freydExtMap_spec H (pOf F), ← Category.assoc, image.fac]
      exact H.map_comp (𝟙 F.dom) F.mor
    calc (η'.hom.app ((emb T).obj F.dom) ≫ freydExtMap H (pOf F)) ≫ image.ι (H.map F.mor)
        = η'.hom.app ((emb T).obj F.dom) ≫ freydExtMap H (pOf F) ≫ image.ι (H.map F.mor) :=
          Category.assoc _ _ _
      _ = η'.hom.app ((emb T).obj F.dom) ≫ image.ι (H.map (𝟙 F.dom)) ≫ H.map F.mor :=
          congrArg (η'.hom.app ((emb T).obj F.dom) ≫ ·) hG_p
      _ = (η'.hom.app ((emb T).obj F.dom) ≫ image.ι (H.map (𝟙 F.dom))) ≫ H.map F.mor :=
          (Category.assoc _ _ _).symm
      _ = e.hom.app F.dom ≫ H.map F.mor := by rw [h_app]
      _ = e.hom.app F.dom ≫ factorThruImage (H.map F.mor) ≫ image.ι (H.map F.mor) := by
          rw [image.fac]
      _ = (e.hom.app F.dom ≫ factorThruImage (H.map F.mor)) ≫ image.ι (H.map F.mor) :=
          (Category.assoc _ _ _).symm
      _ = (G'.map (pOf F) ≫ ηHom F) ≫ image.ι (H.map F.mor) := by rw [(hLift F).choose_spec.1]

end UniversalProperty

end PretriangulatedTheory

end MO459582Proof

theorem OMA.solution : type_of% @OMA.S_mo_459582.main := by
  intro T _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro F G u₁ u₂ v₁ v₂ h₁ h₂
    exact MO459582Proof.ofCommSq_eq_iff u₁ u₂ v₁ v₂ h₁ h₂
  · exact MO459582Proof.hasZeroObject_freyd
  · exact MO459582Proof.hasFiniteProducts_freyd
  · exact MO459582Proof.hasKernels_freyd
  · exact MO459582Proof.hasCokernels_freyd
  · exact MO459582Proof.isNormalMonoCategory_freyd
  · exact MO459582Proof.isNormalEpiCategory_freyd
  · exact MO459582Proof.emb_full
  · exact MO459582Proof.emb_faithful
  · exact inferInstance
  · intro T' hT'
    exact MO459582Proof.emb_exact_distTriang T' hT'
  · intro X
    exact ⟨MO459582Proof.proj_emb X, MO459582Proof.inj_emb X⟩
  · intro B _ _ H _ _
    exact MO459582Proof.universal_property H
  · intro F G f
    exact ⟨MO459582Proof.diagMono_of_mono f, MO459582Proof.mono_of_diagMono f⟩
  · intro F G f
    exact MO459582Proof.mono_iff_tri f
  · intro F G f
    exact MO459582Proof.mono_iff_idRight f
  · intro F G f
    exact ⟨MO459582Proof.diagEpi_of_epi f, MO459582Proof.epi_of_diagEpi f⟩
  · intro F G f
    exact MO459582Proof.epi_iff_tri f
  · intro F G f
    exact MO459582Proof.epi_iff_idLeft f
  · intro F G f
    exact ⟨MO459582Proof.diagIso_of_isIso f, MO459582Proof.isIso_of_diagIso f⟩
  · intro F G f
    exact MO459582Proof.isIso_iff_invSq f
  · intro S
    exact MO459582Proof.shortExact_iff_diag S
  · intro S
    exact MO459582Proof.shortExact_iff_triKernel S
  · intro S
    exact MO459582Proof.shortExact_iff_triCokernel S
  · intro S
    exact MO459582Proof.shortExact_iff_canonical S
  · intro A C K k h hT
    exact ⟨fun u v hsq => ⟨MO459582Proof.extSC_shortExact A C hT u v hsq,
        MO459582Proof.extSC_split_iff A C hT u v hsq⟩,
      fun S hSE e₁ e₃ => MO459582Proof.extSC_classify A C hT S hSE e₁ e₃⟩
