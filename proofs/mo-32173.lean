import OMAStatements.S_mo_32173
import Mathlib

/-!
# Disproof of MathOverflow 32173

We refute the strengthened Mitchell embedding theorem asserting that every small abelian
category `A : Type u` admits a full, faithful, exact embedding `V : A ⥤ ModuleCat.{u} R`
preserving arbitrary `u`-small products and `u`-small filtered colimits.

In fact, even faithfulness plus preservation of countable filtered colimits fails:
let `C` be the abelian category of finitely generated `ℤ`-modules, and let `A` be a
`Type u`-small model of `Cᵒᵖ`. In `C`, the inverse system `F : ℕᵒᵖ ⥤ C` with `F(n) = ℤ × ℤ`
and transition map `(x, k) ↦ (x, 3 * k + x)` maps onto the constant system `G(n) = ℤ` via
the split epimorphisms `(x, k) ↦ x`. Both limits exist in `C` (`lim F ≅ ℤ` via `k ↦ (-2k, k)`
and `lim G ≅ ℤ`), yet the induced map on limits is `k ↦ -2k`, which is not an epimorphism
(annihilated by `ℤ → ℤ/2ℤ`). Dualizing to `A ≃ Cᵒᵖ` yields a filtered diagram of split
monomorphisms whose colimit map is not a monomorphism, contradicting `AB5` in `ModuleCat.{u} R`
together with faithfulness of `V`.
-/

namespace MO32173

open CategoryTheory CategoryTheory.Limits Opposite

universe u

section SmallFGZ

/-- The object property of finitely generated `ℤ`-modules in `ModuleCat.{0} ℤ`. -/
abbrev fgZ : ObjectProperty (ModuleCat.{0} ℤ) :=
  fun M => Module.Finite ℤ M

lemma isZero_punit : IsZero (ModuleCat.of ℤ PUnit) := by
  refine ⟨fun Y => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun X => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    cases x
    exact map_zero f.hom
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro _
    exact Subsingleton.elim _ _

instance : fgZ.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    have : Module.Finite ℤ X := hX
    exact Module.Finite.equiv e.toLinearEquiv

instance : fgZ.ContainsZero where
  exists_zero := ⟨ModuleCat.of ℤ PUnit, isZero_punit, inferInstance⟩

instance : fgZ.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f hf hY := by
    classical
    have : Module.Finite ℤ Y := hY
    have hinj : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp hf
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.range f.hom)
    have hpre : ∀ y : s, ∃ x : X, f.hom x = y.1 := by
      intro y
      have hy : y.1 ∈ LinearMap.range f.hom := by
        rw [← hs]
        exact Submodule.subset_span y.2
      exact hy
    let t : Finset X := s.attach.image (fun y => Classical.choose (hpre y))
    refine ⟨⟨t, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hfx : f.hom x ∈ Submodule.span ℤ (s : Set Y) := by
      rw [hs]
      exact ⟨x, rfl⟩
    have himg : (t : Set X).image f.hom = (s : Set Y) := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨b, _, rfl⟩
        rw [Classical.choose_spec (hpre b)]
        exact b.2
      · intro hy
        refine ⟨Classical.choose (hpre ⟨y, hy⟩), ?_, Classical.choose_spec (hpre ⟨y, hy⟩)⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
    have hmap : Submodule.map f.hom (Submodule.span ℤ (t : Set X)) =
        Submodule.span ℤ (s : Set Y) := by
      rw [Submodule.map_span, himg]
    rw [← hmap] at hfx
    rcases hfx with ⟨x', hx', hxx'⟩
    have heq : x' = x := hinj hxx'
    exact heq ▸ hx'

instance : fgZ.IsClosedUnderQuotients where
  prop_of_epi {X Y} f hf hX := by
    have : Module.Finite ℤ X := hX
    have hsurj : Function.Surjective f.hom := (ModuleCat.epi_iff_surjective f).mp hf
    exact Module.Finite.of_surjective f.hom hsurj

instance : fgZ.IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨_, k, hk, hf⟩
    have : Epi k.π := Cofork.IsColimit.epi hk
    exact fgZ.prop_of_epi k.π hf.2

instance : fgZ.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty) :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' (by
    rintro _ ⟨F, _⟩
    let hterm : IsTerminal (limit F) :=
      IsTerminal.ofUniqueHom
        (fun Y => limit.lift F ⟨Y, ⟨fun j => PEmpty.elim j.as, fun {j} => PEmpty.elim j.as⟩⟩)
        (fun _ _ => limit.hom_ext (fun j => PEmpty.elim j.as))
    let e : limit F ≅ ModuleCat.of ℤ PUnit := hterm.uniqueUpToIso isZero_punit.isTerminal
    exact Module.Finite.equiv e.symm.toLinearEquiv)

instance : fgZ.IsClosedUnderBinaryProducts :=
  ObjectProperty.IsClosedUnderLimitsOfShape.mk' (by
    rintro _ ⟨F, hF⟩
    classical
    let A := F.obj ⟨WalkingPair.left⟩
    let B := F.obj ⟨WalkingPair.right⟩
    have : Module.Finite ℤ A := hF ⟨WalkingPair.left⟩
    have : Module.Finite ℤ B := hF ⟨WalkingPair.right⟩
    obtain ⟨sA, hsA⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
    obtain ⟨sB, hsB⟩ := Module.Finite.fg_top (R := ℤ) (M := B)
    let e1 : limit F ≅ limit (pair A B) := HasLimit.isoOfNatIso (diagramIsoPair F)
    let e2 : limit (pair A B) ≅ biprod A B :=
      IsLimit.conePointUniqueUpToIso (limit.isLimit (pair A B)) (BinaryBiproduct.isLimit A B)
    let e : limit F ≅ biprod A B := e1 ≪≫ e2
    let inlF : A ⟶ limit F := biprod.inl ≫ e.inv
    let inrF : B ⟶ limit F := biprod.inr ≫ e.inv
    let fstF : limit F ⟶ A := e.hom ≫ biprod.fst
    let sndF : limit F ⟶ B := e.hom ≫ biprod.snd
    have htotal : fstF ≫ inlF + sndF ≫ inrF = 𝟙 (limit F) := by
      dsimp only [fstF, sndF, inlF, inrF]
      rw [Category.assoc, Category.assoc, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
        ← Preadditive.comp_add, ← Preadditive.add_comp, biprod.total, Category.id_comp, e.hom_inv_id]
    let t : Finset ↥(limit F) := sA.image inlF.hom ∪ sB.image inrF.hom
    refine ⟨⟨t, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    have hx : inlF.hom (fstF.hom x) + inrF.hom (sndF.hom x) = x := by
      have h1 := congrArg (fun φ : limit F ⟶ limit F => φ.hom x) htotal
      exact h1
    rw [← hx]
    have hA : inlF.hom (fstF.hom x) ∈ Submodule.span ℤ (t : Set ↥(limit F)) := by
      have hm : inlF.hom (fstF.hom x) ∈ Submodule.map inlF.hom (Submodule.span ℤ (sA : Set A)) :=
        ⟨fstF.hom x, by rw [hsA]; trivial, rfl⟩
      rw [Submodule.map_span] at hm
      refine Submodule.span_mono ?_ hm
      intro y hy
      rcases hy with ⟨a, ha, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    have hB : inrF.hom (sndF.hom x) ∈ Submodule.span ℤ (t : Set ↥(limit F)) := by
      have hm : inrF.hom (sndF.hom x) ∈ Submodule.map inrF.hom (Submodule.span ℤ (sB : Set B)) :=
        ⟨sndF.hom x, by rw [hsB]; trivial, rfl⟩
      rw [Submodule.map_span] at hm
      refine Submodule.span_mono ?_ hm
      intro y hy
      rcases hy with ⟨b, hb, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩))
    exact Submodule.add_mem _ hA hB)

instance : fgZ.IsClosedUnderFiniteProducts :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The abelian category of finitely generated `ℤ`-modules (a full subcategory of `ModuleCat.{0} ℤ`). -/
abbrev FGZ := fgZ.FullSubcategory

noncomputable instance : Abelian FGZ := inferInstance

lemma fgz_ext {X Y : FGZ} {f g : X ⟶ Y} (h : ∀ x : X.obj, f.hom x = g.hom x) : f = g :=
  ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h))

/-- Explicit `Type 0` small model of finitely generated `ℤ`-modules as quotients `(Fin n → ℤ) ⧸ K`. -/
structure SmallFGZ : Type 0 where
  n : ℕ
  K : Submodule ℤ (Fin n → ℤ)

/-- Underlying object in `FGZ` for `X : SmallFGZ`. -/
noncomputable def SmallFGZ.toFGZ (X : SmallFGZ) : FGZ :=
  ⟨ModuleCat.of ℤ ((Fin X.n → ℤ) ⧸ X.K), inferInstance⟩

noncomputable instance : SmallCategory SmallFGZ where
  Hom X Y := X.toFGZ ⟶ Y.toFGZ
  id X := 𝟙 X.toFGZ
  comp f g := f ≫ g
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h

/-- The canonical equivalence functor `SmallFGZ ⥤ FGZ`. -/
noncomputable def smallToFGZ : SmallFGZ ⥤ FGZ where
  obj X := X.toFGZ
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def smallToFGZFullyFaithful : smallToFGZ.FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : smallToFGZ.Full := smallToFGZFullyFaithful.full
instance : smallToFGZ.Faithful := smallToFGZFullyFaithful.faithful

instance : smallToFGZ.EssSurj where
  mem_essImage M := by
    have : Module.Finite ℤ M.obj := M.property
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M.obj)
    let n := s.card
    let eFin : Fin n ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let g : Fin n → M.obj := fun i => (eFin i).1
    let φ : (Fin n → ℤ) →ₗ[ℤ] M.obj := Fintype.linearCombination ℤ g
    have hsurj : Function.Surjective φ := by
      intro x
      have hx : x ∈ Submodule.span ℤ (Set.range g) := by
        have hrange : Set.range g = (s : Set M.obj) := by
          ext y
          constructor
          · rintro ⟨i, rfl⟩
            exact (eFin i).2
          · intro hy
            exact ⟨eFin.symm ⟨y, hy⟩, by simp [g]⟩
        rw [hrange, hs]
        trivial
      rw [← LinearMap.mem_range, Fintype.range_linearCombination]
      exact hx
    let qEquiv : ((Fin n → ℤ) ⧸ LinearMap.ker φ) ≃ₗ[ℤ] M.obj :=
      LinearMap.quotKerEquivOfSurjective φ hsurj
    let X : SmallFGZ := ⟨n, LinearMap.ker φ⟩
    refine ⟨X, ⟨?_⟩⟩
    exact fgZ.isoMk qEquiv.toModuleIso

noncomputable instance : smallToFGZ.IsEquivalence := {}

noncomputable instance : Preadditive SmallFGZ :=
  Preadditive.ofFullyFaithful smallToFGZFullyFaithful

noncomputable instance : HasFiniteProducts SmallFGZ where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence smallToFGZ

noncomputable instance : Abelian SmallFGZ :=
  abelianOfEquivalence smallToFGZ

/-- Our `Type u`-small abelian counterexample category `A := (AsSmall.{u} SmallFGZ)ᵒᵖ`. -/
abbrev CounterCat : Type u := (AsSmall.{u, 0, 0} SmallFGZ)ᵒᵖ

noncomputable instance : SmallCategory (CounterCat.{u}) := inferInstance
noncomputable instance : Abelian (CounterCat.{u}) := inferInstance

/-- Equivalence between `FGZᵒᵖ` and `CounterCat.{u}`. -/
noncomputable def equivCounterCat : FGZᵒᵖ ≌ CounterCat.{u} :=
  (smallToFGZ.asEquivalence.symm.trans (AsSmall.equiv : SmallFGZ ≌ AsSmall.{u, 0, 0} SmallFGZ)).op

end SmallFGZ

section CounterexampleDiagram

/-- The `Type u`-small filtered index category `AsSmall.{u} ℕ`. -/
abbrev Idx : Type u := AsSmall.{u, 0, 0} ℕ

noncomputable instance : SmallCategory (Idx.{u}) := inferInstance

instance : IsFiltered (Idx.{u}) :=
  IsFiltered.of_equivalence (AsSmall.equiv : ℕ ≌ Idx.{u})

/-- `ℤ` as an object of `FGZ`. -/
noncomputable def zObj : FGZ := ⟨ModuleCat.of ℤ ℤ, inferInstance⟩

/-- `ℤ × ℤ` as an object of `FGZ`. -/
noncomputable def z2Obj : FGZ := ⟨ModuleCat.of ℤ (ℤ × ℤ), inferInstance⟩

/-- `ZMod 2` as an object of `FGZ`. -/
noncomputable def zMod2Obj : FGZ := ⟨ModuleCat.of ℤ (ZMod 2), inferInstance⟩

/-- The endomorphism `step (x, k) = (x, 3 * k + x)` on `ℤ × ℤ`. -/
def stepMap : Module.End ℤ (ℤ × ℤ) where
  toFun p := (p.1, 3 * p.2 + p.1)
  map_add' p q := by
    apply Prod.ext
    · rfl
    · dsimp; ring
  map_smul' r p := by
    apply Prod.ext
    · rfl
    · dsimp; ring

lemma stepMap_fst (p : ℤ × ℤ) : (stepMap p).1 = p.1 := rfl

lemma stepMap_pow_fst (d : ℕ) (p : ℤ × ℤ) : ((stepMap ^ d) p).1 = p.1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, stepMap_fst, ih]

lemma stepMap_fixed (k : ℤ) : stepMap (-2 * k, k) = (-2 * k, k) := by
  apply Prod.ext
  · rfl
  · dsimp [stepMap]; ring

lemma stepMap_pow_fixed (d : ℕ) (k : ℤ) : (stepMap ^ d) (-2 * k, k) = (-2 * k, k) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [pow_succ', Module.End.mul_apply, ih, stepMap_fixed]

/-- Underlying `ℕ` index of `i : Idx.{u}ᵒᵖ`. -/
def idxNat (i : (Idx.{u})ᵒᵖ) : ℕ := AsSmall.down.obj i.unop

lemma idxNat_le {i j : (Idx.{u})ᵒᵖ} (f : i ⟶ j) : idxNat j ≤ idxNat i :=
  leOfHom (AsSmall.down.map f.unop)

/-- The inverse system `F : Idxᵒᵖ ⥤ FGZ` with `F(n) = ℤ × ℤ` and transition `stepMap^(n - m)`. -/
noncomputable def diagF : (Idx.{u})ᵒᵖ ⥤ FGZ where
  obj _ := z2Obj
  map {i j} _ := fgZ.homMk (ModuleCat.ofHom (stepMap ^ (idxNat i - idxNat j)))
  map_id i := by
    apply fgz_ext
    intro (p : ℤ × ℤ)
    change ((stepMap ^ (idxNat i - idxNat i)) p) = p
    rw [Nat.sub_self, pow_zero]
    rfl
  map_comp {i j k} f g := by
    have h1 : idxNat j ≤ idxNat i := idxNat_le f
    have h2 : idxNat k ≤ idxNat j := idxNat_le g
    have hsub : idxNat i - idxNat k = (idxNat j - idxNat k) + (idxNat i - idxNat j) := by
      omega
    apply fgz_ext
    intro (p : ℤ × ℤ)
    change ((stepMap ^ (idxNat i - idxNat k)) p) =
      ((stepMap ^ (idxNat j - idxNat k)) ((stepMap ^ (idxNat i - idxNat j)) p))
    rw [hsub, pow_add, Module.End.mul_apply]

/-- The constant inverse system `G : Idxᵒᵖ ⥤ FGZ` with value `ℤ`. -/
noncomputable def diagG : (Idx.{u})ᵒᵖ ⥤ FGZ :=
  (Functor.const (Idx.{u})ᵒᵖ).obj zObj

/-- The first projection `ℤ × ℤ → ℤ` in `FGZ`. -/
noncomputable def projFst : z2Obj ⟶ zObj :=
  fgZ.homMk (ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ))

/-- The section `x ↦ (x, 0)` of `projFst` in `FGZ`. -/
noncomputable def secFst : zObj ⟶ z2Obj :=
  fgZ.homMk (ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ))

lemma secFst_comp_projFst : secFst ≫ projFst = 𝟙 zObj := by
  apply fgz_ext
  intro _
  rfl

/-- Natural transformation `π : diagF ⟶ diagG` whose components are split epimorphisms `projFst`. -/
noncomputable def natPi : diagF.{u} ⟶ diagG.{u} where
  app _ := projFst
  naturality {i j} _ := by
    apply fgz_ext
    intro (p : ℤ × ℤ)
    change ((stepMap ^ (idxNat i - idxNat j)) p).1 = p.1
    exact stepMap_pow_fst (idxNat i - idxNat j) p

/-- Limit cone for the constant diagram `diagG` with apex `zObj`. -/
noncomputable def coneG : Cone (diagG.{u}) where
  pt := zObj
  π :=
    { app := fun _ => 𝟙 zObj
      naturality := fun _ _ _ => rfl }

noncomputable def isLimitConeG : IsLimit (coneG.{u}) where
  lift s := s.π.app (op (AsSmall.up.obj 0))
  fac s j := by
    have h0 : (0 : ℕ) ≤ idxNat j := Nat.zero_le _
    let f : j ⟶ op (AsSmall.up.obj 0) := (AsSmall.up.map (homOfLE h0)).op
    have hw := s.w f
    dsimp [coneG, diagG] at hw ⊢
    simpa using hw.symm
  uniq s m hm := by
    have h0 := hm (op (AsSmall.up.obj 0))
    change m ≫ 𝟙 coneG.pt = s.π.app (op (AsSmall.up.obj 0)) at h0
    rwa [Category.comp_id] at h0

/-- Cone leg `k ↦ (-2k, k)` from `ℤ` to `ℤ × ℤ`. -/
noncomputable def limLegF : zObj ⟶ z2Obj :=
  fgZ.homMk (ModuleCat.ofHom
    { toFun := fun k => (-2 * k, k)
      map_add' := fun a b => by
        apply Prod.ext
        · dsimp; ring
        · rfl
      map_smul' := fun r a => by
        apply Prod.ext
        · dsimp; ring
        · rfl })

/-- Limit cone for `diagF` with apex `zObj` and legs `k ↦ (-2k, k)`. -/
noncomputable def coneF : Cone (diagF.{u}) where
  pt := zObj
  π :=
    { app := fun _ => limLegF
      naturality := fun {i j} _ => by
        apply fgz_ext
        intro (k : ℤ)
        change (-2 * k, k) = (stepMap ^ (idxNat i - idxNat j)) (-2 * k, k)
        exact (stepMap_pow_fixed (idxNat i - idxNat j) k).symm }

lemma zero_of_dvd_pow_three (a : ℤ) (h : ∀ n : ℕ, ∃ b : ℤ, a = (3 : ℤ) ^ n * b) : a = 0 := by
  by_contra ha
  have hpos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  obtain ⟨b, hb⟩ := h a.natAbs
  have hb0 : b ≠ 0 := by
    intro hbz
    rw [hbz, mul_zero] at hb
    exact ha hb
  have habs : a.natAbs = 3 ^ a.natAbs * b.natAbs := by
    have := congrArg Int.natAbs hb
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hge1 : 1 ≤ b.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hb0)
  have hpow : a.natAbs < 3 ^ a.natAbs := by
    calc
      a.natAbs < 2 ^ a.natAbs := Nat.lt_two_pow_self
      _ ≤ 3 ^ a.natAbs := Nat.pow_le_pow_left (by omega) _
  have hmul : 3 ^ a.natAbs ≤ 3 ^ a.natAbs * b.natAbs := Nat.le_mul_of_pos_right _ hge1
  omega

/-- Universal property of `coneF` in `FGZ`. -/
noncomputable def isLimitConeF : IsLimit (coneF.{u}) where
  lift s :=
    fgZ.homMk (ModuleCat.ofHom ((LinearMap.snd ℤ ℤ ℤ).comp (s.π.app (op (AsSmall.up.obj 0))).hom.hom))
  fac s j := by
    let idxOf (n : ℕ) : (Idx.{u})ᵒᵖ := op (AsSmall.up.obj n)
    let sVal (n : ℕ) (x : s.pt.obj) : ℤ × ℤ := (s.π.app (idxOf n)).hom x
    have hstep : ∀ n : ℕ, ∀ x : s.pt.obj, sVal n x = stepMap (sVal (n + 1) x) := by
      intro n x
      let f : idxOf (n + 1) ⟶ idxOf n := (AsSmall.up.map (homOfLE (Nat.le_succ n))).op
      have hw := congrArg (fun φ : s.pt ⟶ z2Obj => φ.hom x) (s.w f)
      have hdiff : idxNat (idxOf (n + 1)) - idxNat (idxOf n) = 1 := by
        change (n + 1) - n = 1
        omega
      change (stepMap ^ (idxNat (idxOf (n + 1)) - idxNat (idxOf n))) (sVal (n + 1) x) = sVal n x at hw
      rw [hdiff, pow_one] at hw
      exact hw.symm
    have hfst : ∀ n : ℕ, ∀ x : s.pt.obj, (sVal n x).1 = (sVal 0 x).1 := by
      intro n x
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [← ih, hstep n x, stepMap_fst]
    have hrec : ∀ n : ℕ, ∀ x : s.pt.obj,
        2 * (sVal 0 x).2 + (sVal 0 x).1 =
          (3 : ℤ) ^ n * (2 * (sVal n x).2 + (sVal 0 x).1) := by
      intro n x
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ih, pow_succ, mul_assoc]
        congr 1
        have hs := congrArg Prod.snd (hstep n x)
        have hf := hfst (n + 1) x
        dsimp [stepMap] at hs
        linarith
    have hrel0 : ∀ x : s.pt.obj, (sVal 0 x).1 = -2 * (sVal 0 x).2 := by
      intro x
      have h0 := zero_of_dvd_pow_three _ (fun n => ⟨_, hrec n x⟩)
      linarith
    have hsnd : ∀ n : ℕ, ∀ x : s.pt.obj, (sVal n x).2 = (sVal 0 x).2 := by
      intro n x
      induction n with
      | zero => rfl
      | succ n ih =>
        have hs := congrArg Prod.snd (hstep n x)
        have hf := hfst (n + 1) x
        have h0 := hrel0 x
        dsimp [stepMap] at hs
        linarith
    apply fgz_ext
    intro x
    have hj : j = idxOf (idxNat j) := by
      cases j with
      | op u =>
        cases u with
        | up v => rfl
    rw [hj]
    apply Prod.ext
    · change -2 * (sVal 0 x).2 = (sVal (idxNat j) x).1
      rw [hfst (idxNat j) x, hrel0 x]
    · change (sVal 0 x).2 = (sVal (idxNat j) x).2
      exact (hsnd (idxNat j) x).symm
  uniq s m hm := by
    apply fgz_ext
    intro x
    have h0 := congrArg (fun φ : s.pt ⟶ z2Obj => (φ.hom x).2) (hm (op (AsSmall.up.obj 0)))
    exact h0

/-- The induced map on limits `lim F ⟶ lim G`, namely `k ↦ -2 * k`. -/
noncomputable def mulNegTwo : zObj ⟶ zObj :=
  fgZ.homMk (ModuleCat.ofHom ((-2 : ℤ) • LinearMap.id))

lemma coneF_comp_natPi (j : (Idx.{u})ᵒᵖ) :
    coneF.π.app j ≫ natPi.app j = mulNegTwo ≫ coneG.π.app j := by
  apply fgz_ext
  intro (k : ℤ)
  change -2 * k = (-2 : ℤ) * k
  rfl

/-- Quotient morphism `ℤ ⟶ ZMod 2` in `FGZ`. -/
noncomputable def modTwo : zObj ⟶ zMod2Obj :=
  fgZ.homMk (ModuleCat.ofHom
    { toFun := fun k => (k : ZMod 2)
      map_add' := fun a b => Int.cast_add a b
      map_smul' := fun r a => by simp [zsmul_eq_mul] })

lemma mulNegTwo_comp_modTwo : mulNegTwo ≫ modTwo = 0 := by
  apply fgz_ext
  intro (k : ℤ)
  change ((-2 * k : ℤ) : ZMod 2) = 0
  have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
  rw [Int.cast_mul, Int.cast_neg, h2, neg_zero, zero_mul]

lemma modTwo_ne_zero : modTwo ≠ 0 := by
  intro h
  have h1 := congrArg (fun φ : zObj ⟶ zMod2Obj => φ.hom (1 : ℤ)) h
  change (1 : ZMod 2) = 0 at h1
  exact one_ne_zero h1

/-- Dualize a cone over `D : Idxᵒᵖ ⥤ FGZ` to a cocone over `D.rightOp : Idx ⥤ FGZᵒᵖ`. -/
noncomputable def coconeOfRightOp {D : (Idx.{u})ᵒᵖ ⥤ FGZ} (c : Cone D) : Cocone D.rightOp where
  pt := op c.pt
  ι :=
    { app := fun j => (c.π.app (op j)).op
      naturality := fun {i j} f => by
        dsimp
        rw [Category.comp_id, ← op_comp, c.w f.op] }

/-- Dualize a cocone over `D.rightOp` back to a cone over `D`. -/
noncomputable def coneOfRightOpCocone {D : (Idx.{u})ᵒᵖ ⥤ FGZ} (s : Cocone D.rightOp) : Cone D where
  pt := unop s.pt
  π :=
    { app := fun j => (s.ι.app j.unop).unop
      naturality := fun {i j} f => by
        dsimp
        rw [Category.id_comp]
        have hw := congrArg Quiver.Hom.unop (s.w f.unop)
        exact hw.symm }

/-- A limit cone for `D : Idxᵒᵖ ⥤ FGZ` dualizes to a colimit cocone for `D.rightOp`. -/
noncomputable def isColimitOfRightOp {D : (Idx.{u})ᵒᵖ ⥤ FGZ} {c : Cone D} (hc : IsLimit c) :
    IsColimit (coconeOfRightOp c) where
  desc s := (hc.lift (coneOfRightOpCocone s)).op
  fac s j := by
    apply Quiver.Hom.unop_inj
    change (hc.lift (coneOfRightOpCocone s)) ≫ c.π.app (op j) = (s.ι.app j).unop
    exact hc.fac (coneOfRightOpCocone s) (op j)
  uniq s m hm := by
    apply Quiver.Hom.unop_inj
    apply hc.uniq (coneOfRightOpCocone s)
    intro j
    have hmj := congrArg Quiver.Hom.unop (hm j.unop)
    exact hmj

end CounterexampleDiagram

/-- Core contradiction: no faithful functor `W : FGZᵒᵖ ⥤ ModuleCat.{u} R` can preserve
colimits of shape `Idx.{u}`. -/
lemma no_faithful_preserves_filtered_colimit
    (R : Type u) [Ring R] (W : FGZᵒᵖ ⥤ ModuleCat.{u} R)
    [W.Faithful] [PreservesColimitsOfShape (Idx.{u}) W] : False := by
  let G_op : Idx.{u} ⥤ FGZᵒᵖ := diagG.{u}.rightOp
  let F_op : Idx.{u} ⥤ FGZᵒᵖ := diagF.{u}.rightOp
  let pi_op : G_op ⟶ F_op := NatTrans.rightOp natPi.{u}
  let cG : Cocone G_op := coconeOfRightOp coneG.{u}
  let cF : Cocone F_op := coconeOfRightOp coneF.{u}
  have hcG : IsColimit cG := isColimitOfRightOp isLimitConeG.{u}
  have hcF : IsColimit cF := isColimitOfRightOp isLimitConeF.{u}
  -- Every component of `pi_op` is a split monomorphism, hence `W` sends it to a monomorphism.
  have hmono_comp : ∀ j : Idx.{u}, Mono ((Functor.whiskerRight pi_op W).app j) := by
    intro j
    let sec : F_op.obj j ⟶ G_op.obj j := secFst.op
    have hsplit : pi_op.app j ≫ sec = 𝟙 (G_op.obj j) := by
      change projFst.op ≫ secFst.op = 𝟙 (op zObj)
      rw [← op_comp, secFst_comp_projFst, op_id]
    have hWsplit : W.map (pi_op.app j) ≫ W.map sec = 𝟙 (W.obj (G_op.obj j)) := by
      rw [← W.map_comp, hsplit, W.map_id]
    have h1 : Mono (W.map (pi_op.app j) ≫ W.map sec) := by
      rw [hWsplit]
      infer_instance
    exact mono_of_mono (W.map (pi_op.app j)) (W.map sec)
  have hmono_nat : Mono (Functor.whiskerRight pi_op W) :=
    NatTrans.mono_of_mono_app (Functor.whiskerRight pi_op W)
  -- By `AB5` in `ModuleCat.{u} R`, filtered colimits preserve monomorphisms.
  have : HasExactColimitsOfShape (Idx.{u}) (ModuleCat.{u} R) :=
    AB5OfSize.ofShape (Idx.{u})
  have : PreservesFiniteLimits (colim : (Idx.{u} ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
    HasExactColimitsOfShape.preservesFiniteLimits
  have : Mono (colim.map (Functor.whiskerRight pi_op W)) := inferInstance
  -- Compare `colim.map (Functor.whiskerRight pi_op W)` with `W.map mulNegTwo.op` via preserved colimits.
  have hWcG : IsColimit (W.mapCocone cG) := isColimitOfPreserves W hcG
  have hWcF : IsColimit (W.mapCocone cF) := isColimitOfPreserves W hcF
  let isoG : colimit (G_op ⋙ W) ≅ W.obj cG.pt :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit (G_op ⋙ W)) hWcG
  let isoF : colimit (F_op ⋙ W) ≅ W.obj cF.pt :=
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit (F_op ⋙ W)) hWcF
  let limMapOp : cG.pt ⟶ cF.pt := mulNegTwo.op
  have hsq : colim.map (Functor.whiskerRight pi_op W) ≫ isoF.hom =
      isoG.hom ≫ W.map limMapOp := by
    apply colimit.hom_ext
    intro j
    have hι : colimit.ι (G_op ⋙ W) j ≫ colim.map (Functor.whiskerRight pi_op W) =
        (Functor.whiskerRight pi_op W).app j ≫ colimit.ι (F_op ⋙ W) j :=
      ι_colimMap (Functor.whiskerRight pi_op W) j
    rw [← Category.assoc, hι, Category.assoc]
    have hFι : colimit.ι (F_op ⋙ W) j ≫ isoF.hom = W.map (cF.ι.app j) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hWcF j
    have hGι : colimit.ι (G_op ⋙ W) j ≫ isoG.hom = W.map (cG.ι.app j) :=
      IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hWcG j
    rw [hFι, ← Category.assoc, hGι, Functor.whiskerRight_app, ← W.map_comp, ← W.map_comp]
    congr 1
  have hWmono : Mono (W.map limMapOp) := by
    have : Mono isoF.hom := mono_of_mono_fac isoF.hom_inv_id
    have : Mono isoG.inv := mono_of_mono_fac isoG.inv_hom_id
    have h1 : Mono (isoG.hom ≫ W.map limMapOp) := by
      rw [← hsq]
      exact mono_comp _ _
    have h2 : W.map limMapOp = isoG.inv ≫ (isoG.hom ≫ W.map limMapOp) := by
      simp
    rw [h2]
    exact mono_comp _ _
  -- Faithfulness of `W` reflects monomorphisms back to `FGZᵒᵖ`.
  have hmono_op : Mono mulNegTwo.op := W.mono_of_mono_map hWmono
  have hcomp : modTwo.op ≫ mulNegTwo.op = 0 ≫ mulNegTwo.op := by
    rw [← op_comp, mulNegTwo_comp_modTwo, op_zero, zero_comp]
  have hzero_op : modTwo.op = 0 := (cancel_mono mulNegTwo.op).mp hcomp
  have hzero : modTwo = 0 := by
    have := congrArg Quiver.Hom.unop hzero_op
    simpa using this
  exact modTwo_ne_zero hzero

end MO32173

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_32173.main) := by
  intro h
  obtain ⟨R, hRing, V, _, hFaith, _, _, _, hFilt⟩ := h MO32173.CounterCat
  let _ : Ring R := hRing
  have : V.Faithful := hFaith
  have : CategoryTheory.Limits.PreservesColimitsOfShape MO32173.Idx V := hFilt MO32173.Idx
  let W : CategoryTheory.Functor MO32173.FGZᵒᵖ (ModuleCat R) :=
    CategoryTheory.Functor.comp MO32173.equivCounterCat.functor V
  have : W.Faithful := CategoryTheory.Functor.Faithful.comp _ _
  have : CategoryTheory.Limits.PreservesColimitsOfShape MO32173.Idx W :=
    CategoryTheory.Limits.comp_preservesColimitsOfShape _ _
  exact MO32173.no_faithful_preserves_filtered_colimit R W
