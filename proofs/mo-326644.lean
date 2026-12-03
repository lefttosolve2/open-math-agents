import OMAStatements.S_mo_326644

-- Problem: Telescope colimits
-- Upstream: statements/mo-326644.lean (declaration OMA.S_mo_326644.main)
-- Credit: @bigdegenenergy

namespace OMA.Mo326644Proof

open CategoryTheory CategoryTheory.Limits Opposite
open scoped ContinuousMap unitInterval

universe u

/-! ### 1. Elementary simplicial sets `X`, `Y`, `T` -/

/-- The constant point simplicial set in universe `u`. -/
def ptSSet : SSet.{u} where
  obj _ := PUnit.{u + 1}
  map _ := 𝟙 _

/-- An `m`-simplex of `Y = ∂Δ² ∨ ⋁_{n ≥ 1} Δ²` (basepoint at vertex `0`). -/
inductive YSimplex (m : ℕ) : Type
  | base : YSimplex m
  | wing (n : ℕ) (g : Fin (m + 1) →o Fin 3)
      (hne : ∃ i, g i ≠ 0) (hnsurj : n = 0 → ¬ Function.Surjective g) : YSimplex m

/-- Functorial action on `YSimplex`. -/
noncomputable def YSimplex.map {k m : ℕ} (φ : SimplexCategory.mk k ⟶ SimplexCategory.mk m) :
    YSimplex m → YSimplex k
  | .base => .base
  | .wing n g _ hnsurj =>
      by
        classical
        exact if h : ∃ i, (g.comp φ.toOrderHom) i ≠ 0 then
          .wing n (g.comp φ.toOrderHom) h (fun hn hs => hnsurj hn fun y => by
            obtain ⟨i, hi⟩ := hs y
            exact ⟨φ.toOrderHom i, hi⟩)
        else .base

lemma YSimplex.map_id {m : ℕ} (x : YSimplex m) :
    YSimplex.map (𝟙 (SimplexCategory.mk m)) x = x := by
  cases x with
  | base => rfl
  | wing n g hne hnsurj =>
    simp only [YSimplex.map]
    have h : ∃ i, (g.comp (SimplexCategory.Hom.toOrderHom (𝟙 (SimplexCategory.mk m)))) i ≠ 0 := hne
    rw [dif_pos h]
    rfl

lemma YSimplex.map_comp {k l m : ℕ}
    (φ : SimplexCategory.mk k ⟶ SimplexCategory.mk l)
    (ψ : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (x : YSimplex m) :
    YSimplex.map φ (YSimplex.map ψ x) = YSimplex.map (φ ≫ ψ) x := by
  cases x with
  | base => rfl
  | wing n g hne hnsurj =>
    simp only [YSimplex.map]
    by_cases h1 : ∃ i, (g.comp (φ ≫ ψ).toOrderHom) i ≠ 0
    · have h2 : ∃ j, (g.comp ψ.toOrderHom) j ≠ 0 := by
        rcases h1 with ⟨i, hi⟩
        exact ⟨φ.toOrderHom i, hi⟩
      rw [dif_pos h2, dif_pos h1]
      dsimp only
      have h1' : ∃ i, ((g.comp ψ.toOrderHom).comp φ.toOrderHom) i ≠ 0 := h1
      rw [dif_pos h1']
      rfl
    · rw [dif_neg h1]
      by_cases h2 : ∃ j, (g.comp ψ.toOrderHom) j ≠ 0
      · rw [dif_pos h2]
        dsimp only
        have h1' : ¬ ∃ i, ((g.comp ψ.toOrderHom).comp φ.toOrderHom) i ≠ 0 := h1
        rw [dif_neg h1']
      · rw [dif_neg h2]

/-- The simplicial set `Y = ∂Δ² ∨ ⋁_{n ≥ 1} Δ²` lifted to universe `u`. -/
noncomputable def YSSet : SSet.{u} where
  obj n := ULift.{u} (YSimplex n.unop.len)
  map φ := TypeCat.ofHom fun x => ULift.up (YSimplex.map φ.unop x.down)
  map_id n := by
    ext ⟨x⟩
    exact YSimplex.map_id x
  map_comp φ ψ := by
    ext ⟨x⟩
    exact (YSimplex.map_comp ψ.unop φ.unop x).symm

/-- An `m`-simplex of the telescope colimit `T = ⋁_{d : ℤ} Δ²`. -/
inductive TSimplex (m : ℕ) : Type
  | base : TSimplex m
  | wing (d : ℤ) (g : Fin (m + 1) →o Fin 3) (hne : ∃ i, g i ≠ 0) : TSimplex m

/-- Functorial action on `TSimplex`. -/
noncomputable def TSimplex.map {k m : ℕ} (φ : SimplexCategory.mk k ⟶ SimplexCategory.mk m) :
    TSimplex m → TSimplex k
  | .base => .base
  | .wing d g _ =>
      by
        classical
        exact if h : ∃ i, (g.comp φ.toOrderHom) i ≠ 0 then
          .wing d (g.comp φ.toOrderHom) h
        else .base

lemma TSimplex.map_id {m : ℕ} (x : TSimplex m) :
    TSimplex.map (𝟙 (SimplexCategory.mk m)) x = x := by
  cases x with
  | base => rfl
  | wing d g hne =>
    simp only [TSimplex.map]
    have h : ∃ i, (g.comp (SimplexCategory.Hom.toOrderHom (𝟙 (SimplexCategory.mk m)))) i ≠ 0 := hne
    rw [dif_pos h]
    rfl

lemma TSimplex.map_comp {k l m : ℕ}
    (φ : SimplexCategory.mk k ⟶ SimplexCategory.mk l)
    (ψ : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (x : TSimplex m) :
    TSimplex.map φ (TSimplex.map ψ x) = TSimplex.map (φ ≫ ψ) x := by
  cases x with
  | base => rfl
  | wing d g hne =>
    simp only [TSimplex.map]
    by_cases h1 : ∃ i, (g.comp (φ ≫ ψ).toOrderHom) i ≠ 0
    · have h2 : ∃ j, (g.comp ψ.toOrderHom) j ≠ 0 := by
        rcases h1 with ⟨i, hi⟩
        exact ⟨φ.toOrderHom i, hi⟩
      rw [dif_pos h2, dif_pos h1]
      dsimp only
      have h1' : ∃ i, ((g.comp ψ.toOrderHom).comp φ.toOrderHom) i ≠ 0 := h1
      rw [dif_pos h1']
      rfl
    · rw [dif_neg h1]
      by_cases h2 : ∃ j, (g.comp ψ.toOrderHom) j ≠ 0
      · rw [dif_pos h2]
        dsimp only
        have h1' : ¬ ∃ i, ((g.comp ψ.toOrderHom).comp φ.toOrderHom) i ≠ 0 := h1
        rw [dif_neg h1']
      · rw [dif_neg h2]

/-- The simplicial set `T = ⋁_{d : ℤ} Δ²` lifted to universe `u`. -/
noncomputable def TSSet : SSet.{u} where
  obj n := ULift.{u} (TSimplex n.unop.len)
  map φ := TypeCat.ofHom fun x => ULift.up (TSimplex.map φ.unop x.down)
  map_id n := by
    ext ⟨x⟩
    exact TSimplex.map_id x
  map_comp φ ψ := by
    ext ⟨x⟩
    exact (TSimplex.map_comp ψ.unop φ.unop x).symm

/-! ### 2. Morphisms `a`, `b`, `f`, `fT` and pullback square -/

/-- Basepoint inclusion `ptSSet ⟶ YSSet`. -/
def fMor : ptSSet.{u} ⟶ YSSet.{u} where
  app _ := TypeCat.ofHom fun _ => ULift.up YSimplex.base
  naturality _ _ _ := by ext _; rfl

/-- Basepoint inclusion `ptSSet ⟶ TSSet`. -/
def fTMor : ptSSet.{u} ⟶ TSSet.{u} where
  app _ := TypeCat.ofHom fun _ => ULift.up TSimplex.base
  naturality _ _ _ := by ext _; rfl

/-- Shift step on `YSimplex`. -/
def YSimplex.shift {m : ℕ} : YSimplex m → YSimplex m
  | .base => .base
  | .wing n g hne _ => .wing (n + 1) g hne (by intro h; exact absurd h (Nat.succ_ne_zero n))

lemma YSimplex.shift_injective {m : ℕ} : Function.Injective (YSimplex.shift (m := m)) := by
  intro x y h
  cases x <;> cases y <;> simp [YSimplex.shift] at h ⊢
  exact h

lemma YSimplex.map_shift {k m : ℕ} (φ : SimplexCategory.mk k ⟶ SimplexCategory.mk m)
    (x : YSimplex m) :
    YSimplex.map φ (YSimplex.shift x) = YSimplex.shift (YSimplex.map φ x) := by
  cases x with
  | base => rfl
  | wing n g hne hnsurj =>
    simp only [YSimplex.shift, YSimplex.map]
    split_ifs <;> rfl

/-- The injective shift endomorphism `b : YSSet ⟶ YSSet`. -/
noncomputable def bMor : YSSet.{u} ⟶ YSSet.{u} where
  app _ := TypeCat.ofHom fun x => ULift.up (YSimplex.shift x.down)
  naturality _ _ φ := by
    ext ⟨x⟩
    exact congrArg ULift.up (YSimplex.map_shift φ.unop x).symm

lemma bMor_app_injective (n : SimplexCategoryᵒᵖ) : Function.Injective (bMor.{u}.app n) := by
  intro x y h
  have hd : YSimplex.shift x.down = YSimplex.shift y.down := congrArg ULift.down h
  exact ULift.ext _ _ (YSimplex.shift_injective hd)

instance mono_fMor : Mono fMor.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y _
  rfl

instance mono_bMor : Mono bMor.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  exact bMor_app_injective n

lemma comm_sq : 𝟙 ptSSet.{u} ≫ fMor.{u} = fMor.{u} ≫ bMor.{u} := by
  ext n x
  rfl

/-- The square `(𝟙 ptSSet, fMor, fMor, bMor)` is a pullback square in `SSet`. -/
theorem sqPullback : IsPullback (𝟙 ptSSet.{u}) fMor.{u} fMor.{u} bMor.{u} := by
  refine IsPullback.of_isLimit (c := PullbackCone.mk (𝟙 ptSSet.{u}) fMor.{u} comm_sq) ?_
  refine PullbackCone.isLimitAux' _ (fun s => ?_)
  refine ⟨{ app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit), naturality := fun _ _ _ => by ext _; rfl }, ?_, ?_, ?_⟩
  · ext k z; rfl
  · ext k z
    have hcomm := congrArg (fun g => g.app k z) s.condition
    have hbz : bMor.{u}.app k (s.snd.app k z) = bMor.{u}.app k (ULift.up YSimplex.base) := hcomm.symm
    exact (bMor_app_injective k hbz).symm
  · intro m _ _
    ext k z
    rfl

/-! ### 3. Connectedness of `ptSSet` and `YSSet` -/

instance ptSSet_nonempty : ptSSet.{u}.Nonempty :=
  ⟨PUnit.unit⟩

instance ptSSet_subsingleton_pi0 : Subsingleton ptSSet.{u}.π₀ := by
  refine ⟨fun x y => ?_⟩
  induction x with
  | mk x =>
    induction y with
    | mk y =>
      cases x; cases y; rfl

instance ptSSet_isConnected : ptSSet.{u}.IsConnected :=
  SSet.IsConnected.mk

instance YSSet_nonempty : YSSet.{u}.Nonempty :=
  ⟨ULift.up YSimplex.base⟩

/-- Order-preserving edge `0 ↦ 0, 1 ↦ c` in `Fin 3`. -/
def edgeFromZero (c : Fin 3) : Fin 2 →o Fin 3 where
  toFun := ![0, c]
  monotone' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

lemma edgeFromZero_not_surj (c : Fin 3) : ¬ Function.Surjective (edgeFromZero c) := by
  intro hs
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) :=
    Fintype.card_le_of_surjective _ hs
  simp at hcard

lemma delta0_apply_zero :
    (SimplexCategory.δ (n := 0) 0).toOrderHom (0 : Fin 1) = (1 : Fin 2) := rfl

instance YSSet_subsingleton_pi0 : Subsingleton YSSet.{u}.π₀ := by
  suffices h : ∀ x : YSSet.{u}.obj (op (SimplexCategory.mk 0)),
      SSet.π₀.mk (ULift.up YSimplex.base) = SSet.π₀.mk x by
    refine ⟨fun x y => ?_⟩
    induction x with
    | mk x =>
      induction y with
      | mk y =>
        rw [← h x, ← h y]
  intro ⟨x⟩
  cases x with
  | base => rfl
  | wing n g hne hnsurj =>
    have hc : g 0 ≠ 0 := by
      rcases hne with ⟨i, hi⟩
      fin_cases i
      exact hi
    let e : YSSet.{u}.obj (op (SimplexCategory.mk 1)) :=
      ULift.up (.wing n (edgeFromZero (g 0)) ⟨1, hc⟩ (fun _ => edgeFromZero_not_surj (g 0)))
    have hsrc : YSSet.{u}.δ 1 e = ULift.up YSimplex.base := by
      apply ULift.ext
      change YSimplex.map (SimplexCategory.δ (n := 0) 1)
        (.wing n (edgeFromZero (g 0)) ⟨1, hc⟩ (fun _ => edgeFromZero_not_surj (g 0))) = .base
      simp only [YSimplex.map]
      have h0 : ¬ ∃ i : Fin 1,
          ((edgeFromZero (g 0)).comp (SimplexCategory.δ (n := 0) 1).toOrderHom) i ≠ 0 := by
        rintro ⟨i, hi⟩
        fin_cases i
        exact hi rfl
      rw [dif_neg h0]
    have htgt : YSSet.{u}.δ 0 e = ULift.up (.wing n g hne hnsurj) := by
      apply ULift.ext
      change YSimplex.map (SimplexCategory.δ (n := 0) 0)
        (.wing n (edgeFromZero (g 0)) ⟨1, hc⟩ (fun _ => edgeFromZero_not_surj (g 0))) =
        .wing n g hne hnsurj
      simp only [YSimplex.map]
      have h1 : ∃ i : Fin 1,
          ((edgeFromZero (g 0)).comp (SimplexCategory.δ (n := 0) 0).toOrderHom) i ≠ 0 := by
        refine ⟨0, ?_⟩
        change (edgeFromZero (g 0)) ((SimplexCategory.δ (n := 0) 0).toOrderHom 0) ≠ 0
        rw [delta0_apply_zero]
        exact hc
      rw [dif_pos h1]
      congr 1
      apply OrderHom.ext
      funext i
      fin_cases i
      rfl
    exact SSet.π₀.sound (SSet.Truncated.Edge.mk e hsrc htgt)

instance YSSet_isConnected : YSSet.{u}.IsConnected :=
  SSet.IsConnected.mk

/-! ### 4. Telescope colimit identifications -/

/-- Cocone identifying `colimit (tower (𝟙 ptSSet))` with `ptSSet`. -/
def ptCocone : Cocone (OMA.S_mo_326644.tower (𝟙 ptSSet.{u})) where
  pt := ptSSet.{u}
  ι := {
    app := fun _ => 𝟙 ptSSet.{u}
    naturality := fun _ _ _ => by
      ext k x
      rfl
  }

/-- `ptCocone` is a colimit cocone. -/
def isColimitPtCocone : IsColimit ptCocone.{u} where
  desc s := s.ι.app 0
  fac s k := by
    have h := s.w (homOfLE (Nat.zero_le k))
    apply NatTrans.ext
    funext m
    ext x
    have h1 := congrArg (fun g => g.app m x) h
    have hx : ((OMA.S_mo_326644.tower (𝟙 ptSSet.{u})).map (homOfLE (Nat.zero_le k))).app m x = x := by
      rfl
    change (s.ι.app 0).app m x = (s.ι.app k).app m x
    rw [← h1]
    exact congrArg (fun y => (s.ι.app k).app m y) hx.symm
  uniq s m hm := by
    have h0 := hm 0
    apply NatTrans.ext
    funext n
    ext x
    exact congrArg (fun g => g.app n x) h0

/-- Cocone legs `YSSet ⟶ TSSet` sending wing `n` at stage `k` to wing `n - k`. -/
noncomputable def toTApp (k : ℕ) : YSSet.{u} ⟶ TSSet.{u} where
  app _ := TypeCat.ofHom fun x =>
    match x.down with
    | .base => ULift.up TSimplex.base
    | .wing n g hne _ => ULift.up (.wing ((n : ℤ) - (k : ℤ)) g hne)
  naturality _ _ φ := by
    ext ⟨x⟩
    cases x with
    | base => rfl
    | wing n g hne hnsurj =>
      apply ULift.ext
      change (match YSimplex.map φ.unop (.wing n g hne hnsurj) with
          | .base => ULift.up TSimplex.base
          | .wing n' g' hne' _ => ULift.up (TSimplex.wing ((n' : ℤ) - (k : ℤ)) g' hne')).down =
        TSimplex.map φ.unop (.wing ((n : ℤ) - (k : ℤ)) g hne)
      simp only [YSimplex.map, TSimplex.map]
      split_ifs <;> rfl

lemma toTApp_comm (k : ℕ) : bMor.{u} ≫ toTApp.{u} (k + 1) = toTApp.{u} k := by
  ext m ⟨x⟩
  cases x with
  | base => rfl
  | wing n g hne hnsurj =>
    change ULift.up (TSimplex.wing (((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)) g hne) =
      ULift.up (TSimplex.wing ((n : ℤ) - (k : ℤ)) g hne)
    have hsub : ((n + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by omega
    rw [hsub]

/-- Cocone identifying `colimit (tower bMor)` with `TSSet`. -/
noncomputable def TCocone : Cocone (OMA.S_mo_326644.tower bMor.{u}) where
  pt := TSSet.{u}
  ι := NatTrans.ofSequence (F := OMA.S_mo_326644.tower bMor.{u})
    (G := (Functor.const ℕ).obj TSSet.{u}) toTApp.{u} (fun k => by
      simp only [OMA.S_mo_326644.tower, Functor.ofSequence_map_homOfLE_succ,
        Functor.const_obj_map]
      exact toTApp_comm k)

lemma tower_bMor_map_apply {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (m : SimplexCategoryᵒᵖ)
    (x : YSimplex m.unop.len) :
    ((OMA.S_mo_326644.tower bMor.{u}).map (homOfLE h)).app m (ULift.up x) =
      match x with
      | .base => ULift.up YSimplex.base
      | .wing n g hne hnsurj =>
          ULift.up (.wing (n + (k₂ - k₁)) g hne (by
            intro h0
            have hn0 : n = 0 := by omega
            exact hnsurj hn0)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  induction r with
  | zero =>
    have hid : homOfLE (Nat.le_add_right k₁ 0) = 𝟙 k₁ := Subsingleton.elim _ _
    have hmap0 : (OMA.S_mo_326644.tower bMor.{u}).map (homOfLE (Nat.le_add_right k₁ 0)) =
        𝟙 ((OMA.S_mo_326644.tower bMor.{u}).obj k₁) := by
      rw [hid, CategoryTheory.Functor.map_id]
    have hmap : ((OMA.S_mo_326644.tower bMor.{u}).map (homOfLE (Nat.le_add_right k₁ 0))).app m
        (ULift.up x) = ULift.up x := by
      rw [hmap0]
      rfl
    rw [hmap]
    cases x with
    | base => rfl
    | wing n g hne hnsurj =>
      have h0 : n + (k₁ + 0 - k₁) = n := by omega
      apply ULift.ext
      dsimp only
      simp only [h0]
  | succ r ih =>
    have hsplit : homOfLE (Nat.le_add_right k₁ (r + 1)) =
        homOfLE (Nat.le_add_right k₁ r) ≫ homOfLE (Nat.le_succ (k₁ + r)) :=
      Subsingleton.elim _ _
    have hstep : (OMA.S_mo_326644.tower bMor.{u}).map (homOfLE (Nat.le_succ (k₁ + r))) =
        bMor.{u} :=
      Functor.ofSequence_map_homOfLE_succ _ (k₁ + r)
    rw [hsplit, Functor.map_comp, hstep]
    change bMor.{u}.app m (((OMA.S_mo_326644.tower bMor.{u}).map
      (homOfLE (Nat.le_add_right k₁ r))).app m (ULift.up x)) = _
    rw [ih (Nat.le_add_right k₁ r)]
    cases x with
    | base => rfl
    | wing n g hne hnsurj =>
      change ULift.up (YSimplex.wing (n + (k₁ + r - k₁) + 1) g hne _) =
        ULift.up (YSimplex.wing (n + (k₁ + (r + 1) - k₁)) g hne _)
      have heq : n + (k₁ + r - k₁) + 1 = n + (k₁ + (r + 1) - k₁) := by omega
      simp only [heq]

/-- `TCocone` is a colimit cocone for `tower bMor`. -/
noncomputable def isColimitTCocone : IsColimit TCocone.{u} := by
  refine evaluationJointlyReflectsColimits TCocone.{u} (fun m => ?_)
  refine {
    desc := fun s => TypeCat.ofHom fun x =>
      match x.down with
      | .base => s.ι.app 0 (ULift.up YSimplex.base)
      | .wing d g hne =>
          let k : ℕ := Int.toNat (max 0 (1 - d))
          let n : ℕ := Int.toNat (d + (k : ℤ))
          s.ι.app k (ULift.up (.wing n g hne (by intro h0; omega)))
    fac := fun s k => by
      ext ⟨x⟩
      cases x with
      | base =>
        have h0 := congrArg (fun f => f (ULift.up YSimplex.base)) (s.w (homOfLE (Nat.zero_le k)))
        have hmap := tower_bMor_map_apply.{u} (Nat.zero_le k) m .base
        change s.ι.app 0 (ULift.up YSimplex.base) = s.ι.app k (ULift.up YSimplex.base)
        change s.ι.app k (((OMA.S_mo_326644.tower bMor.{u}).map (homOfLE (Nat.zero_le k))).app m
          (ULift.up YSimplex.base)) = s.ι.app 0 (ULift.up YSimplex.base) at h0
        rw [hmap] at h0
        exact h0.symm
      | wing n g hne hnsurj =>
        set d : ℤ := (n : ℤ) - (k : ℤ)
        set k' : ℕ := Int.toNat (max 0 (1 - d))
        set n' : ℕ := Int.toNat (d + (k' : ℤ))
        have hn'pos : n' ≠ 0 := by omega
        change s.ι.app k' (ULift.up (.wing n' g hne (fun h0 => absurd h0 hn'pos))) =
          s.ι.app k (ULift.up (.wing n g hne hnsurj))
        by_cases hle : k ≤ k'
        · have hw := congrArg (fun f => f (ULift.up (.wing n g hne hnsurj))) (s.w (homOfLE hle))
          have hmap := tower_bMor_map_apply.{u} hle m (.wing n g hne hnsurj)
          change s.ι.app k' (((OMA.S_mo_326644.tower bMor.{u}).map (homOfLE hle)).app m
            (ULift.up (.wing n g hne hnsurj))) = s.ι.app k (ULift.up (.wing n g hne hnsurj)) at hw
          rw [hmap] at hw
          have hneq : n + (k' - k) = n' := by omega
          simpa only [hneq] using hw
        · have hle' : k' ≤ k := by omega
          have hw := congrArg (fun f => f (ULift.up (.wing n' g hne (fun h0 => absurd h0 hn'pos))))
            (s.w (homOfLE hle'))
          have hmap := tower_bMor_map_apply.{u} hle' m
            (.wing n' g hne (fun h0 => absurd h0 hn'pos))
          change s.ι.app k (((OMA.S_mo_326644.tower bMor.{u}).map (homOfLE hle')).app m
            (ULift.up (.wing n' g hne (fun h0 => absurd h0 hn'pos)))) =
            s.ι.app k' (ULift.up (.wing n' g hne (fun h0 => absurd h0 hn'pos))) at hw
          rw [hmap] at hw
          have hneq : n' + (k - k') = n := by omega
          simpa only [hneq] using hw.symm
    uniq := fun s g hg => by
      ext ⟨x⟩
      cases x with
      | base =>
        have h0 := congrArg (fun f => f (ULift.up YSimplex.base)) (hg 0)
        exact h0
      | wing d g0 hne =>
        set k : ℕ := Int.toNat (max 0 (1 - d))
        set n : ℕ := Int.toNat (d + (k : ℤ))
        have hnpos : n ≠ 0 := by omega
        have hk := congrArg (fun f => f (ULift.up (.wing n g0 hne (fun h0 => absurd h0 hnpos))))
          (hg k)
        have hhd : (n : ℤ) - (k : ℤ) = d := by omega
        have hι : (TCocone.{u}.ι.app k).app m
            (ULift.up (.wing n g0 hne (fun h0 => absurd h0 hnpos))) =
            ULift.up (.wing d g0 hne) := by
          change ULift.up (TSimplex.wing ((n : ℤ) - (k : ℤ)) g0 hne) = ULift.up (.wing d g0 hne)
          rw [hhd]
        change g ((TCocone.{u}.ι.app k).app m
            (ULift.up (.wing n g0 hne (fun h0 => absurd h0 hnpos)))) =
          s.ι.app k (ULift.up (.wing n g0 hne (fun h0 => absurd h0 hnpos))) at hk
        rw [hι] at hk
        exact hk
  }

/-! ### 5. Functoriality of `realizationMap` and contractibility of `Realization TSSet` -/

lemma realizationMap_id (Z : SSet.{u}) :
    OMA.S_mo_326644.realizationMap (𝟙 Z) = ContinuousMap.id _ := by
  ext y
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨n, s⟩, t⟩
    rfl

lemma realizationMap_comp {Z₁ Z₂ Z₃ : SSet.{u}} (g : Z₁ ⟶ Z₂) (h : Z₂ ⟶ Z₃) :
    OMA.S_mo_326644.realizationMap (g ≫ h) =
      (OMA.S_mo_326644.realizationMap h).comp (OMA.S_mo_326644.realizationMap g) := by
  ext y
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨n, s⟩, t⟩
    rfl

/-- A simplicial isomorphism induces a homeomorphism on geometric realizations. -/
noncomputable def realizationHomeo {Z₁ Z₂ : SSet.{u}} (e : Z₁ ≅ Z₂) :
    OMA.S_mo_326644.Realization Z₁ ≃ₜ OMA.S_mo_326644.Realization Z₂ where
  toFun := OMA.S_mo_326644.realizationMap e.hom
  invFun := OMA.S_mo_326644.realizationMap e.inv
  left_inv x := by
    have h := congrArg (fun f => f x) (realizationMap_comp e.hom e.inv).symm
    simpa [realizationMap_id] using h
  right_inv y := by
    have h := congrArg (fun f => f y) (realizationMap_comp e.inv e.hom).symm
    simpa [realizationMap_id] using h
  continuous_toFun := (OMA.S_mo_326644.realizationMap e.hom).continuous
  continuous_invFun := (OMA.S_mo_326644.realizationMap e.inv).continuous

/-- `WeakHomotopyEquivalence` is invariant under pre- and post-composition with homeomorphisms. -/
lemma weakHomotopyEquivalence_of_homeo {A A' B B' : Type*}
    [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B] [TopologicalSpace B']
    (eA : A ≃ₜ A') (eB : B ≃ₜ B')
    (g : C(A, B)) (g' : C(A', B'))
    (hcomm : ∀ x, eB (g x) = g' (eA x))
    (hg' : OMA.S_mo_326644.WeakHomotopyEquivalence g') :
    OMA.S_mo_326644.WeakHomotopyEquivalence g := by
  rcases hg' with ⟨hsurj0, hinj0, hpi⟩
  have hcomm_inv : ∀ y, g (eA.symm y) = eB.symm (g' y) := by
    intro y
    apply eB.injective
    rw [eB.apply_symm_apply, hcomm, eA.apply_symm_apply]
  let eAC : C(A, A') := ⟨eA, eA.continuous⟩
  let eBC : C(B, B') := ⟨eB, eB.continuous⟩
  let eACinv : C(A', A) := ⟨eA.symm, eA.symm.continuous⟩
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rcases hsurj0 (eB y) with ⟨x', hx'⟩
    refine ⟨eA.symm x', ?_⟩
    have hj := hx'.map eB.symm.continuous
    simpa [hcomm_inv] using hj
  · intro x₁ x₂ h
    have hj := h.map eB.continuous
    rw [hcomm x₁, hcomm x₂] at hj
    have h' := hinj0 (eA x₁) (eA x₂) hj
    simpa using h'.map eA.symm.continuous
  · intro n x
    rcases hpi n (eA x) with ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · intro p q hpq
      let p' : GenLoop (Fin (n + 1)) A' (eA x) :=
        OMA.S_mo_326644.mapLoop eAC p
      let q' : GenLoop (Fin (n + 1)) A' (eA x) :=
        OMA.S_mo_326644.mapLoop eAC q
      have hhom' : GenLoop.Homotopic (OMA.S_mo_326644.mapLoop g' p')
          (OMA.S_mo_326644.mapLoop g' q') := by
        rcases hpq with ⟨H⟩
        refine ⟨{
          toFun := fun st => eB (H st)
          continuous_toFun := eB.continuous.comp H.continuous
          map_zero_left := fun t => by
            change eB (H (0, t)) = g' (eA (p t))
            have h0 : H (0, t) = g (p t) := H.map_zero_left t
            rw [h0]
            exact hcomm (p t)
          map_one_left := fun t => by
            change eB (H (1, t)) = g' (eA (q t))
            have h1 : H (1, t) = g (q t) := H.map_one_left t
            rw [h1]
            exact hcomm (q t)
          prop' := fun s t ht => by
            change eB (H (s, t)) = g' (eA (p t))
            have hp : H (s, t) = g (p t) := H.prop' s t ht
            rw [hp]
            exact hcomm (p t)
        }⟩
      rcases hinj p' q' hhom' with ⟨K⟩
      refine ⟨{
        toFun := fun st => eA.symm (K st)
        continuous_toFun := eA.symm.continuous.comp K.continuous
        map_zero_left := fun t => by
          change eA.symm (K (0, t)) = p t
          have h0 : K (0, t) = eA (p t) := K.map_zero_left t
          rw [h0]
          exact eA.symm_apply_apply (p t)
        map_one_left := fun t => by
          change eA.symm (K (1, t)) = q t
          have h1 : K (1, t) = eA (q t) := K.map_one_left t
          rw [h1]
          exact eA.symm_apply_apply (q t)
        prop' := fun s t ht => by
          change eA.symm (K (s, t)) = p t
          have hp : K (s, t) = eA (p t) := K.prop' s t ht
          rw [hp]
          exact eA.symm_apply_apply (p t)
      }⟩
    · intro q
      let q' : GenLoop (Fin (n + 1)) B' (g' (eA x)) :=
        ⟨eBC.comp q.1, fun t ht => by
          change eB (q t) = g' (eA x)
          have hq : q t = g x := q.2 t ht
          rw [hq, hcomm x]⟩
      rcases hsurj q' with ⟨p', ⟨K⟩⟩
      let p : GenLoop (Fin (n + 1)) A x :=
        ⟨eACinv.comp p'.1, fun t ht => by
          change eA.symm (p' t) = x
          have hp : p' t = eA x := p'.2 t ht
          rw [hp, eA.symm_apply_apply]⟩
      refine ⟨p, ⟨{
        toFun := fun st => eB.symm (K st)
        continuous_toFun := eB.symm.continuous.comp K.continuous
        map_zero_left := fun t => by
          change eB.symm (K (0, t)) = g (eA.symm (p' t))
          have h0 : K (0, t) = g' (p' t) := K.map_zero_left t
          rw [h0]
          exact (hcomm_inv (p' t)).symm
        map_one_left := fun t => by
          change eB.symm (K (1, t)) = q t
          have h1 : K (1, t) = eB (q t) := K.map_one_left t
          rw [h1]
          exact eB.symm_apply_apply (q t)
        prop' := fun s t ht => by
          change eB.symm (K (s, t)) = g (eA.symm (p' t))
          have hp : K (s, t) = g' (p' t) := K.prop' s t ht
          rw [hp]
          exact (hcomm_inv (p' t)).symm
      }⟩⟩

/-- Unique vertex of `stdSimplex ℝ (Fin 1)`. -/
def stdSimplex0Pt : ↥(stdSimplex ℝ (Fin 1)) :=
  ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

lemma stdSimplex0_eq (t : ↥(stdSimplex ℝ (Fin 1))) : t = stdSimplex0Pt := by
  ext i
  fin_cases i
  have h := t.2.2
  simp only [Fin.sum_univ_one] at h
  exact h

/-- Vertex `0` of `stdSimplex ℝ (Fin 3)`. -/
def v0Simplex : ↥(stdSimplex ℝ (Fin 3)) :=
  ⟨fun i => if i = 0 then 1 else 0,
    fun i => by dsimp only; split_ifs <;> norm_num,
    by simp⟩

/-- Constant `0` morphism `[m] ⟶ [0]`. -/
def toZero (m : ℕ) : SimplexCategory.mk m ⟶ SimplexCategory.mk 0 :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

/-- Vertex `0` inclusion `[0] ⟶ [2]`. -/
def zeroToTwo : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 2 :=
  SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩

lemma stdSimplex_map_comp_apply {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β) (g : β → γ) (t : ↥(stdSimplex ℝ α)) :
    stdSimplex.map (g ∘ f) t = stdSimplex.map g (stdSimplex.map f t) := by
  classical
  apply Subtype.ext
  funext c
  change (FunOnFinite.linearMap ℝ ℝ (g ∘ f)) t.1 c =
    (FunOnFinite.linearMap ℝ ℝ g) ((FunOnFinite.linearMap ℝ ℝ f) t.1) c
  simp only [FunOnFinite.linearMap_apply_apply, Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun a => g (f a) = c))
    (t := Finset.univ.filter (fun b => g b = c))
    (g := f)
    (fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ha)]
  refine Finset.sum_congr rfl fun b hb => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  constructor
  · rintro ⟨_, rfl⟩; rfl
  · rintro rfl; exact ⟨hb, rfl⟩

lemma stdSimplex_map_const_zero {m : ℕ} (t : ↥(stdSimplex ℝ (Fin (m + 1)))) :
    stdSimplex.map (fun _ : Fin (m + 1) => (0 : Fin 3)) t = v0Simplex := by
  classical
  apply Subtype.ext
  funext i
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (m + 1) => (0 : Fin 3))) t.1 i =
    (if i = 0 then (1 : ℝ) else 0)
  rw [FunOnFinite.linearMap_apply_apply]
  fin_cases i
  · simp [t.2.2]
  · simp
  · simp

/-- Straight-line contraction of `Δ²` toward vertex `0`. -/
def contractDelta2 (s : I) (u : ↥(stdSimplex ℝ (Fin 3))) : ↥(stdSimplex ℝ (Fin 3)) :=
  ⟨fun i => (1 - (s : ℝ)) * u.1 i + if i = 0 then (s : ℝ) else 0,
    fun i => by
      dsimp only
      have hs0 : (0 : ℝ) ≤ s := s.2.1
      have hs1 : (0 : ℝ) ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
      have hu : 0 ≤ u.1 i := u.2.1 i
      split_ifs <;> positivity,
    by
      have hsum : u.1 0 + u.1 1 + u.1 2 = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using u.2.2
      rw [Fin.sum_univ_three]
      have h10 : ((1 : Fin 3) ≠ 0) := by decide
      have h20 : ((2 : Fin 3) ≠ 0) := by decide
      simp only [Fin.isValue, ↓reduceIte, if_neg h10, if_neg h20, add_zero]
      calc (1 - (s : ℝ)) * u.1 0 + (s : ℝ) + (1 - (s : ℝ)) * u.1 1 + (1 - (s : ℝ)) * u.1 2
          = (1 - (s : ℝ)) * (u.1 0 + u.1 1 + u.1 2) + (s : ℝ) := by ring
        _ = 1 := by rw [hsum]; ring⟩

lemma continuous_contractDelta2 : Continuous (Function.uncurry contractDelta2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  have h1 : Continuous (fun p : I × ↥(stdSimplex ℝ (Fin 3)) => (1 - (p.1 : ℝ)) * p.2.1 i) :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  have h2 : Continuous (fun p : I × ↥(stdSimplex ℝ (Fin 3)) => if i = 0 then (p.1 : ℝ) else 0) := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte]
      exact continuous_subtype_val.comp continuous_fst
    · simp only [hi, ↓reduceIte]
      exact continuous_const
  exact h1.add h2

lemma contractDelta2_zero (u : ↥(stdSimplex ℝ (Fin 3))) : contractDelta2 0 u = u := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [contractDelta2]

lemma contractDelta2_one (u : ↥(stdSimplex ℝ (Fin 3))) : contractDelta2 1 u = v0Simplex := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [contractDelta2, v0Simplex]

lemma contractDelta2_v0 (s : I) : contractDelta2 s v0Simplex = v0Simplex := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [contractDelta2, v0Simplex]

/-- Basepoint of `Realization ptSSet`. -/
def x0Pt : OMA.S_mo_326644.Realization ptSSet.{u} :=
  Quot.mk (OMA.S_mo_326644.Glue ptSSet.{u}) ⟨⟨0, PUnit.unit⟩, stdSimplex0Pt⟩

lemma realization_ptSSet_eq_x0 (y : OMA.S_mo_326644.Realization ptSSet.{u}) : y = x0Pt.{u} := by
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨m, u⟩, t⟩
    cases u
    have hglue := OMA.S_mo_326644.Glue.identify (X := ptSSet.{u}) (toZero m) PUnit.unit t
    have hq : Quot.mk (OMA.S_mo_326644.Glue ptSSet.{u}) ⟨⟨m, PUnit.unit⟩, t⟩ =
        Quot.mk (OMA.S_mo_326644.Glue ptSSet.{u})
          ⟨⟨0, PUnit.unit⟩, stdSimplex.map (toZero m).toOrderHom t⟩ :=
      Quot.sound hglue
    rw [hq, stdSimplex0_eq (stdSimplex.map (toZero m).toOrderHom t)]
    rfl

/-- Basepoint of `Realization TSSet`. -/
def x0T : OMA.S_mo_326644.Realization TSSet.{u} :=
  Quot.mk (OMA.S_mo_326644.Glue TSSet.{u}) ⟨⟨0, ULift.up TSimplex.base⟩, stdSimplex0Pt⟩

/-- The canonical non-degenerate 2-simplex in wing `d` of `TSSet`. -/
def idWing (d : ℤ) : TSSet.{u}.obj (op (SimplexCategory.mk 2)) :=
  ULift.up (.wing d OrderHom.id ⟨1, by decide⟩)

lemma wing_v0_eq_x0T (d : ℤ) :
    Quot.mk (OMA.S_mo_326644.Glue TSSet.{u}) ⟨⟨2, idWing.{u} d⟩, v0Simplex⟩ = x0T.{u} := by
  have hmap : TSSet.{u}.map zeroToTwo.op (idWing.{u} d) = ULift.up TSimplex.base := by
    apply ULift.ext
    change TSimplex.map zeroToTwo (.wing d OrderHom.id ⟨1, by decide⟩) = .base
    simp only [TSimplex.map]
    have h0 : ¬ ∃ i : Fin 1, (OrderHom.id.comp zeroToTwo.toOrderHom) i ≠ 0 := by
      rintro ⟨i, hi⟩
      exact hi rfl
    rw [dif_neg h0]
  have hv : stdSimplex.map zeroToTwo.toOrderHom stdSimplex0Pt = v0Simplex :=
    stdSimplex_map_const_zero stdSimplex0Pt
  have hglue := OMA.S_mo_326644.Glue.identify (X := TSSet.{u}) zeroToTwo (idWing.{u} d) stdSimplex0Pt
  rw [hmap, hv] at hglue
  exact (Quot.sound hglue).symm

lemma base_eq_x0T (m : ℕ) (t : ↥(stdSimplex ℝ (Fin (m + 1)))) :
    Quot.mk (OMA.S_mo_326644.Glue TSSet.{u}) ⟨⟨m, ULift.up TSimplex.base⟩, t⟩ = x0T.{u} := by
  have hglue := OMA.S_mo_326644.Glue.identify (X := TSSet.{u}) (toZero m) (ULift.up TSimplex.base) t
  have hq := Quot.sound hglue
  rw [stdSimplex0_eq (stdSimplex.map (toZero m).toOrderHom t)] at hq
  exact hq

lemma continuous_stdSimplex_map {α β : Type*} [Fintype α] [Fintype β] (f : α → β) :
    Continuous (stdSimplex.map (S := ℝ) f) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun b => ?_
  change Continuous fun t : ↥(stdSimplex ℝ α) =>
    (FunOnFinite.linearMap ℝ ℝ f) t.1 b
  classical
  simp only [FunOnFinite.linearMap_apply_apply]
  refine continuous_finsetSum _ fun a _ => ?_
  exact (continuous_apply a).comp continuous_subtype_val

/-- Curried contraction map on `SimplexPoints TSSet`. -/
noncomputable def contractTOnPts :
    OMA.S_mo_326644.SimplexPoints TSSet.{u} → C(I, OMA.S_mo_326644.Realization TSSet.{u})
  | ⟨⟨_, ULift.up .base⟩, _⟩ => ContinuousMap.const I x0T.{u}
  | ⟨⟨_, ULift.up (.wing d g _)⟩, t⟩ =>
      ⟨fun s => Quot.mk (OMA.S_mo_326644.Glue TSSet.{u})
          ⟨⟨2, idWing.{u} d⟩, contractDelta2 s (stdSimplex.map g t)⟩,
        continuous_quot_mk.comp (continuous_sigmaMk.comp
          (continuous_contractDelta2.comp (continuous_id.prodMk continuous_const)))⟩

lemma contractTOnPts_respects_glue (a b : OMA.S_mo_326644.SimplexPoints TSSet.{u})
    (h : OMA.S_mo_326644.Glue TSSet.{u} a b) :
    contractTOnPts a = contractTOnPts b := by
  cases h with
  | identify φ τ t =>
    rcases τ with ⟨τ⟩
    cases τ with
    | base => rfl
    | wing d g hne =>
      change contractTOnPts ⟨⟨_, ULift.up (TSimplex.map φ (.wing d g hne))⟩, t⟩ =
        contractTOnPts ⟨⟨_, ULift.up (.wing d g hne)⟩, stdSimplex.map φ.toOrderHom t⟩
      simp only [TSimplex.map]
      by_cases h1 : ∃ i, (g.comp φ.toOrderHom) i ≠ 0
      · rw [dif_pos h1]
        ext s
        simp only [contractTOnPts, ContinuousMap.coe_mk]
        congr 2
        have hcomp : stdSimplex.map (g.comp φ.toOrderHom : Fin _ → Fin 3) t =
            stdSimplex.map g (stdSimplex.map φ.toOrderHom t) :=
          stdSimplex_map_comp_apply φ.toOrderHom g t
        exact congrArg (contractDelta2 s) hcomp
      · rw [dif_neg h1]
        ext s
        simp only [contractTOnPts, ContinuousMap.const_apply, ContinuousMap.coe_mk]
        have hcomp : (g.comp φ.toOrderHom : Fin _ → Fin 3) = fun _ => 0 := by
          funext i
          by_contra hne0
          exact h1 ⟨i, hne0⟩
        have hmap : stdSimplex.map g (stdSimplex.map φ.toOrderHom t) = v0Simplex := by
          rw [← stdSimplex_map_comp_apply φ.toOrderHom g t]
          change stdSimplex.map (g.comp φ.toOrderHom : Fin _ → Fin 3) t = v0Simplex
          rw [hcomp]
          exact stdSimplex_map_const_zero t
        rw [hmap, contractDelta2_v0, wing_v0_eq_x0T]

/-- Curried continuous contraction `Realization TSSet → C(I, Realization TSSet)`. -/
noncomputable def contractTCurry :
    C(OMA.S_mo_326644.Realization TSSet.{u}, C(I, OMA.S_mo_326644.Realization TSSet.{u})) := by
  refine ⟨Quot.lift contractTOnPts contractTOnPts_respects_glue, continuous_quot_lift _ ?_⟩
  apply continuous_sigma
  rintro ⟨m, ⟨x⟩⟩
  cases x with
  | base =>
    exact continuous_const
  | wing d g hne =>
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hcont : Continuous (fun p : ↥(stdSimplex ℝ (Fin (m + 1))) × I =>
        contractDelta2 p.2 (stdSimplex.map g p.1)) :=
      continuous_contractDelta2.comp (continuous_snd.prodMk
        ((continuous_stdSimplex_map g).comp continuous_fst))
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp hcont)

/-- Jointly continuous basepoint-preserving contraction of `Realization TSSet` onto `x0T`. -/
noncomputable def contractT :
    C(I × OMA.S_mo_326644.Realization TSSet.{u}, OMA.S_mo_326644.Realization TSSet.{u}) :=
  ⟨fun p => contractTCurry p.2 p.1,
    continuous_eval.comp ((contractTCurry.continuous.comp continuous_snd).prodMk continuous_fst)⟩

lemma contractT_zero (y : OMA.S_mo_326644.Realization TSSet.{u}) : contractT (0, y) = y := by
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨m, ⟨x⟩⟩, t⟩
    cases x with
    | base =>
      exact (base_eq_x0T m t).symm
    | wing d g hne =>
      change Quot.mk (OMA.S_mo_326644.Glue TSSet.{u})
          ⟨⟨2, idWing.{u} d⟩, contractDelta2 0 (stdSimplex.map g t)⟩ =
        Quot.mk (OMA.S_mo_326644.Glue TSSet.{u}) ⟨⟨m, ULift.up (.wing d g hne)⟩, t⟩
      rw [contractDelta2_zero]
      let φ : SimplexCategory.mk m ⟶ SimplexCategory.mk 2 := SimplexCategory.Hom.mk g
      have hmap : TSSet.{u}.map φ.op (idWing.{u} d) = ULift.up (.wing d g hne) := by
        apply ULift.ext
        change TSimplex.map φ (.wing d OrderHom.id ⟨1, by decide⟩) = .wing d g hne
        simp only [TSimplex.map]
        have h' : ∃ i, (OrderHom.id.comp φ.toOrderHom) i ≠ 0 := hne
        rw [dif_pos h']
        rfl
      have hglue := OMA.S_mo_326644.Glue.identify (X := TSSet.{u}) φ (idWing.{u} d) t
      rw [hmap] at hglue
      exact (Quot.sound hglue).symm

lemma contractT_one (y : OMA.S_mo_326644.Realization TSSet.{u}) : contractT (1, y) = x0T.{u} := by
  induction y using Quot.ind with
  | _ p =>
    rcases p with ⟨⟨m, ⟨x⟩⟩, t⟩
    cases x with
    | base => rfl
    | wing d g hne =>
      change Quot.mk (OMA.S_mo_326644.Glue TSSet.{u})
          ⟨⟨2, idWing.{u} d⟩, contractDelta2 1 (stdSimplex.map g t)⟩ = x0T.{u}
      rw [contractDelta2_one]
      exact wing_v0_eq_x0T d

lemma contractT_x0 (s : I) : contractT (s, x0T.{u}) = x0T.{u} := rfl

lemma realizationMap_fTMor_eq_x0T (x : OMA.S_mo_326644.Realization ptSSet.{u}) :
    OMA.S_mo_326644.realizationMap fTMor.{u} x = x0T.{u} := by
  rw [realization_ptSSet_eq_x0 x]
  rfl

/-- `realizationMap fTMor` is a weak homotopy equivalence. -/
lemma weakHomotopyEquivalence_fTMor :
    OMA.S_mo_326644.WeakHomotopyEquivalence (OMA.S_mo_326644.realizationMap fTMor.{u}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    refine ⟨x0Pt.{u}, ⟨{
      toFun := fun s => contractT (unitInterval.symm s, y)
      continuous_toFun := contractT.continuous.comp
        (unitInterval.continuous_symm.prodMk continuous_const)
      source' := by
        rw [unitInterval.symm_zero, contractT_one, realizationMap_fTMor_eq_x0T]
      target' := by
        rw [unitInterval.symm_one, contractT_zero]
    }⟩⟩
  · intro x₁ x₂ _
    rw [realization_ptSSet_eq_x0 x₁, realization_ptSSet_eq_x0 x₂]
  · intro n x
    refine ⟨?_, ?_⟩
    · intro p q _
      have hpq : p = q := by
        ext t
        rw [realization_ptSSet_eq_x0 (p t), realization_ptSSet_eq_x0 (q t)]
      rw [hpq]
    · intro q
      let p : GenLoop (Fin (n + 1)) (OMA.S_mo_326644.Realization ptSSet.{u}) x :=
        ⟨ContinuousMap.const _ x, fun _ _ => rfl⟩
      have hfx : OMA.S_mo_326644.realizationMap fTMor.{u} x = x0T.{u} :=
        realizationMap_fTMor_eq_x0T x
      refine ⟨p, ⟨{
        toFun := fun st => contractT (unitInterval.symm st.1, q st.2)
        continuous_toFun := contractT.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk (q.1.continuous.comp continuous_snd))
        map_zero_left := fun t => by
          change contractT (unitInterval.symm 0, q t) = OMA.S_mo_326644.realizationMap fTMor.{u} x
          rw [unitInterval.symm_zero, contractT_one, hfx]
        map_one_left := fun t => by
          change contractT (unitInterval.symm 1, q t) = q t
          rw [unitInterval.symm_one, contractT_zero]
        prop' := fun s t ht => by
          change contractT (unitInterval.symm s, q t) = OMA.S_mo_326644.realizationMap fTMor.{u} x
          have hq : q t = OMA.S_mo_326644.realizationMap fTMor.{u} x := q.2 t ht
          rw [hq, hfx, contractT_x0]
      }⟩⟩

/-- `realizationMap (towerMap fMor comm_sq)` is a weak homotopy equivalence. -/
lemma weakHomotopyEquivalence_towerMap :
    OMA.S_mo_326644.WeakHomotopyEquivalence
      (OMA.S_mo_326644.realizationMap (OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w)) := by
  let eX : colimit (OMA.S_mo_326644.tower (𝟙 ptSSet.{u})) ≅ ptSSet.{u} :=
    colimit.isoColimitCocone ⟨ptCocone.{u}, isColimitPtCocone.{u}⟩
  let eT : colimit (OMA.S_mo_326644.tower bMor.{u}) ≅ TSSet.{u} :=
    colimit.isoColimitCocone ⟨TCocone.{u}, isColimitTCocone.{u}⟩
  have hcomm_mor :
      OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w ≫ eT.hom = eX.hom ≫ fTMor.{u} := by
    apply colimit.hom_ext
    intro k
    have h1 : colimit.ι (OMA.S_mo_326644.tower (𝟙 ptSSet.{u})) k ≫
        (OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w ≫ eT.hom) =
        fMor.{u} ≫ TCocone.{u}.ι.app k := by
      rw [← Category.assoc, OMA.S_mo_326644.towerMap, ι_colimMap, Category.assoc]
      have hιT : colimit.ι (OMA.S_mo_326644.tower bMor.{u}) k ≫ eT.hom = TCocone.{u}.ι.app k :=
        colimit.isoColimitCocone_ι_hom ⟨TCocone.{u}, isColimitTCocone.{u}⟩ k
      exact congrArg (fMor.{u} ≫ ·) hιT
    have h2 : colimit.ι (OMA.S_mo_326644.tower (𝟙 ptSSet.{u})) k ≫
        (eX.hom ≫ fTMor.{u}) = ptCocone.{u}.ι.app k ≫ fTMor.{u} := by
      rw [← Category.assoc]
      have hιX : colimit.ι (OMA.S_mo_326644.tower (𝟙 ptSSet.{u})) k ≫ eX.hom =
          ptCocone.{u}.ι.app k :=
        colimit.isoColimitCocone_ι_hom ⟨ptCocone.{u}, isColimitPtCocone.{u}⟩ k
      exact congrArg (· ≫ fTMor.{u}) hιX
    rw [h1, h2]
    ext m x
    rfl
  refine weakHomotopyEquivalence_of_homeo
    (realizationHomeo eX) (realizationHomeo eT)
    (OMA.S_mo_326644.realizationMap (OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w))
    (OMA.S_mo_326644.realizationMap fTMor.{u})
    ?_ weakHomotopyEquivalence_fTMor
  intro x
  have h1 : (OMA.S_mo_326644.realizationMap eT.hom)
      ((OMA.S_mo_326644.realizationMap (OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w)) x) =
      (OMA.S_mo_326644.realizationMap (OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w ≫ eT.hom)) x :=
    (congrArg (fun g => g x) (realizationMap_comp
      (OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w) eT.hom)).symm
  have h2 : (OMA.S_mo_326644.realizationMap fTMor.{u})
      ((OMA.S_mo_326644.realizationMap eX.hom) x) =
      (OMA.S_mo_326644.realizationMap (eX.hom ≫ fTMor.{u})) x :=
    (congrArg (fun g => g x) (realizationMap_comp eX.hom fTMor.{u})).symm
  change (OMA.S_mo_326644.realizationMap eT.hom)
      ((OMA.S_mo_326644.realizationMap (OMA.S_mo_326644.towerMap fMor.{u} sqPullback.w)) x) =
    (OMA.S_mo_326644.realizationMap fTMor.{u}) ((OMA.S_mo_326644.realizationMap eX.hom) x)
  rw [h1, h2, hcomm_mor]

/-! ### 6. Homology obstruction in degree 1 -/

abbrev Coeff : ModuleCat.{u} ℤ := ModuleCat.of ℤ (ULift.{u} ℤ)

/-- `H₁(ptSSet; ℤ) = 0` because `d₂ : C₂(ptSSet) ⟶ C₁(ptSSet)` is a split epimorphism. -/
lemma isZero_homology_ptSSet_one : IsZero (ptSSet.{u}.homology Coeff.{u} 1) := by
  let u2 : ptSSet.{u}.obj (op (SimplexCategory.mk 2)) := PUnit.unit
  let u1 : ptSSet.{u}.obj (op (SimplexCategory.mk 1)) := PUnit.unit
  let sec0 : (ptSSet.{u}.chainComplex Coeff.{u}).X 1 ⟶ (ptSSet.{u}.chainComplex Coeff.{u}).X 2 :=
    Sigma.desc (fun _ => ptSSet.{u}.ιChainComplex u2)
  have hsec0 : sec0 ≫ (ptSSet.{u}.chainComplex Coeff.{u}).d 2 1 =
      𝟙 ((ptSSet.{u}.chainComplex Coeff.{u}).X 1) := by
    apply SSet.chainComplex_hom_ext
    intro x
    cases x
    rw [Category.comp_id, ← Category.assoc]
    have hsi : ptSSet.{u}.ιChainComplex u1 ≫ sec0 = ptSSet.{u}.ιChainComplex u2 :=
      Sigma.ι_desc _ _
    rw [hsi, SSet.ιChainComplex_d]
    have hδ : ∀ i : Fin 3, ptSSet.{u}.δ i u2 = u1 := fun _ => rfl
    simp [Fin.sum_univ_three, hδ]
    rfl
  let S := (ptSSet.{u}.chainComplex Coeff.{u}).sc' 2 1 0
  let sec : S.X₂ ⟶ S.X₁ := sec0
  have hsec : sec ≫ S.f = 𝟙 S.X₂ := hsec0
  have hsplit : (S.iCycles ≫ sec) ≫ S.toCycles = 𝟙 S.cycles := by
    rw [← cancel_mono S.iCycles, Category.id_comp, Category.assoc, ShortComplex.toCycles_i,
      Category.assoc, hsec, Category.comp_id]
  have hpi : S.homologyπ = 0 := by
    calc S.homologyπ = 𝟙 S.cycles ≫ S.homologyπ := (Category.id_comp _).symm
      _ = ((S.iCycles ≫ sec) ≫ S.toCycles) ≫ S.homologyπ := by rw [hsplit]
      _ = (S.iCycles ≫ sec) ≫ (S.toCycles ≫ S.homologyπ) := Category.assoc _ _ _
      _ = (S.iCycles ≫ sec) ≫ 0 := by rw [ShortComplex.toCycles_comp_homologyπ]
      _ = 0 := Limits.comp_zero
  have hid : 𝟙 S.homology = 0 := by
    rw [← cancel_epi S.homologyπ, Category.comp_id, Limits.comp_zero, hpi]
  have hzeroS : IsZero S.homology :=
    ⟨fun Y => ⟨⟨⟨0⟩, fun f => by
        have h : 𝟙 S.homology ≫ f = 0 ≫ f := congrArg (· ≫ f) hid
        simpa [Category.id_comp, Limits.zero_comp] using h⟩⟩,
     fun Y => ⟨⟨⟨0⟩, fun f => by
        have h : f ≫ 𝟙 S.homology = f ≫ 0 := congrArg (f ≫ ·) hid
        simpa [Category.comp_id, Limits.comp_zero] using h⟩⟩⟩
  exact hzeroS.of_iso ((ptSSet.{u}.chainComplex Coeff.{u}).homologyIsoSc' 2 1 0 (by simp) (by simp))

/-- The three non-degenerate edges of `∂Δ²` (wing `0` of `YSSet`). -/
def ordPair (a b : Fin 3) (h : a ≤ b) : Fin 2 →o Fin 3 where
  toFun := ![a, b]
  monotone' := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

lemma ordPair_not_surj (a b : Fin 3) (h : a ≤ b) : ¬ Function.Surjective (ordPair a b h) := by
  intro hs
  have hcard : Fintype.card (Fin 3) ≤ Fintype.card (Fin 2) :=
    Fintype.card_le_of_surjective _ hs
  simp at hcard

def e01 : YSSet.{u}.obj (op (SimplexCategory.mk 1)) :=
  ULift.up (.wing 0 (ordPair 0 1 (by decide)) ⟨1, by decide⟩ (fun _ => ordPair_not_surj 0 1 _))

def e12 : YSSet.{u}.obj (op (SimplexCategory.mk 1)) :=
  ULift.up (.wing 0 (ordPair 1 2 (by decide)) ⟨0, by decide⟩ (fun _ => ordPair_not_surj 1 2 _))

def e02 : YSSet.{u}.obj (op (SimplexCategory.mk 1)) :=
  ULift.up (.wing 0 (ordPair 0 2 (by decide)) ⟨1, by decide⟩ (fun _ => ordPair_not_surj 0 2 _))

def v1 : YSSet.{u}.obj (op (SimplexCategory.mk 0)) :=
  ULift.up (.wing 0 (OrderHom.const _ 1) ⟨0, by decide⟩ (fun _ hs => by
    obtain ⟨i, hi⟩ := hs 0
    have h10 : (1 : Fin 3) = 0 := hi
    exact absurd h10 (by decide)))

def v2 : YSSet.{u}.obj (op (SimplexCategory.mk 0)) :=
  ULift.up (.wing 0 (OrderHom.const _ 2) ⟨0, by decide⟩ (fun _ hs => by
    obtain ⟨i, hi⟩ := hs 0
    have h20 : (2 : Fin 3) = 0 := hi
    exact absurd h20 (by decide)))

lemma delta_e01_0 : YSSet.{u}.δ 0 e01.{u} = v1.{u} := by
  apply ULift.ext
  change YSimplex.map (SimplexCategory.δ (n := 0) 0) e01.{u}.down = v1.{u}.down
  simp only [e01, v1, YSimplex.map]
  have h : ∃ i : Fin 1,
      ((ordPair 0 1 (by decide)).comp (SimplexCategory.δ (n := 0) 0).toOrderHom) i ≠ 0 :=
    ⟨0, by decide⟩
  rw [dif_pos h]
  congr 1; apply OrderHom.ext; funext i; fin_cases i; rfl

lemma delta_e01_1 : YSSet.{u}.δ 1 e01.{u} = ULift.up YSimplex.base := by
  apply ULift.ext
  change YSimplex.map (SimplexCategory.δ (n := 0) 1) e01.{u}.down = .base
  simp only [e01, YSimplex.map]
  have h : ¬ ∃ i : Fin 1,
      ((ordPair 0 1 (by decide)).comp (SimplexCategory.δ (n := 0) 1).toOrderHom) i ≠ 0 := by
    rintro ⟨i, hi⟩; fin_cases i; exact hi rfl
  rw [dif_neg h]

lemma delta_e12_0 : YSSet.{u}.δ 0 e12.{u} = v2.{u} := by
  apply ULift.ext
  change YSimplex.map (SimplexCategory.δ (n := 0) 0) e12.{u}.down = v2.{u}.down
  simp only [e12, v2, YSimplex.map]
  have h : ∃ i : Fin 1,
      ((ordPair 1 2 (by decide)).comp (SimplexCategory.δ (n := 0) 0).toOrderHom) i ≠ 0 :=
    ⟨0, by decide⟩
  rw [dif_pos h]
  congr 1; apply OrderHom.ext; funext i; fin_cases i; rfl

lemma delta_e12_1 : YSSet.{u}.δ 1 e12.{u} = v1.{u} := by
  apply ULift.ext
  change YSimplex.map (SimplexCategory.δ (n := 0) 1) e12.{u}.down = v1.{u}.down
  simp only [e12, v1, YSimplex.map]
  have h : ∃ i : Fin 1,
      ((ordPair 1 2 (by decide)).comp (SimplexCategory.δ (n := 0) 1).toOrderHom) i ≠ 0 :=
    ⟨0, by decide⟩
  rw [dif_pos h]
  congr 1; apply OrderHom.ext; funext i; fin_cases i; rfl

lemma delta_e02_0 : YSSet.{u}.δ 0 e02.{u} = v2.{u} := by
  apply ULift.ext
  change YSimplex.map (SimplexCategory.δ (n := 0) 0) e02.{u}.down = v2.{u}.down
  simp only [e02, v2, YSimplex.map]
  have h : ∃ i : Fin 1,
      ((ordPair 0 2 (by decide)).comp (SimplexCategory.δ (n := 0) 0).toOrderHom) i ≠ 0 :=
    ⟨0, by decide⟩
  rw [dif_pos h]
  congr 1; apply OrderHom.ext; funext i; fin_cases i; rfl

lemma delta_e02_1 : YSSet.{u}.δ 1 e02.{u} = ULift.up YSimplex.base := by
  apply ULift.ext
  change YSimplex.map (SimplexCategory.δ (n := 0) 1) e02.{u}.down = .base
  simp only [e02, YSimplex.map]
  have h : ¬ ∃ i : Fin 1,
      ((ordPair 0 2 (by decide)).comp (SimplexCategory.δ (n := 0) 1).toOrderHom) i ≠ 0 := by
    rintro ⟨i, hi⟩; fin_cases i; exact hi rfl
  rw [dif_neg h]

/-- Non-surjective monotone maps `Fin 3 →o Fin 3` repeat two adjacent values. -/
lemma monotone_fin3_not_surj (g : Fin 3 →o Fin 3) (hns : ¬ Function.Surjective g) :
    g 0 = g 1 ∨ g 1 = g 2 := by
  by_contra h
  push Not at h
  have h01 : g 0 < g 1 := lt_of_le_of_ne (g.monotone (by decide)) h.1
  have h12 : g 1 < g 2 := lt_of_le_of_ne (g.monotone (by decide)) h.2
  have h0 : g 0 = 0 := by omega
  have h1 : g 1 = 1 := by omega
  have h2 : g 2 = 2 := by omega
  apply hns
  intro y
  fin_cases y
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩
  · exact ⟨2, h2⟩

/-- `H₁(YSSet; ℤ) ≠ 0`, witnessed by pairing the cycle `e01 + e12 - e02` against `δ_{e02}`. -/
lemma not_isZero_homology_YSSet_one : ¬ IsZero (YSSet.{u}.homology Coeff.{u} 1) := by
  intro hzero
  classical
  let S := (YSSet.{u}.chainComplex Coeff.{u}).sc' 2 1 0
  have hzeroS : IsZero S.homology :=
    hzero.of_iso ((YSSet.{u}.chainComplex Coeff.{u}).homologyIsoSc' 2 1 0 (by simp) (by simp)).symm
  -- 1-cycle z = e01 + e12 - e02
  let z0 : Coeff.{u} ⟶ (YSSet.{u}.chainComplex Coeff.{u}).X 1 :=
    YSSet.{u}.ιChainComplex e01.{u} + YSSet.{u}.ιChainComplex e12.{u} -
      YSSet.{u}.ιChainComplex e02.{u}
  have hz0 : z0 ≫ (YSSet.{u}.chainComplex Coeff.{u}).d 1 0 = 0 := by
    have h01 : YSSet.{u}.ιChainComplex e01.{u} ≫ (YSSet.{u}.chainComplex Coeff.{u}).d 1 0 =
        YSSet.{u}.ιChainComplex v1.{u} - YSSet.{u}.ιChainComplex (ULift.up YSimplex.base) := by
      rw [SSet.ιChainComplex_d]
      simp [Fin.sum_univ_two, delta_e01_0, delta_e01_1, sub_eq_add_neg]
    have h12 : YSSet.{u}.ιChainComplex e12.{u} ≫ (YSSet.{u}.chainComplex Coeff.{u}).d 1 0 =
        YSSet.{u}.ιChainComplex v2.{u} - YSSet.{u}.ιChainComplex v1.{u} := by
      rw [SSet.ιChainComplex_d]
      simp [Fin.sum_univ_two, delta_e12_0, delta_e12_1, sub_eq_add_neg]
    have h02 : YSSet.{u}.ιChainComplex e02.{u} ≫ (YSSet.{u}.chainComplex Coeff.{u}).d 1 0 =
        YSSet.{u}.ιChainComplex v2.{u} - YSSet.{u}.ιChainComplex (ULift.up YSimplex.base) := by
      rw [SSet.ιChainComplex_d]
      simp [Fin.sum_univ_two, delta_e02_0, delta_e02_1, sub_eq_add_neg]
    simp only [z0, Preadditive.sub_comp, Preadditive.add_comp, h01, h12, h02]
    abel
  let z : Coeff.{u} ⟶ S.X₂ := z0
  have hz : z ≫ S.g = 0 := hz0
  let zClass : Coeff.{u} ⟶ S.homology := S.liftCycles z hz ≫ S.homologyπ
  -- 1-cocycle ω evaluating to 1 on e02 and 0 elsewhere
  let ω0 : (YSSet.{u}.chainComplex Coeff.{u}).X 1 ⟶ Coeff.{u} :=
    Sigma.desc (fun x : YSSet.{u}.obj (op (SimplexCategory.mk 1)) =>
      if x = e02.{u} then 𝟙 Coeff.{u} else 0)
  have hω0_eval : ∀ x : YSSet.{u}.obj (op (SimplexCategory.mk 1)),
      YSSet.{u}.ιChainComplex x ≫ ω0 = if x = e02.{u} then 𝟙 Coeff.{u} else 0 := fun x =>
    Sigma.ι_desc _ x
  have hω0_d : (YSSet.{u}.chainComplex Coeff.{u}).d 2 1 ≫ ω0 = 0 := by
    apply SSet.chainComplex_hom_ext
    intro τ
    rw [Limits.comp_zero, ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, hω0_eval]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul,
      Fin.val_two, even_two, Even.neg_pow, one_pow]
    rcases τ with ⟨τ⟩
    cases τ with
    | base =>
      have hb : (ULift.up YSimplex.base : YSSet.{u}.obj (op (SimplexCategory.mk 1))) ≠ e02.{u} := by
        intro h; cases congrArg ULift.down h
      have hδ : ∀ i : Fin 3, YSSet.{u}.δ i (ULift.up YSimplex.base) = ULift.up YSimplex.base :=
        fun _ => rfl
      simp [hδ]
      intro h
      exact absurd h hb
    | wing n g hne hnsurj =>
      by_cases hn : n = 0
      · subst hn
        have hrep := monotone_fin3_not_surj g (hnsurj rfl)
        rcases hrep with h01 | h12
        · -- δ₀ = δ₁, and δ₂ is constant (so ≠ e02)
          have hδ01 : YSSet.{u}.δ 0 (ULift.up (.wing 0 g hne hnsurj)) =
              YSSet.{u}.δ 1 (ULift.up (.wing 0 g hne hnsurj)) := by
            apply ULift.ext
            change YSimplex.map (SimplexCategory.δ (n := 1) 0) (.wing 0 g hne hnsurj) =
              YSimplex.map (SimplexCategory.δ (n := 1) 1) (.wing 0 g hne hnsurj)
            simp only [YSimplex.map]
            have hcomp' : g.comp (SimplexCategory.δ (n := 1) 0).toOrderHom =
                g.comp (SimplexCategory.δ (n := 1) 1).toOrderHom := by
              apply OrderHom.ext; funext i
              fin_cases i
              · exact h01.symm
              · rfl
            by_cases h0 : ∃ i, (g.comp (SimplexCategory.δ (n := 1) 0).toOrderHom) i ≠ 0
            · have h1 : ∃ i, (g.comp (SimplexCategory.δ (n := 1) 1).toOrderHom) i ≠ 0 := by
                rwa [← hcomp']
              rw [dif_pos h0, dif_pos h1]
              congr 1
            · have h1 : ¬ ∃ i, (g.comp (SimplexCategory.δ (n := 1) 1).toOrderHom) i ≠ 0 := by
                rwa [← hcomp']
              rw [dif_neg h0, dif_neg h1]
          have hδ2 : YSSet.{u}.δ 2 (ULift.up (.wing 0 g hne hnsurj)) ≠ e02.{u} := by
            intro heq
            have hdown : YSimplex.map (SimplexCategory.δ (n := 1) 2) (.wing 0 g hne hnsurj) =
                e02.{u}.down := congrArg ULift.down heq
            simp only [YSimplex.map, e02] at hdown
            split_ifs at hdown with h2
            injection hdown with _ hg
            have hval0 := congrArg (fun f : Fin 2 →o Fin 3 => f 0) hg
            have hval1 := congrArg (fun f : Fin 2 →o Fin 3 => f 1) hg
            change g 0 = 0 at hval0
            change g 1 = 2 at hval1
            rw [h01, hval1] at hval0
            exact absurd hval0 (by decide)
          rw [hδ01, if_neg hδ2]
          abel
        · -- δ₁ = δ₂, and δ₀ is constant (so ≠ e02)
          have hδ12 : YSSet.{u}.δ 1 (ULift.up (.wing 0 g hne hnsurj)) =
              YSSet.{u}.δ 2 (ULift.up (.wing 0 g hne hnsurj)) := by
            apply ULift.ext
            change YSimplex.map (SimplexCategory.δ (n := 1) 1) (.wing 0 g hne hnsurj) =
              YSimplex.map (SimplexCategory.δ (n := 1) 2) (.wing 0 g hne hnsurj)
            simp only [YSimplex.map]
            have hcomp' : g.comp (SimplexCategory.δ (n := 1) 1).toOrderHom =
                g.comp (SimplexCategory.δ (n := 1) 2).toOrderHom := by
              apply OrderHom.ext; funext i
              fin_cases i
              · rfl
              · exact h12.symm
            by_cases h1 : ∃ i, (g.comp (SimplexCategory.δ (n := 1) 1).toOrderHom) i ≠ 0
            · have h2 : ∃ i, (g.comp (SimplexCategory.δ (n := 1) 2).toOrderHom) i ≠ 0 := by
                rwa [← hcomp']
              rw [dif_pos h1, dif_pos h2]
              congr 1
            · have h2 : ¬ ∃ i, (g.comp (SimplexCategory.δ (n := 1) 2).toOrderHom) i ≠ 0 := by
                rwa [← hcomp']
              rw [dif_neg h1, dif_neg h2]
          have hδ0 : YSSet.{u}.δ 0 (ULift.up (.wing 0 g hne hnsurj)) ≠ e02.{u} := by
            intro heq
            have hdown : YSimplex.map (SimplexCategory.δ (n := 1) 0) (.wing 0 g hne hnsurj) =
                e02.{u}.down := congrArg ULift.down heq
            simp only [YSimplex.map, e02] at hdown
            split_ifs at hdown with h0
            injection hdown with _ hg
            have hval0 := congrArg (fun f : Fin 2 →o Fin 3 => f 0) hg
            have hval1 := congrArg (fun f : Fin 2 →o Fin 3 => f 1) hg
            change g 1 = 0 at hval0
            change g 2 = 2 at hval1
            rw [h12, hval1] at hval0
            exact absurd hval0 (by decide)
          rw [hδ12, if_neg hδ0]
          abel
      · have hδ_ne : ∀ i : Fin 3, YSSet.{u}.δ i (ULift.up (.wing n g hne hnsurj)) ≠ e02.{u} := by
          intro i heq
          have hdown : YSimplex.map (SimplexCategory.δ (n := 1) i) (.wing n g hne hnsurj) =
              e02.{u}.down := congrArg ULift.down heq
          simp only [YSimplex.map, e02] at hdown
          split_ifs at hdown with hi
          injection hdown with hn'
          exact hn hn'
        simp [hδ_ne]
  let ω : S.X₂ ⟶ Coeff.{u} := ω0
  have hω_d : S.f ≫ ω = 0 := hω0_d
  let ωClass : S.homology ⟶ Coeff.{u} :=
    S.descHomology (S.iCycles ≫ ω) (by
      rw [← Category.assoc, ShortComplex.toCycles_i, hω_d])
  have hpair : zClass ≫ ωClass = -𝟙 Coeff.{u} := by
    have h01 : e01.{u} ≠ e02.{u} := by
      intro h
      have hdown := congrArg ULift.down h
      injection hdown with _ hg
      have h1 := congrArg (fun f : Fin 2 →o Fin 3 => f 1) hg
      exact absurd h1 (by decide)
    have h12 : e12.{u} ≠ e02.{u} := by
      intro h
      have hdown := congrArg ULift.down h
      injection hdown with _ hg
      have h0 := congrArg (fun f : Fin 2 →o Fin 3 => f 0) hg
      exact absurd h0 (by decide)
    have hz0ω0 : z0 ≫ ω0 = -𝟙 Coeff.{u} := by
      simp only [z0, Preadditive.sub_comp, Preadditive.add_comp,
        hω0_eval e01.{u}, hω0_eval e12.{u}, hω0_eval e02.{u},
        if_neg h01, if_neg h12, ↓reduceIte]
      simp
    calc zClass ≫ ωClass
        = S.liftCycles z hz ≫ (S.homologyπ ≫ ωClass) := Category.assoc _ _ _
      _ = S.liftCycles z hz ≫ (S.iCycles ≫ ω) := by
          rw [ShortComplex.π_descHomology]
      _ = (S.liftCycles z hz ≫ S.iCycles) ≫ ω := (Category.assoc _ _ _).symm
      _ = z ≫ ω := by rw [ShortComplex.liftCycles_i]
      _ = -𝟙 Coeff.{u} := hz0ω0
  have hzero_comp : zClass ≫ ωClass = 0 := by
    have h1 : ωClass = 0 := hzeroS.eq_of_src _ _
    rw [h1, Limits.comp_zero]
  rw [hpair] at hzero_comp
  have h1 : (-𝟙 Coeff.{u}) (ULift.up (1 : ℤ)) = (0 : Coeff.{u} ⟶ Coeff.{u}) (ULift.up (1 : ℤ)) :=
    congrArg (fun g : Coeff.{u} ⟶ Coeff.{u} => g (ULift.up (1 : ℤ))) hzero_comp
  have h1' : (-1 : ℤ) = 0 := congrArg ULift.down h1
  omega

end OMA.Mo326644Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326644.main) := by
  intro hmain
  have hres := hmain OMA.Mo326644Proof.ptSSet OMA.Mo326644Proof.YSSet
    (CategoryTheory.CategoryStruct.id OMA.Mo326644Proof.ptSSet)
    OMA.Mo326644Proof.bMor OMA.Mo326644Proof.fMor
    OMA.Mo326644Proof.sqPullback
    OMA.Mo326644Proof.weakHomotopyEquivalence_towerMap
  have hiso := hres.2 1
  have hzero :=
    OMA.Mo326644Proof.isZero_homology_ptSSet_one.of_iso
      (@CategoryTheory.asIso _ _ _ _ _ hiso).symm
  exact OMA.Mo326644Proof.not_isZero_homology_YSSet_one hzero
