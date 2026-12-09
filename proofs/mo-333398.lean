import OMAStatements.S_mo_333398
import Mathlib

namespace OMA.Proof_mo_333398

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open OMA.S_mo_333398

private abbrev mkΔ (n : ℕ) : SimplexCategory := SimplexCategory.mk n
private abbrev stdΔ (n : ℕ) : SSet.{0} := SSet.stdSimplex.obj (mkΔ n)
private abbrev bdryΔ (n : ℕ) : SSet.Subcomplex (stdΔ n) := SSet.boundary n

/-! ### Section 1: Elementary counterexample refuting the general claim -/

private inductive TwoObj : Type where
  | f0
  | f1

private inductive TwoHom : TwoObj → TwoObj → Type where
  | id (u : TwoObj) : TwoHom u u
  | a1 : TwoHom .f0 .f1
  | a2 : TwoHom .f0 .f1

private def TwoHom.comp : ∀ {u v w : TwoObj}, TwoHom u v → TwoHom v w → TwoHom u w
  | _, _, _, .id _, g => g
  | _, _, _, .a1, .id _ => .a1
  | _, _, _, .a2, .id _ => .a2

private instance : SmallCategory TwoObj where
  Hom := TwoHom
  id := TwoHom.id
  comp := TwoHom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

private inductive OneObj : Type where
  | f0
  | f1

private inductive SingleHom : OneObj → OneObj → Type where
  | id (u : OneObj) : SingleHom u u
  | g : SingleHom .f0 .f1

private def SingleHom.comp : ∀ {u v w : OneObj}, SingleHom u v → SingleHom v w → SingleHom u w
  | _, _, _, .id _, h => h
  | _, _, _, .g, .id _ => .g

private instance : SmallCategory OneObj where
  Hom := SingleHom
  id := SingleHom.id
  comp := SingleHom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f1 f2 f3 := by cases f1 <;> cases f2 <;> cases f3 <;> rfl

private def collapseFunctor : TwoObj × PUnit ⥤ OneObj where
  obj p := match p.1 with | .f0 => .f0 | .f1 => .f1
  map {p q} f := match p.1, q.1, f.1 with
    | .f0, .f0, .id _ => .id .f0
    | .f1, .f1, .id _ => .id .f1
    | .f0, .f1, .a1 => .g
    | .f0, .f1, .a2 => .g
  map_id p := by
    rcases p with ⟨p1, p2⟩
    cases p1 <;> rfl
  map_comp {p q r} f g := by
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    rcases r with ⟨r1, r2⟩
    rcases f with ⟨f1, f2⟩
    rcases g with ⟨g1, g2⟩
    dsimp only at f1 g1
    change TwoHom _ _ at f1 g1
    cases p1 <;> cases q1 <;> cases r1 <;> cases f1 <;> cases g1 <;> rfl

private inductive Obj3 : Type where
  | x
  | y
  | z

private def homObj3 : Obj3 → Obj3 → Cat.{0, 0}
  | .x, .x => Cat.of PUnit
  | .y, .y => Cat.of PUnit
  | .z, .z => Cat.of PUnit
  | .x, .y => Cat.of TwoObj
  | .y, .z => Cat.of PUnit
  | .x, .z => Cat.of OneObj
  | .y, .x => Cat.of PEmpty
  | .z, .x => Cat.of PEmpty
  | .z, .y => Cat.of PEmpty

private def emptyLeftFunctor (A : Type) [SmallCategory A] (B : Type) [SmallCategory B] :
    PEmpty × A ⥤ B where
  obj p := p.1.elim
  map {p} _ := p.1.elim
  map_id p := p.1.elim
  map_comp {p} _ _ := p.1.elim

private def emptyRightFunctor (A : Type) [SmallCategory A] (B : Type) [SmallCategory B] :
    A × PEmpty ⥤ B where
  obj p := p.2.elim
  map {p} _ := p.2.elim
  map_id p := p.2.elim
  map_comp {p} _ _ := p.2.elim

private def compObj3 : ∀ a b c : Obj3, homObj3 a b ⊗ homObj3 b c ⟶ homObj3 a c
  | .x, .x, .x => (CategoryTheory.Prod.snd PUnit PUnit).toCatHom
  | .x, .x, .y => (CategoryTheory.Prod.snd PUnit TwoObj).toCatHom
  | .x, .x, .z => (CategoryTheory.Prod.snd PUnit OneObj).toCatHom
  | .x, .y, .x => (emptyRightFunctor TwoObj PUnit).toCatHom
  | .x, .y, .y => (CategoryTheory.Prod.fst TwoObj PUnit).toCatHom
  | .x, .y, .z => collapseFunctor.toCatHom
  | .x, .z, .x => (emptyRightFunctor OneObj PUnit).toCatHom
  | .x, .z, .y => (emptyRightFunctor OneObj TwoObj).toCatHom
  | .x, .z, .z => (CategoryTheory.Prod.fst OneObj PUnit).toCatHom
  | .y, .x, _ => (emptyLeftFunctor _ _).toCatHom
  | .y, .y, .x => (CategoryTheory.Prod.snd PUnit PEmpty).toCatHom
  | .y, .y, .y => (CategoryTheory.Prod.snd PUnit PUnit).toCatHom
  | .y, .y, .z => (CategoryTheory.Prod.snd PUnit PUnit).toCatHom
  | .y, .z, .x => (emptyRightFunctor PUnit PEmpty).toCatHom
  | .y, .z, .y => (emptyRightFunctor PUnit PUnit).toCatHom
  | .y, .z, .z => (CategoryTheory.Prod.fst PUnit PUnit).toCatHom
  | .z, .x, _ => (emptyLeftFunctor _ _).toCatHom
  | .z, .y, _ => (emptyLeftFunctor _ _).toCatHom
  | .z, .z, .x => (CategoryTheory.Prod.snd PUnit PEmpty).toCatHom
  | .z, .z, .y => (CategoryTheory.Prod.snd PUnit PEmpty).toCatHom
  | .z, .z, .z => (CategoryTheory.Prod.snd PUnit PUnit).toCatHom

private def idObj3 (a : Obj3) : 𝟙_ Cat.{0, 0} ⟶ homObj3 a a :=
  match a with
  | .x => (Cat.fromChosenTerminalEquiv.symm PUnit.unit).toCatHom
  | .y => (Cat.fromChosenTerminalEquiv.symm PUnit.unit).toCatHom
  | .z => (Cat.fromChosenTerminalEquiv.symm PUnit.unit).toCatHom

private lemma eq_eqToHom_comp_eqToHom {C : Type} [Category C] {x y : C} {g h : x ⟶ y}
    (e : g = h) : g = eqToHom rfl ≫ h ≫ eqToHom rfl := by
  simp [e]

private instance instEnrichedObj3 : EnrichedCategory Cat.{0, 0} Obj3 where
  Hom := homObj3
  id := idObj3
  comp := compObj3
  id_comp a b := by
    cases a <;> cases b <;>
    · apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun u => ?_) (fun u v f => ?_)
      · first | exact u.elim | rfl
      · first
        | exact u.elim
        | (change _ = 𝟙 _ ≫ f ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id]; rfl)
  comp_id a b := by
    cases a <;> cases b <;>
    · apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun u => ?_) (fun u v f => ?_)
      · first | exact u.elim | rfl
      · first
        | exact u.elim
        | (change _ = 𝟙 _ ≫ f ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id]; rfl)
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;>
    · apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun u => ?_) (fun u v f => ?_)
      · first
        | exact u.1.elim
        | exact u.2.1.elim
        | exact u.2.2.elim
        | rfl
      · first
        | exact u.1.elim
        | exact u.2.1.elim
        | exact u.2.2.elim
        | (refine eq_eqToHom_comp_eqToHom ?_; rfl)

/-- Contractible simplicial set `E` with a unique 0-simplex and two 1-simplices (one loop `true`
and one degenerate loop `false`). An `n`-simplex assigns a `Bool` to every pair `i < j`. -/
private def loopE : SSet.{0} where
  obj Δ := ∀ (i j : Fin (Δ.unop.len + 1)), i < j → Bool
  map {Δ Δ'} f := ↾fun φ i j hij =>
    if h : f.unop.toOrderHom i < f.unop.toOrderHom j then φ _ _ h else false
  map_id Δ := by
    ext φ i j hij
    change (if h : i < j then φ i j h else false) = φ i j hij
    simp [hij]
  map_comp {Δ₁ Δ₂ Δ₃} f g := by
    ext φ i j hij
    change (if h1 : f.unop.toOrderHom (g.unop.toOrderHom i) <
          f.unop.toOrderHom (g.unop.toOrderHom j) then φ _ _ h1 else false) =
      (if h2 : g.unop.toOrderHom i < g.unop.toOrderHom j then
        if h3 : f.unop.toOrderHom (g.unop.toOrderHom i) <
          f.unop.toOrderHom (g.unop.toOrderHom j) then φ _ _ h3 else false
      else false)
    by_cases h2 : g.unop.toOrderHom i < g.unop.toOrderHom j
    · simp [h2]
    · have hle : g.unop.toOrderHom i ≤ g.unop.toOrderHom j :=
        g.unop.toOrderHom.monotone (le_of_lt hij)
      have heq : g.unop.toOrderHom i = g.unop.toOrderHom j := le_antisymm hle (not_lt.mp h2)
      simp [heq]

/-- Helper: the 1-simplex of `Δ[n]` given by `0 ↦ i, 1 ↦ j` for `i ≤ j`. -/
private def edgeSimplex {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) : (stdΔ n).obj (op (mkΔ 1)) :=
  SSet.stdSimplex.objMk
    ⟨fun k : Fin 2 => if k = 0 then i else j, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all⟩

private lemma edgeSimplex_mem_boundary {n : ℕ} (hn : 2 ≤ n) (i j : Fin (n + 1)) (hij : i ≤ j) :
    edgeSimplex i j hij ∈ (bdryΔ n).obj (op (mkΔ 1)) := by
  rw [SSet.mem_boundary_iff_notMem_range]
  have hcard : (Finset.image (edgeSimplex i j hij) Finset.univ).card <
      (Finset.univ : Finset (Fin (n + 1))).card := by
    have h1 : (Finset.image (edgeSimplex i j hij) Finset.univ).card ≤
        (Finset.univ : Finset (Fin 2)).card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at h1 ⊢
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨k, fun ⟨t, ht⟩ => hk (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩)⟩

/-- `toUnit loopE : loopE ⟶ 𝟙_ SSet` has the right lifting property with respect to all boundary
inclusions `∂Δ[n] ⟶ Δ[n]`. -/
private lemma loopE_toUnit_rlp : SSet.modelCategoryQuillen.I.rlp (toUnit loopE) := by
  intro A B f hf
  rcases hf with ⟨n⟩
  refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
  -- Construct an n-simplex Φ : loopE.obj (op (mkΔ n)) extending u : ∂Δ[n] ⟶ loopE
  let Φ : loopE.obj (op (mkΔ n)) := fun i j hij =>
    if hn : 2 ≤ n then
      (u.app (op (mkΔ 1)) ⟨edgeSimplex i j (le_of_lt hij),
        edgeSimplex_mem_boundary hn i j (le_of_lt hij)⟩) 0 1 (by decide)
    else
      false
  let l : stdΔ n ⟶ loopE := SSet.yonedaEquiv.symm Φ
  refine ⟨l, ?_, toUnit_unique _ _⟩
  apply NatTrans.ext
  funext m
  ext ⟨σ, hσ⟩
  funext a b hab
  -- Evaluate both sides by restricting along the 1-simplex e_{a,b} : mkΔ 1 ⟶ m.unop
  let eab : mkΔ 1 ⟶ m.unop := SimplexCategory.Hom.mk
    ⟨fun k => if k = 0 then a else b, by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp_all [le_of_lt hab]⟩
  have hnat_u := congr_fun (congr_fun (congr_fun
    (congr_arg (fun g => g ⟨σ, hσ⟩) (u.naturality eab.op)) 0) 1) (by decide : (0 : Fin 2) < 1)
  have hrhs : (u.app m ⟨σ, hσ⟩) a b hab =
      (u.app (op (mkΔ 1)) ⟨(stdΔ n).map eab.op σ,
        (bdryΔ n).map eab.op hσ⟩) 0 1 (by decide) := by
    have hmap : (loopE.map eab.op (u.app m ⟨σ, hσ⟩)) 0 1 (by decide) =
        (u.app m ⟨σ, hσ⟩) a b hab := by
      change (if h : a < b then (u.app m ⟨σ, hσ⟩) a b h else false) = (u.app m ⟨σ, hσ⟩) a b hab
      simp [hab]
    exact hmap.symm.trans hnat_u.symm
  -- Also compute LHS: ((bdryΔ n).ι ≫ l).app m ⟨σ, hσ⟩ = loopE.map σ_hom.op Φ
  let σHom : m.unop ⟶ mkΔ n := SSet.stdSimplex.objEquiv σ
  have hlhs : (((bdryΔ n).ι ≫ l).app m ⟨σ, hσ⟩) a b hab =
      if h : σHom.toOrderHom a < σHom.toOrderHom b then Φ _ _ h else false := by
    change (loopE.map (SSet.stdSimplex.objEquiv σ).op Φ) a b hab = _
    rfl
  change (((bdryΔ n).ι ≫ l).app m ⟨σ, hσ⟩) a b hab = (u.app m ⟨σ, hσ⟩) a b hab
  rw [hlhs, hrhs]
  have hσ_eab : (stdΔ n).map eab.op σ =
      edgeSimplex (σHom.toOrderHom a) (σHom.toOrderHom b)
        (σHom.toOrderHom.monotone (le_of_lt hab)) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext k
    fin_cases k <;> rfl
  by_cases hlt : σHom.toOrderHom a < σHom.toOrderHom b
  · have hn2 : 2 ≤ n := by
      -- Since σ ∈ bdryΔ n and σHom a < σHom b, range σ misses k, giving ≥ 3 elements in Fin (n+1)
      rw [SSet.mem_boundary_iff_notMem_range] at hσ
      obtain ⟨k, hk⟩ := hσ
      have hka : k ≠ σHom.toOrderHom a := fun heq => hk ⟨a, heq.symm⟩
      have hkb : k ≠ σHom.toOrderHom b := fun heq => hk ⟨b, heq.symm⟩
      have hlt_val : (σHom.toOrderHom a).val < (σHom.toOrderHom b).val := hlt
      have ha_lt : (σHom.toOrderHom a).val < n + 1 := (σHom.toOrderHom a).isLt
      have hb_lt : (σHom.toOrderHom b).val < n + 1 := (σHom.toOrderHom b).isLt
      have hk_lt : k.val < n + 1 := k.isLt
      have hka_val : k.val ≠ (σHom.toOrderHom a).val := fun h => hka (Fin.ext h)
      have hkb_val : k.val ≠ (σHom.toOrderHom b).val := fun h => hkb (Fin.ext h)
      omega
    simp only [hlt, ↓reduceDIte, Φ, hn2]
    have hsub_eq :
        (⟨edgeSimplex (σHom.toOrderHom a) (σHom.toOrderHom b) (le_of_lt hlt),
          edgeSimplex_mem_boundary hn2 _ _ (le_of_lt hlt)⟩ : (bdryΔ n).obj (op (mkΔ 1))) =
        ⟨(stdΔ n).map eab.op σ, (bdryΔ n).map eab.op hσ⟩ :=
      Subtype.ext hσ_eab.symm
    rw [hsub_eq]
  · simp only [hlt, ↓reduceDIte]
    have heq : σHom.toOrderHom a = σHom.toOrderHom b :=
      le_antisymm (σHom.toOrderHom.monotone (le_of_lt hab)) (not_lt.mp hlt)
    -- Show (stdΔ n).map eab.op σ factors through const (mkΔ 1) (mkΔ 0) 0
    let c0 : mkΔ 1 ⟶ mkΔ 0 := SimplexCategory.const (mkΔ 1) (mkΔ 0) 0
    let e0 : mkΔ 0 ⟶ m.unop := SimplexCategory.const (mkΔ 0) m.unop a
    have hfac : (stdΔ n).map eab.op σ =
        (stdΔ n).map c0.op ((stdΔ n).map e0.op σ) := by
      apply SSet.stdSimplex.objEquiv.injective
      ext k
      fin_cases k
      · rfl
      · exact congrArg Fin.val heq.symm
    have hsub : (⟨(stdΔ n).map eab.op σ, (bdryΔ n).map eab.op hσ⟩ :
        (bdryΔ n).obj (op (mkΔ 1))) =
        (bdryΔ n).toSSet.map c0.op ⟨(stdΔ n).map e0.op σ, (bdryΔ n).map e0.op hσ⟩ :=
      Subtype.ext hfac
    rw [hsub]
    have hnat_c0 := congr_fun (congr_fun (congr_fun
      (congr_arg (fun g => g ⟨(stdΔ n).map e0.op σ, (bdryΔ n).map e0.op hσ⟩)
        (u.naturality c0.op)) 0) 1) (by decide : (0 : Fin 2) < 1)
    change false = ((bdryΔ n).toSSet.map c0.op ≫ u.app (op (mkΔ 1)))
      ⟨(stdΔ n).map e0.op σ, (bdryΔ n).map e0.op hσ⟩ 0 1 (by decide)
    rw [hnat_c0]
    change false = (if h : c0.toOrderHom 0 < c0.toOrderHom 1 then
      (u.app (op (mkΔ 0)) ⟨(stdΔ n).map e0.op σ, (bdryΔ n).map e0.op hσ⟩) _ _ h else false)
    simp [c0]

/-- Pullback of `toUnit loopE`: `fst K loopE : K ⊗ loopE ⟶ K` is a trivial fibration in `SSet`. -/
private lemma fst_loopE_rlp (K : SSet.{0}) :
    SSet.modelCategoryQuillen.I.rlp (fst K loopE) := by
  intro A B f hf
  have : HasLiftingProperty f (toUnit loopE) := loopE_toUnit_rlp f hf
  refine ⟨fun {u v} sq => ⟨⟨?_⟩⟩⟩
  have sqE : CommSq (u ≫ snd K loopE) f (toUnit loopE) (toUnit B) :=
    ⟨toUnit_unique _ _⟩
  let lE : B ⟶ loopE := sqE.lift
  refine ⟨lift v lE, ?_, lift_fst v lE⟩
  apply CartesianMonoidalCategory.hom_ext
  · simp [sq.w]
  · simp [lE]

private def psiTwoVal (u v : TwoObj) (f : u ⟶ v) : Bool :=
  match u, v, f with
  | .f0, .f1, .a2 => true
  | _, _, _ => false

private lemma match_eqToHom_twoObj {u v : TwoObj} (h : u = v) :
    psiTwoVal u v (eqToHom h) = false := by
  subst h
  cases u <;> rfl

private lemma functor_map_homOfLE_eq_eqToHom {n : ℕ} (σ : Fin (n + 1) ⥤ TwoObj)
    {a b : Fin (n + 1)} (hab : a ≤ b) (heq : a = b) :
    σ.map (homOfLE hab) = eqToHom (congrArg σ.obj heq) := by
  subst heq
  exact σ.map_id a

/-- The simplicial map `ψ : nerve TwoObj ⟶ loopE` detecting the arrow `TwoHom.a2`. -/
private def psiTwo : nerve TwoObj ⟶ loopE where
  app Δ := ↾fun σ i j hij =>
    psiTwoVal (σ.obj i) (σ.obj j) (σ.map (homOfLE (le_of_lt hij)))
  naturality Δ Δ' f := by
    ext σ
    funext i j hij
    change psiTwoVal (σ.obj (f.unop.toOrderHom i)) (σ.obj (f.unop.toOrderHom j))
        (σ.map (homOfLE (f.unop.toOrderHom.monotone (le_of_lt hij)))) =
      (if h : f.unop.toOrderHom i < f.unop.toOrderHom j then
        psiTwoVal (σ.obj (f.unop.toOrderHom i)) (σ.obj (f.unop.toOrderHom j))
          (σ.map (homOfLE (le_of_lt h)))
      else false)
    by_cases h : f.unop.toOrderHom i < f.unop.toOrderHom j
    · simp [h]
    · have heq : f.unop.toOrderHom i = f.unop.toOrderHom j :=
        le_antisymm (f.unop.toOrderHom.monotone (le_of_lt hij)) (not_lt.mp h)
      simp only [h, ↓reduceDIte]
      rw [functor_map_homOfLE_eq_eqToHom σ _ heq]
      exact match_eqToHom_twoObj (congrArg σ.obj heq)

/-- Constant-`false` simplicial map `K ⟶ loopE`. -/
private def falseToLoopE (K : SSet.{0}) : K ⟶ loopE where
  app _ := ↾fun _ _ _ _ => false
  naturality _ _ f := by
    ext _
    funext i j hij
    change false = (if _ : f.unop.toOrderHom i < f.unop.toOrderHom j then false else false)
    simp

private lemma disc_comp_psiTwo :
    discNerveToNerve.app (Cat.of TwoObj) ≫ psiTwo =
      falseToLoopE (discNerveFunctor.obj (Cat.of TwoObj)) := by
  apply NatTrans.ext
  funext Δ
  ext σ
  funext i j hij
  change psiTwoVal (σ.obj i).as (σ.obj j).as
      (eqToHom (Discrete.eq_of_hom (σ.map (homOfLE (le_of_lt hij))))) = false
  exact match_eqToHom_twoObj (Discrete.eq_of_hom (σ.map (homOfLE (le_of_lt hij))))

/-- Auxiliary lemma: `nerve PEmpty` is empty in every simplicial degree. -/
private lemma nerve_pempty_elim {Δ : SimplexCategoryᵒᵖ} (x : (nerve PEmpty).obj Δ) : False :=
  (x.obj ⟨0, Nat.succ_pos _⟩).elim

/-- The simplicial category `D0` on `Obj3` modifying `N_2(Obj3)` only at `(.x, .z)` by taking
the product `nerve OneObj ⊗ loopE` and twisting composition `(.x, .y, .z)` via `psiTwo`. -/
private def D0Obj := Obj3

private abbrev N2C0 := TransportEnrichment nerveFunctor.{0, 0} Obj3

private def toN2 {C : Type} (x : C) : TransportEnrichment nerveFunctor.{0, 0} C := x

private def toN2C0 (a : Obj3) : N2C0 := a

private noncomputable def D0Hom : D0Obj → D0Obj → SSet.{0}
  | .x, .z => (toN2C0 .x ⟶[SSet.{0}] toN2C0 .z) ⊗ loopE
  | a, b => toN2C0 a ⟶[SSet.{0}] toN2C0 b

private noncomputable def D0Id : ∀ a : D0Obj, 𝟙_ SSet.{0} ⟶ D0Hom a a
  | .x => eId SSet.{0} (toN2C0 .x)
  | .y => eId SSet.{0} (toN2C0 .y)
  | .z => eId SSet.{0} (toN2C0 .z)

private noncomputable def D0Comp : ∀ a b c : D0Obj, D0Hom a b ⊗ D0Hom b c ⟶ D0Hom a c
  | .x, .x, .z =>
      lift ((_ ◁ fst _ loopE) ≫ eComp SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .z))
        (snd _ _ ≫ snd _ loopE)
  | .x, .z, .z =>
      lift ((fst _ loopE ▷ _) ≫ eComp SSet.{0} (toN2C0 .x) (toN2C0 .z) (toN2C0 .z))
        (fst _ _ ≫ snd _ loopE)
  | .x, .y, .z =>
      lift (eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z)) (fst _ _ ≫ psiTwo)
  | .x, .z, .x =>
      { app := fun _ => ↾fun p => (nerve_pempty_elim p.2).elim
        naturality := fun _ _ _ => by ext p; exact (nerve_pempty_elim p.2).elim }
  | .x, .z, .y =>
      { app := fun _ => ↾fun p => (nerve_pempty_elim p.2).elim
        naturality := fun _ _ _ => by ext p; exact (nerve_pempty_elim p.2).elim }
  | .y, .x, .z =>
      { app := fun _ => ↾fun p => (nerve_pempty_elim p.1).elim
        naturality := fun _ _ _ => by ext p; exact (nerve_pempty_elim p.1).elim }
  | .z, .x, .z =>
      { app := fun _ => ↾fun p => (nerve_pempty_elim p.1).elim
        naturality := fun _ _ _ => by ext p; exact (nerve_pempty_elim p.1).elim }
  | .x, .x, .x => eComp SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .x)
  | .x, .x, .y => eComp SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .y)
  | .x, .y, .x => eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .x)
  | .x, .y, .y => eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .y)
  | .y, .x, .x => eComp SSet.{0} (toN2C0 .y) (toN2C0 .x) (toN2C0 .x)
  | .y, .x, .y => eComp SSet.{0} (toN2C0 .y) (toN2C0 .x) (toN2C0 .y)
  | .y, .y, .x => eComp SSet.{0} (toN2C0 .y) (toN2C0 .y) (toN2C0 .x)
  | .y, .y, .y => eComp SSet.{0} (toN2C0 .y) (toN2C0 .y) (toN2C0 .y)
  | .y, .y, .z => eComp SSet.{0} (toN2C0 .y) (toN2C0 .y) (toN2C0 .z)
  | .y, .z, .x => eComp SSet.{0} (toN2C0 .y) (toN2C0 .z) (toN2C0 .x)
  | .y, .z, .y => eComp SSet.{0} (toN2C0 .y) (toN2C0 .z) (toN2C0 .y)
  | .y, .z, .z => eComp SSet.{0} (toN2C0 .y) (toN2C0 .z) (toN2C0 .z)
  | .z, .x, .x => eComp SSet.{0} (toN2C0 .z) (toN2C0 .x) (toN2C0 .x)
  | .z, .x, .y => eComp SSet.{0} (toN2C0 .z) (toN2C0 .x) (toN2C0 .y)
  | .z, .y, .x => eComp SSet.{0} (toN2C0 .z) (toN2C0 .y) (toN2C0 .x)
  | .z, .y, .y => eComp SSet.{0} (toN2C0 .z) (toN2C0 .y) (toN2C0 .y)
  | .z, .y, .z => eComp SSet.{0} (toN2C0 .z) (toN2C0 .y) (toN2C0 .z)
  | .z, .z, .x => eComp SSet.{0} (toN2C0 .z) (toN2C0 .z) (toN2C0 .x)
  | .z, .z, .y => eComp SSet.{0} (toN2C0 .z) (toN2C0 .z) (toN2C0 .y)
  | .z, .z, .z => eComp SSet.{0} (toN2C0 .z) (toN2C0 .z) (toN2C0 .z)

/-- Helper: in `N2C0`, `eComp .x .x .y` is `snd` (up to `PUnit` being terminal). -/
private lemma N2C0_comp_xxy_eq_snd :
    eComp SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .y) = snd _ _ := by
  change Functor.LaxMonoidal.μ nerveFunctor.{0, 0} (Cat.of PUnit) (Cat.of TwoObj) ≫
      nerveFunctor.{0, 0}.map (CategoryTheory.Prod.snd PUnit TwoObj).toCatHom = snd _ _
  exact Functor.Monoidal.μ_snd nerveFunctor.{0, 0} (Cat.of PUnit) (Cat.of TwoObj)

private lemma N2C0_comp_xyy_eq_fst :
    eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .y) = fst _ _ := by
  change Functor.LaxMonoidal.μ nerveFunctor.{0, 0} (Cat.of TwoObj) (Cat.of PUnit) ≫
      nerveFunctor.{0, 0}.map (CategoryTheory.Prod.fst TwoObj PUnit).toCatHom = fst _ _
  exact Functor.Monoidal.μ_fst nerveFunctor.{0, 0} (Cat.of TwoObj) (Cat.of PUnit)

private lemma N2C0_comp_xxz_eq_snd :
    eComp SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .z) = snd _ _ := by
  change Functor.LaxMonoidal.μ nerveFunctor.{0, 0} (Cat.of PUnit) (Cat.of OneObj) ≫
      nerveFunctor.{0, 0}.map (CategoryTheory.Prod.snd PUnit OneObj).toCatHom = snd _ _
  exact Functor.Monoidal.μ_snd nerveFunctor.{0, 0} (Cat.of PUnit) (Cat.of OneObj)

private lemma N2C0_comp_xzz_eq_fst :
    eComp SSet.{0} (toN2C0 .x) (toN2C0 .z) (toN2C0 .z) = fst _ _ := by
  change Functor.LaxMonoidal.μ nerveFunctor.{0, 0} (Cat.of OneObj) (Cat.of PUnit) ≫
      nerveFunctor.{0, 0}.map (CategoryTheory.Prod.fst OneObj PUnit).toCatHom = fst _ _
  exact Functor.Monoidal.μ_fst nerveFunctor.{0, 0} (Cat.of OneObj) (Cat.of PUnit)

private lemma D0Comp_xxz_eq_snd : D0Comp .x .x .z = snd _ _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [D0Hom, D0Comp, N2C0_comp_xxz_eq_snd]
  · simp [D0Hom, D0Comp]

private lemma D0Comp_xzz_eq_fst : D0Comp .x .z .z = fst _ _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [D0Hom, D0Comp, N2C0_comp_xzz_eq_fst]
  · simp [D0Hom, D0Comp]

private lemma D0_eComp_xxz_id :
    (λ_ (D0Hom .x .z)).inv ≫ D0Id .x ▷ D0Hom .x .z ≫ D0Comp .x .x .z = 𝟙 (D0Hom .x .z) := by
  rw [D0Comp_xxz_eq_snd]
  simp

private lemma D0_eComp_xzz_id :
    (ρ_ (D0Hom .x .z)).inv ≫ D0Hom .x .z ◁ D0Id .z ≫ D0Comp .x .z .z = 𝟙 (D0Hom .x .z) := by
  rw [D0Comp_xzz_eq_fst]
  simp

private lemma D0_assoc_xxz (b c : D0Obj) :
    (α_ (D0Hom .x b) (D0Hom b c) (D0Hom c .z)).inv ≫
        D0Comp .x b c ▷ D0Hom c .z ≫ D0Comp .x c .z =
      D0Hom .x b ◁ D0Comp b c .z ≫ D0Comp .x b .z := by
  cases b <;> cases c
  · simp [D0Comp_xxz_eq_snd]
  · rw [D0Comp_xxz_eq_snd]
    have hα : (α_ (toN2C0 .x ⟶[SSet.{0}] toN2C0 .x) (toN2C0 .x ⟶[SSet.{0}] toN2C0 .y)
          (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z)).inv ≫
        (snd _ _ ▷ (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z)) =
        snd _ _ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    apply CartesianMonoidalCategory.hom_ext
    · simp only [D0Hom, D0Comp, N2C0_comp_xxy_eq_snd, Category.assoc, lift_fst,
        whiskerLeft_snd_assoc]
      rw [← Category.assoc, hα]
    · simp only [D0Hom, D0Comp, N2C0_comp_xxy_eq_snd, Category.assoc, lift_snd,
        whiskerLeft_snd_assoc]
      rw [← Category.assoc, hα]
  · simp [D0Comp_xxz_eq_snd, D0Comp_xzz_eq_fst]
  · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [D0Hom, D0Comp, Category.assoc, lift_fst]
      exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .y) (toN2C0 .z)
    · simp only [D0Hom, D0Comp, N2C0_comp_xyy_eq_fst, Category.assoc, lift_snd]
      have h1 : (α_ (toN2C0 .x ⟶[SSet.{0}] toN2C0 .y) (toN2C0 .y ⟶[SSet.{0}] toN2C0 .y)
            (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z)).inv ≫
          (fst _ _ ▷ (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z)) ≫ fst _ _ =
          fst _ _ := by simp
      have h2 : ((toN2C0 .x ⟶[SSet.{0}] toN2C0 .y) ◁
            eComp SSet.{0} (toN2C0 .y) (toN2C0 .y) (toN2C0 .z)) ≫ fst _ _ = fst _ _ := by simp
      exact (congrArg ((α_ _ _ _).inv ≫ ·) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ psiTwo) (h1.trans h2.symm)).trans (Category.assoc _ _ _)))
  · rw [D0Comp_xzz_eq_fst]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [D0Hom, D0Comp, Category.assoc, lift_fst]
      have h := e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z) (toN2C0 .z)
      rw [N2C0_comp_xzz_eq_fst] at h
      simpa [Category.assoc] using h
    · simp only [D0Hom, D0Comp, Category.assoc, lift_snd]
      have h1 : (α_ (toN2C0 .x ⟶[SSet.{0}] toN2C0 .y) (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z)
            (toN2C0 .z ⟶[SSet.{0}] toN2C0 .z)).inv ≫
          fst _ _ ≫ fst _ _ = fst _ _ := by simp
      have h2 : ((toN2C0 .x ⟶[SSet.{0}] toN2C0 .y) ◁
            eComp SSet.{0} (toN2C0 .y) (toN2C0 .z) (toN2C0 .z)) ≫ fst _ _ = fst _ _ := by simp
      exact (congrArg ((α_ _ _ _).inv ≫ ·) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ psiTwo) (h1.trans h2.symm)).trans (Category.assoc _ _ _)))
  · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
  · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
  · simp [D0Comp_xzz_eq_fst]

private lemma D0_assoc (a b c d : D0Obj) :
    (α_ (D0Hom a b) (D0Hom b c) (D0Hom c d)).inv ≫
        D0Comp a b c ▷ D0Hom c d ≫ D0Comp a c d =
      D0Hom a b ◁ D0Comp b c d ≫ D0Comp a b d := by
  cases a
  · cases d
    · cases b <;> cases c
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .x) (toN2C0 .x)
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .y) (toN2C0 .x)
      · ext Δ p; exact (nerve_pempty_elim p.2.2).elim
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .x) (toN2C0 .x)
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .y) (toN2C0 .x)
      · ext Δ p; exact (nerve_pempty_elim p.2.2).elim
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · ext Δ p; exact (nerve_pempty_elim p.2.2).elim
    · cases b <;> cases c
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .x) (toN2C0 .y)
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .y) (toN2C0 .y)
      · ext Δ p; exact (nerve_pempty_elim p.2.2).elim
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .x) (toN2C0 .y)
      · exact e_assoc SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .y) (toN2C0 .y)
      · ext Δ p; exact (nerve_pempty_elim p.2.2).elim
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · ext Δ p; exact (nerve_pempty_elim p.2.2).elim
    · exact D0_assoc_xxz b c
  · cases b
    · ext Δ p; exact (nerve_pempty_elim p.1).elim
    · cases c
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .y) (toN2C0 .y) (toN2C0 .y) (toN2C0 _)
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .y) (toN2C0 .y) (toN2C0 .z) (toN2C0 _)
    · cases c
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .y) (toN2C0 .z) (toN2C0 .y) (toN2C0 _)
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .y) (toN2C0 .z) (toN2C0 .z) (toN2C0 _)
  · cases b
    · ext Δ p; exact (nerve_pempty_elim p.1).elim
    · cases c
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .z) (toN2C0 .y) (toN2C0 .y) (toN2C0 _)
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .z) (toN2C0 .y) (toN2C0 .z) (toN2C0 _)
    · cases c
      · ext Δ p; exact (nerve_pempty_elim p.2.1).elim
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .z) (toN2C0 .z) (toN2C0 .y) (toN2C0 _)
      · cases d <;> exact e_assoc SSet.{0} (toN2C0 .z) (toN2C0 .z) (toN2C0 .z) (toN2C0 _)

private noncomputable instance instEnrichedD0 : EnrichedCategory SSet.{0} D0Obj where
  Hom := D0Hom
  id := D0Id
  comp := D0Comp
  id_comp a b := by
    cases a <;> cases b
    · exact e_id_comp SSet.{0} (toN2C0 .x) (toN2C0 .x)
    · exact e_id_comp SSet.{0} (toN2C0 .x) (toN2C0 .y)
    · exact D0_eComp_xxz_id
    · exact e_id_comp SSet.{0} (toN2C0 .y) (toN2C0 .x)
    · exact e_id_comp SSet.{0} (toN2C0 .y) (toN2C0 .y)
    · exact e_id_comp SSet.{0} (toN2C0 .y) (toN2C0 .z)
    · exact e_id_comp SSet.{0} (toN2C0 .z) (toN2C0 .x)
    · exact e_id_comp SSet.{0} (toN2C0 .z) (toN2C0 .y)
    · exact e_id_comp SSet.{0} (toN2C0 .z) (toN2C0 .z)
  comp_id a b := by
    cases a <;> cases b
    · exact e_comp_id SSet.{0} (toN2C0 .x) (toN2C0 .x)
    · exact e_comp_id SSet.{0} (toN2C0 .x) (toN2C0 .y)
    · exact D0_eComp_xzz_id
    · exact e_comp_id SSet.{0} (toN2C0 .y) (toN2C0 .x)
    · exact e_comp_id SSet.{0} (toN2C0 .y) (toN2C0 .y)
    · exact e_comp_id SSet.{0} (toN2C0 .y) (toN2C0 .z)
    · exact e_comp_id SSet.{0} (toN2C0 .z) (toN2C0 .x)
    · exact e_comp_id SSet.{0} (toN2C0 .z) (toN2C0 .y)
    · exact e_comp_id SSet.{0} (toN2C0 .z) (toN2C0 .z)
  assoc := D0_assoc

private noncomputable def pFunctorMap : ∀ a b : D0Obj, D0Hom a b ⟶ (toN2C0 a ⟶[SSet.{0}] toN2C0 b)
  | .x, .z => fst _ loopE
  | .x, .x => 𝟙 _
  | .x, .y => 𝟙 _
  | .y, .x => 𝟙 _
  | .y, .y => 𝟙 _
  | .y, .z => 𝟙 _
  | .z, .x => 𝟙 _
  | .z, .y => 𝟙 _
  | .z, .z => 𝟙 _

private lemma pFunctor_map_comp (a b c : D0Obj) :
    D0Comp a b c ≫ pFunctorMap a c =
      (pFunctorMap a b ⊗ₘ pFunctorMap b c) ≫ eComp SSet.{0} (toN2C0 a) (toN2C0 b) (toN2C0 c) := by
  cases a <;> cases b <;> cases c
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · ext Δ p; exact (nerve_pempty_elim p.2).elim
  · ext Δ p; exact (nerve_pempty_elim p.2).elim
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · ext Δ p; exact (nerve_pempty_elim p.1).elim
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · ext Δ p; exact (nerve_pempty_elim p.1).elim
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]
  · simp [pFunctorMap, D0Comp, D0Hom]

private noncomputable def pFunctor : EnrichedFunctor SSet.{0} D0Obj N2C0 where
  obj a := toN2C0 a
  map := pFunctorMap
  map_id a := by
    cases a <;> exact Category.comp_id _
  map_comp := pFunctor_map_comp

private lemma pFunctor_isTrivialFibration : IsCatDeltaTrivialFibration pFunctor := by
  refine ⟨fun a => ⟨a, rfl⟩, fun a b => ?_⟩
  cases a <;> cases b
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance
  · exact fst_loopE_rlp _
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance
  · change SSet.modelCategoryQuillen.I.rlp (𝟙 _); exact fun _ _ _ _ => inferInstance

private def toDN2 {C : Type} (x : C) : TransportEnrichment discNerveFunctor C := x
private def unN2 {C : Type} (x : TransportEnrichment nerveFunctor.{0, 0} C) : C := x

private noncomputable def uFunctorMap : ∀ a b : Obj3,
    (toDN2 a ⟶[SSet.{0}] toDN2 b) ⟶ D0Hom a b
  | .x, .z => lift ((nerve2Incl Obj3).map (toDN2 .x) (toDN2 .z))
      (falseToLoopE (discNerveFunctor.obj (Cat.of OneObj)))
  | .x, .x => (nerve2Incl Obj3).map (toDN2 .x) (toDN2 .x)
  | .x, .y => (nerve2Incl Obj3).map (toDN2 .x) (toDN2 .y)
  | .y, .x => (nerve2Incl Obj3).map (toDN2 .y) (toDN2 .x)
  | .y, .y => (nerve2Incl Obj3).map (toDN2 .y) (toDN2 .y)
  | .y, .z => (nerve2Incl Obj3).map (toDN2 .y) (toDN2 .z)
  | .z, .x => (nerve2Incl Obj3).map (toDN2 .z) (toDN2 .x)
  | .z, .y => (nerve2Incl Obj3).map (toDN2 .z) (toDN2 .y)
  | .z, .z => (nerve2Incl Obj3).map (toDN2 .z) (toDN2 .z)

private lemma uFunctor_map_comp_xxz :
    eComp SSet.{0} (toDN2 Obj3.x) (toDN2 Obj3.x) (toDN2 Obj3.z) ≫ uFunctorMap .x .z =
      (uFunctorMap .x .x ⊗ₘ uFunctorMap .x .z) ≫ D0Comp .x .x .z := by
  rw [D0Comp_xxz_eq_snd]
  apply CartesianMonoidalCategory.hom_ext
  · have hmc : eComp SSet.{0} (toDN2 Obj3.x) (toDN2 Obj3.x) (toDN2 Obj3.z) ≫
        (nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z) =
        snd _ _ ≫ (nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z) := by
      have h : eComp SSet.{0} (toDN2 Obj3.x) (toDN2 Obj3.x) (toDN2 Obj3.z) ≫
          (nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z) =
          ((nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.x) ⊗ₘ
            (nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z)) ≫
            eComp SSet.{0} (toN2C0 .x) (toN2C0 .x) (toN2C0 .z) :=
        (nerve2Incl Obj3).map_comp (toDN2 Obj3.x) (toDN2 Obj3.x) (toDN2 Obj3.z)
      exact h.trans ((congrArg (_ ≫ ·) N2C0_comp_xxz_eq_snd).trans (tensorHom_snd _ _))
    ext Δ p
    exact congr_arg (fun f => f.app Δ p) hmc
  · ext Δ p; rfl

private lemma uFunctor_map_comp_xyz :
    eComp SSet.{0} (toDN2 Obj3.x) (toDN2 Obj3.y) (toDN2 Obj3.z) ≫ uFunctorMap .x .z =
      (uFunctorMap .x .y ⊗ₘ uFunctorMap .y .z) ≫ D0Comp .x .y .z := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [uFunctorMap, D0Comp, D0Hom, Category.assoc, lift_fst]
    exact (nerve2Incl Obj3).map_comp (toDN2 Obj3.x) (toDN2 Obj3.y) (toDN2 Obj3.z)
  · simp only [uFunctorMap, D0Comp, D0Hom, Category.assoc, lift_snd]
    ext Δ p
    change (falseToLoopE (discNerveFunctor.obj (Cat.of TwoObj))).app Δ p.1 =
      (discNerveToNerve.app (Cat.of TwoObj) ≫ psiTwo).app Δ p.1
    exact (congr_arg (fun f => f.app Δ p.1) disc_comp_psiTwo).symm

private lemma uFunctor_map_comp_xzz :
    eComp SSet.{0} (toDN2 Obj3.x) (toDN2 Obj3.z) (toDN2 Obj3.z) ≫ uFunctorMap .x .z =
      (uFunctorMap .x .z ⊗ₘ uFunctorMap .z .z) ≫ D0Comp .x .z .z := by
  rw [D0Comp_xzz_eq_fst]
  apply CartesianMonoidalCategory.hom_ext
  · have hmc : eComp SSet.{0} (toDN2 Obj3.x) (toDN2 Obj3.z) (toDN2 Obj3.z) ≫
        (nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z) =
        fst _ _ ≫ (nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z) := by
      have h : eComp SSet.{0} (toDN2 Obj3.x) (toDN2 Obj3.z) (toDN2 Obj3.z) ≫
          (nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z) =
          ((nerve2Incl Obj3).map (toDN2 Obj3.x) (toDN2 Obj3.z) ⊗ₘ
            (nerve2Incl Obj3).map (toDN2 Obj3.z) (toDN2 Obj3.z)) ≫
            eComp SSet.{0} (toN2C0 .x) (toN2C0 .z) (toN2C0 .z) :=
        (nerve2Incl Obj3).map_comp (toDN2 Obj3.x) (toDN2 Obj3.z) (toDN2 Obj3.z)
      exact h.trans ((congrArg (_ ≫ ·) N2C0_comp_xzz_eq_fst).trans (tensorHom_fst _ _))
    ext Δ p
    exact congr_arg (fun f => f.app Δ p) hmc
  · ext Δ p; rfl

private lemma uFunctor_map_comp (a b c : Obj3) :
    eComp SSet.{0} (toDN2 a) (toDN2 b) (toDN2 c) ≫ uFunctorMap a c =
      (uFunctorMap a b ⊗ₘ uFunctorMap b c) ≫ D0Comp a b c := by
  cases a <;> cases b <;> cases c
  · exact (nerve2Incl Obj3).map_comp (toDN2 .x) (toDN2 .x) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .x) (toDN2 .x) (toDN2 .y)
  · exact uFunctor_map_comp_xxz
  · exact (nerve2Incl Obj3).map_comp (toDN2 .x) (toDN2 .y) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .x) (toDN2 .y) (toDN2 .y)
  · exact uFunctor_map_comp_xyz
  · ext Δ p; exact (nerve_pempty_elim ((discNerveToNerve.app _).app Δ p.2)).elim
  · ext Δ p; exact (nerve_pempty_elim ((discNerveToNerve.app _).app Δ p.2)).elim
  · exact uFunctor_map_comp_xzz
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .x) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .x) (toDN2 .y)
  · ext Δ p; exact (nerve_pempty_elim ((discNerveToNerve.app _).app Δ p.1)).elim
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .y) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .y) (toDN2 .y)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .y) (toDN2 .z)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .z) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .z) (toDN2 .y)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .y) (toDN2 .z) (toDN2 .z)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .x) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .x) (toDN2 .y)
  · ext Δ p; exact (nerve_pempty_elim ((discNerveToNerve.app _).app Δ p.1)).elim
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .y) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .y) (toDN2 .y)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .y) (toDN2 .z)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .z) (toDN2 .x)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .z) (toDN2 .y)
  · exact (nerve2Incl Obj3).map_comp (toDN2 .z) (toDN2 .z) (toDN2 .z)

private lemma uFunctor_map_id (a : Obj3) :
    eId SSet.{0} (toDN2 a) ≫ uFunctorMap a a = D0Id a := by
  cases a
  · exact (nerve2Incl Obj3).map_id (toDN2 Obj3.x)
  · exact (nerve2Incl Obj3).map_id (toDN2 Obj3.y)
  · exact (nerve2Incl Obj3).map_id (toDN2 Obj3.z)

private noncomputable def uFunctor :
    EnrichedFunctor SSet.{0} (TransportEnrichment discNerveFunctor Obj3) D0Obj where
  obj a := unTransportDisc a
  map a b := uFunctorMap (unTransportDisc a) (unTransportDisc b)
  map_id a := uFunctor_map_id (unTransportDisc a)
  map_comp a b c := uFunctor_map_comp (unTransportDisc a) (unTransportDisc b) (unTransportDisc c)

private lemma uFunctor_comp_pFunctor :
    uFunctor.comp SSet.{0} pFunctor =
      (nerve2Incl Obj3).comp SSet.{0} (EnrichedFunctor.id SSet.{0} N2C0) := by
  refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) (fun a b => ?_)
  change (uFunctorMap (unTransportDisc a) (unTransportDisc b) ≫
      pFunctorMap (unTransportDisc a) (unTransportDisc b)) ≫ eqToHom rfl =
    (nerve2Incl Obj3).map a b ≫ 𝟙 _
  rw [eqToHom_refl, Category.comp_id, Category.comp_id]
  cases a <;> cases b <;> first | exact Category.comp_id _ | exact lift_fst _ _

private lemma N2C0_comp_xyz_eq :
    (eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z)).app (op (mkΔ 1))
      ⟨ComposableArrows.mk₁ TwoHom.a1, ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩ =
    (eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z)).app (op (mkΔ 1))
      ⟨ComposableArrows.mk₁ TwoHom.a2, ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩ := by
  have hfst := Functor.Monoidal.μ_fst nerveFunctor.{0, 0} (Cat.of TwoObj) (Cat.of PUnit)
  let ζ1 : ComposableArrows (TwoObj × PUnit) 1 :=
    (Functor.LaxMonoidal.μ nerveFunctor.{0, 0} (Cat.of TwoObj) (Cat.of PUnit)).app (op (mkΔ 1))
      ⟨ComposableArrows.mk₁ TwoHom.a1, ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩
  let ζ2 : ComposableArrows (TwoObj × PUnit) 1 :=
    (Functor.LaxMonoidal.μ nerveFunctor.{0, 0} (Cat.of TwoObj) (Cat.of PUnit)).app (op (mkΔ 1))
      ⟨ComposableArrows.mk₁ TwoHom.a2, ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩
  have h1_fst : (nerveMap (CategoryTheory.Prod.fst TwoObj PUnit)).app (op (mkΔ 1)) ζ1 =
      ComposableArrows.mk₁ TwoHom.a1 :=
    congr_arg (fun f => f.app (op (mkΔ 1)) ⟨ComposableArrows.mk₁ TwoHom.a1,
      ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩) hfst
  have h2_fst : (nerveMap (CategoryTheory.Prod.fst TwoObj PUnit)).app (op (mkΔ 1)) ζ2 =
      ComposableArrows.mk₁ TwoHom.a2 :=
    congr_arg (fun f => f.app (op (mkΔ 1)) ⟨ComposableArrows.mk₁ TwoHom.a2,
      ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩) hfst
  have h1_obj0 : (ζ1.obj 0).1 = TwoObj.f0 :=
    congr_arg (fun c => c.obj 0) h1_fst
  have h1_obj1 : (ζ1.obj 1).1 = TwoObj.f1 :=
    congr_arg (fun c => c.obj 1) h1_fst
  have h2_obj0 : (ζ2.obj 0).1 = TwoObj.f0 :=
    congr_arg (fun c => c.obj 0) h2_fst
  have h2_obj1 : (ζ2.obj 1).1 = TwoObj.f1 :=
    congr_arg (fun c => c.obj 1) h2_fst
  change (nerveMap collapseFunctor).app (op (mkΔ 1)) ζ1 =
    (nerveMap collapseFunctor).app (op (mkΔ 1)) ζ2
  have hsub : ∀ {u v : OneObj} (h1 h2 : u ⟶ v), h1 = h2 := by
    intro u v h1 h2
    change SingleHom u v at h1 h2
    cases h1 <;> cases h2 <;> rfl
  have hc1 : (nerveMap collapseFunctor).app (op (mkΔ 1)) ζ1 =
      ComposableArrows.mk₁ SingleHom.g := by
    refine ComposableArrows.ext₁ ?_ ?_ ?_
    · change collapseFunctor.obj (ζ1.obj 0) = OneObj.f0
      simp [collapseFunctor, h1_obj0]
    · change collapseFunctor.obj (ζ1.obj 1) = OneObj.f1
      simp [collapseFunctor, h1_obj1]
    · exact hsub _ _
  have hc2 : (nerveMap collapseFunctor).app (op (mkΔ 1)) ζ2 =
      ComposableArrows.mk₁ SingleHom.g := by
    refine ComposableArrows.ext₁ ?_ ?_ ?_
    · change collapseFunctor.obj (ζ2.obj 0) = OneObj.f0
      simp [collapseFunctor, h2_obj0]
    · change collapseFunctor.obj (ζ2.obj 1) = OneObj.f1
      simp [collapseFunctor, h2_obj1]
    · exact hsub _ _
  exact hc1.trans hc2.symm

private lemma not_all_nerve2Incl_cofibration :
    ¬ ∀ (C : Type) [EnrichedCategory Cat.{0, 0} C],
      IsCatDeltaCofibration (nerve2Incl C) := by
  intro hall
  have hcof := hall Obj3
  obtain ⟨L, _, hLp⟩ :=
    hcof D0Obj N2C0 pFunctor pFunctor_isTrivialFibration uFunctor
      (EnrichedFunctor.id SSet.{0} N2C0) uFunctor_comp_pFunctor
  rcases L with ⟨L_obj, L_map, L_id, L_comp⟩
  have hobj : L_obj = id := congrArg EnrichedFunctor.obj hLp
  subst hobj
  have hmap_eq : ∀ {F G : EnrichedFunctor SSet.{0} N2C0 N2C0} (h : F = G)
      (hF : F.obj = id) (hG : G.obj = id) (a b : N2C0),
      F.map a b ≫ eqToHom (by rw [hF, hG]) = G.map a b := by
    rintro F _ rfl _ _ a b
    simp
  have hxy : L_map (toN2C0 .x) (toN2C0 .y) = 𝟙 _ := by
    have h := hmap_eq hLp rfl rfl (toN2C0 .x) (toN2C0 .y)
    change (L_map (toN2C0 .x) (toN2C0 .y) ≫ 𝟙 _) ≫ eqToHom rfl = 𝟙 _ at h
    simpa using h
  have hyz : L_map (toN2C0 .y) (toN2C0 .z) = 𝟙 _ := by
    have h := hmap_eq hLp rfl rfl (toN2C0 .y) (toN2C0 .z)
    change (L_map (toN2C0 .y) (toN2C0 .z) ≫ 𝟙 _) ≫ eqToHom rfl = 𝟙 _ at h
    simpa using h
  have hcomp_eq : eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z) ≫
      L_map (toN2C0 .x) (toN2C0 .z) = D0Comp .x .y .z := by
    have h : eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z) ≫
        L_map (toN2C0 .x) (toN2C0 .z) =
        ((L_map (toN2C0 .x) (toN2C0 .y) : (toN2C0 .x ⟶[SSet.{0}] toN2C0 .y) ⟶ _) ⊗ₘ
          (L_map (toN2C0 .y) (toN2C0 .z) : (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z) ⟶ _)) ≫
          D0Comp .x .y .z :=
      L_comp (toN2C0 .x) (toN2C0 .y) (toN2C0 .z)
    exact h.trans ((congrArg (· ≫ D0Comp .x .y .z)
      ((congrArg₂ (· ⊗ₘ ·) hxy hyz).trans (MonoidalCategory.id_tensorHom_id _ _))).trans
      (Category.id_comp _))
  let p1 : ((toN2C0 .x ⟶[SSet.{0}] toN2C0 .y) ⊗
      (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z)).obj (op (mkΔ 1)) :=
    ⟨ComposableArrows.mk₁ TwoHom.a1, ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩
  let p2 : ((toN2C0 .x ⟶[SSet.{0}] toN2C0 .y) ⊗
      (toN2C0 .y ⟶[SSet.{0}] toN2C0 .z)).obj (op (mkΔ 1)) :=
    ⟨ComposableArrows.mk₁ TwoHom.a2, ComposableArrows.mk₁ (𝟙 PUnit.unit)⟩
  have heq1 := congr_arg (fun f => (f.app (op (mkΔ 1)) p1).2 0 1 (by decide)) hcomp_eq
  have heq2 := congr_arg (fun f => (f.app (op (mkΔ 1)) p2).2 0 1 (by decide)) hcomp_eq
  have hsame :
      ((eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z) ≫
          L_map (toN2C0 .x) (toN2C0 .z)).app (op (mkΔ 1)) p1).2 0 1 (by decide) =
      ((eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z) ≫
          L_map (toN2C0 .x) (toN2C0 .z)).app (op (mkΔ 1)) p2).2 0 1 (by decide) := by
    change ((L_map (toN2C0 .x) (toN2C0 .z)).app (op (mkΔ 1))
        ((eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z)).app (op (mkΔ 1)) p1)).2
        0 1 (by decide) =
      ((L_map (toN2C0 .x) (toN2C0 .z)).app (op (mkΔ 1))
        ((eComp SSet.{0} (toN2C0 .x) (toN2C0 .y) (toN2C0 .z)).app (op (mkΔ 1)) p2)).2
        0 1 (by decide)
    rw [N2C0_comp_xyz_eq]
  have hfalse : ((D0Comp .x .y .z).app (op (mkΔ 1)) p1).2 0 1 (by decide) = false := rfl
  have htrue : ((D0Comp .x .y .z).app (op (mkΔ 1)) p2).2 0 1 (by decide) = true := rfl
  have hcontra : false = true :=
    hfalse.symm.trans (heq1.symm.trans (hsame.trans (heq2.trans htrue)))
  exact Bool.false_ne_true hcontra

/-! ### Section 2: Sufficient condition ensuring `N_2(i)` is a cofibration -/

private def IsDiscreteCat (X : Cat.{0, 0}) : Prop :=
  ∀ (f g : X) (η : f ⟶ g), ∃ h : f = g, η = eqToHom h

private lemma isIso_counit_of_isDiscreteCat {X : Cat.{0, 0}} (hX : IsDiscreteCat X) :
    IsIso (Cat.typeToCatObjectsAdj.counit.app X) := by
  let invF : X ⥤ Discrete X :=
    { obj := Discrete.mk
      map := fun {f g} η => Discrete.eqToHom (Classical.choose (hX f g η))
      map_id := fun _ => Subsingleton.elim _ _
      map_comp := fun _ _ => Subsingleton.elim _ _ }
  refine ⟨⟨invF.toCatHom, ?_, ?_⟩⟩
  · apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun a b _ =>
      Subsingleton.elim (α := Discrete.mk a.as ⟶ Discrete.mk b.as) _ _)
  · apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun f g η => ?_)
    have hspec := Classical.choose_spec (hX f g η)
    refine eq_eqToHom_comp_eqToHom ?_
    exact hspec.symm

private lemma isIso_discNerveToNerve_of_isDiscreteCat {X : Cat.{0, 0}} (hX : IsDiscreteCat X) :
    IsIso (discNerveToNerve.app X) := by
  have := isIso_counit_of_isDiscreteCat hX
  change IsIso (nerveFunctor.{0, 0}.map (Cat.typeToCatObjectsAdj.counit.app X) ≫ 𝟙 _)
  infer_instance

private lemma mono_discNerveToNerve (X : Cat.{0, 0}) :
    Mono (discNerveToNerve.app X) := by
  have : ∀ Δ : SimplexCategoryᵒᵖ, Mono ((discNerveToNerve.app X).app Δ) := fun Δ => by
    rw [mono_iff_injective]
    intro σ τ h
    refine CategoryTheory.Functor.ext (fun k => ?_) (fun i j _ =>
      Subsingleton.elim (α := Discrete.mk (σ.obj i).as ⟶ Discrete.mk (σ.obj j).as) _ _)
    exact Discrete.ext (congr_arg (fun c => c.obj k) h)
  exact NatTrans.mono_of_mono_app (discNerveToNerve.app X)

private lemma nerve_eq_of_isDiscrete_subsingleton {X : Cat.{0, 0}} {Δ : SimplexCategoryᵒᵖ}
    (hobj : ∀ f g : X, f = g)
    (hdisc : ∀ (f g : X) (η : f ⟶ g), ∃ h : f = g, η = eqToHom h)
    (σ τ : (nerveFunctor.{0, 0}.obj X).obj Δ) : σ = τ := by
  refine CategoryTheory.Functor.ext (fun k => hobj _ _) (fun i j hij => ?_)
  obtain ⟨heq1, h1⟩ := hdisc _ _ (σ.map hij)
  obtain ⟨heq2, h2⟩ := hdisc _ _ (τ.map hij)
  rw [h1, h2, eqToHom_trans, eqToHom_trans]

private lemma hasIsolatedNonDiscreteHoms_cofibration (C : Type) [EnrichedCategory Cat.{0, 0} C]
    (hC : HasIsolatedNonDiscreteHoms C) :
    IsCatDeltaCofibration (nerve2Incl C) := by
  classical
  intro D E _ _ p hp u v hcomm
  have hobj : ∀ x : TransportEnrichment nerveFunctor.{0, 0} C,
      p.obj (u.obj (toDN2 (unN2 x))) = v.obj x :=
    fun x => congrFun (congrArg EnrichedFunctor.obj hcomm) (toDN2 (unN2 x))
  -- For each (a, b), build a lift Lmap a b : (a ⟶[SSet] b) ⟶ D(u a, u b)
  have hex_lift : ∀ a b : TransportEnrichment nerveFunctor.{0, 0} C,
      ∃ L : (a ⟶[SSet.{0}] b) ⟶ (u.obj (toDN2 (unN2 a)) ⟶[SSet.{0}] u.obj (toDN2 (unN2 b))),
        (nerve2Incl C).map (toDN2 (unN2 a)) (toDN2 (unN2 b)) ≫ L =
          u.map (toDN2 (unN2 a)) (toDN2 (unN2 b)) ∧
        L ≫ p.map (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 b))) ≫
          eqToHom (by rw [hobj a, hobj b]) = v.map a b := by
    intro a b
    let aD : TransportEnrichment discNerveFunctor C := toDN2 (unN2 a)
    let bD : TransportEnrichment discNerveFunctor C := toDN2 (unN2 b)
    have hsq_eq : u.map aD bD ≫ p.map (u.obj aD) (u.obj bD) ≫
        eqToHom (by rw [hobj a, hobj b]) =
        (nerve2Incl C).map aD bD ≫ v.map a b := by
      have h1 : ∀ (F G : EnrichedFunctor SSet.{0} (TransportEnrichment discNerveFunctor C) E)
          (hFG : F = G) (hF : F.obj aD = G.obj aD) (hF' : F.obj bD = G.obj bD),
          F.map aD bD ≫ eqToHom (by rw [hF, hF']) = G.map aD bD := by
        rintro F _ rfl _ _; simp
      have h2 := h1 (u.comp SSet.{0} p) ((nerve2Incl C).comp SSet.{0} v) hcomm (hobj a) (hobj b)
      change (u.map aD bD ≫ p.map (u.obj aD) (u.obj bD)) ≫ eqToHom (by rw [hobj a, hobj b]) =
          (nerve2Incl C).map aD bD ≫ v.map a b at h2
      exact (Category.assoc _ _ _).symm.trans h2
    have hp_mono_rlp :
        (MorphismProperty.monomorphisms SSet.{0}).rlp (p.map (u.obj aD) (u.obj bD)) := by
      rw [SSet.rlp_monomorphisms]
      exact hp.2 (u.obj aD) (u.obj bD)
    have hmono : Mono ((nerve2Incl C).map aD bD) :=
      mono_discNerveToNerve (unN2 a ⟶[Cat.{0, 0}] unN2 b)
    have hlp : HasLiftingProperty ((nerve2Incl C).map aD bD) (p.map (u.obj aD) (u.obj bD)) :=
      hp_mono_rlp _ hmono
    let v' : (a ⟶[SSet.{0}] b) ⟶ (p.obj (u.obj aD) ⟶[SSet.{0}] p.obj (u.obj bD)) :=
      v.map a b ≫ eqToHom (by rw [hobj a, hobj b])
    have sq : CommSq (u.map aD bD) ((nerve2Incl C).map aD bD)
        (p.map (u.obj aD) (u.obj bD)) v' := by
      refine ⟨?_⟩
      calc u.map aD bD ≫ p.map (u.obj aD) (u.obj bD)
          = (u.map aD bD ≫ p.map (u.obj aD) (u.obj bD) ≫ eqToHom (by rw [hobj a, hobj b])) ≫
              eqToHom (by rw [hobj a, hobj b]) := by simp [Category.assoc]
        _ = ((nerve2Incl C).map aD bD ≫ v.map a b) ≫ eqToHom (by rw [hobj a, hobj b]) := by
              rw [hsq_eq]
        _ = (nerve2Incl C).map aD bD ≫ v' := Category.assoc _ _ _
    have : sq.HasLift := hlp.sq_hasLift sq
    refine ⟨sq.lift, sq.fac_left, ?_⟩
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ eqToHom (by rw [hobj a, hobj b])) sq.fac_right).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (v.map a b ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))))
  let Lmap : ∀ a b : TransportEnrichment nerveFunctor.{0, 0} C,
      (a ⟶[SSet.{0}] b) ⟶ (u.obj (toDN2 (unN2 a)) ⟶[SSet.{0}] u.obj (toDN2 (unN2 b))) :=
    fun a b => Classical.choose (hex_lift a b)
  have hL_left : ∀ a b : TransportEnrichment nerveFunctor.{0, 0} C,
      (nerve2Incl C).map (toDN2 (unN2 a)) (toDN2 (unN2 b)) ≫ Lmap a b =
        u.map (toDN2 (unN2 a)) (toDN2 (unN2 b)) :=
    fun a b => (Classical.choose_spec (hex_lift a b)).1
  have hL_right : ∀ a b : TransportEnrichment nerveFunctor.{0, 0} C,
      Lmap a b ≫ p.map (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 b))) ≫
        eqToHom (by rw [hobj a, hobj b]) = v.map a b :=
    fun a b => (Classical.choose_spec (hex_lift a b)).2
  have hL_id : ∀ a : TransportEnrichment nerveFunctor.{0, 0} C,
      eId SSet.{0} a ≫ Lmap a a = eId SSet.{0} (u.obj (toDN2 (unN2 a))) := by
    intro a
    have hid : eId SSet.{0} (toDN2 (unN2 a)) ≫
        (nerve2Incl C).map (toDN2 (unN2 a)) (toDN2 (unN2 a)) = eId SSet.{0} a :=
      (nerve2Incl C).map_id (toDN2 (unN2 a))
    calc eId SSet.{0} a ≫ Lmap a a
        = (eId SSet.{0} (toDN2 (unN2 a)) ≫
            (nerve2Incl C).map (toDN2 (unN2 a)) (toDN2 (unN2 a))) ≫ Lmap a a :=
          congrArg (· ≫ Lmap a a) hid.symm
      _ = eId SSet.{0} (toDN2 (unN2 a)) ≫
            ((nerve2Incl C).map (toDN2 (unN2 a)) (toDN2 (unN2 a)) ≫ Lmap a a) :=
          Category.assoc _ _ _
      _ = eId SSet.{0} (toDN2 (unN2 a)) ≫ u.map (toDN2 (unN2 a)) (toDN2 (unN2 a)) :=
          congrArg (eId SSet.{0} (toDN2 (unN2 a)) ≫ ·) (hL_left a a)
      _ = eId SSet.{0} (u.obj (toDN2 (unN2 a))) := u.map_id (toDN2 (unN2 a))
  let L : EnrichedFunctor SSet.{0} (TransportEnrichment nerveFunctor.{0, 0} C) D :=
    { obj := fun a => u.obj (toDN2 (unN2 a))
      map := Lmap
      map_id := hL_id
      map_comp := fun a b c => by
        by_cases hab : IsDiscreteCat (unN2 a ⟶[Cat.{0, 0}] unN2 b)
        · by_cases hbc : IsDiscreteCat (unN2 b ⟶[Cat.{0, 0}] unN2 c)
          · -- Both hom-categories are discrete: cancel the isomorphism i_ab ⊗ₘ i_bc
            let iab : (toDN2 (unN2 a) ⟶[SSet.{0}] toDN2 (unN2 b)) ⟶ (a ⟶[SSet.{0}] b) :=
              (nerve2Incl C).map (toDN2 (unN2 a)) (toDN2 (unN2 b))
            let ibc : (toDN2 (unN2 b) ⟶[SSet.{0}] toDN2 (unN2 c)) ⟶ (b ⟶[SSet.{0}] c) :=
              (nerve2Incl C).map (toDN2 (unN2 b)) (toDN2 (unN2 c))
            let iac : (toDN2 (unN2 a) ⟶[SSet.{0}] toDN2 (unN2 c)) ⟶ (a ⟶[SSet.{0}] c) :=
              (nerve2Incl C).map (toDN2 (unN2 a)) (toDN2 (unN2 c))
            have : IsIso iab := isIso_discNerveToNerve_of_isDiscreteCat hab
            have : IsIso ibc := isIso_discNerveToNerve_of_isDiscreteCat hbc
            rw [← cancel_epi (iab ⊗ₘ ibc)]
            have hmc : eComp SSet.{0} (toDN2 (unN2 a)) (toDN2 (unN2 b)) (toDN2 (unN2 c)) ≫ iac =
                (iab ⊗ₘ ibc) ≫ eComp SSet.{0} a b c :=
              (nerve2Incl C).map_comp (toDN2 (unN2 a)) (toDN2 (unN2 b)) (toDN2 (unN2 c))
            have hLab : iab ≫ Lmap a b = u.map (toDN2 (unN2 a)) (toDN2 (unN2 b)) := hL_left a b
            have hLbc : ibc ≫ Lmap b c = u.map (toDN2 (unN2 b)) (toDN2 (unN2 c)) := hL_left b c
            have hLac : iac ≫ Lmap a c = u.map (toDN2 (unN2 a)) (toDN2 (unN2 c)) := hL_left a c
            calc (iab ⊗ₘ ibc) ≫ eComp SSet.{0} a b c ≫ Lmap a c
                = ((iab ⊗ₘ ibc) ≫ eComp SSet.{0} a b c) ≫ Lmap a c :=
                    (Category.assoc _ _ _).symm
              _ = (eComp SSet.{0} (toDN2 (unN2 a)) (toDN2 (unN2 b)) (toDN2 (unN2 c)) ≫ iac) ≫
                    Lmap a c := by rw [hmc]
              _ = eComp SSet.{0} (toDN2 (unN2 a)) (toDN2 (unN2 b)) (toDN2 (unN2 c)) ≫
                    (iac ≫ Lmap a c) := Category.assoc _ _ _
              _ = eComp SSet.{0} (toDN2 (unN2 a)) (toDN2 (unN2 b)) (toDN2 (unN2 c)) ≫
                    u.map (toDN2 (unN2 a)) (toDN2 (unN2 c)) := by rw [hLac]
              _ = (u.map (toDN2 (unN2 a)) (toDN2 (unN2 b)) ⊗ₘ
                    u.map (toDN2 (unN2 b)) (toDN2 (unN2 c))) ≫
                    eComp SSet.{0} (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 b)))
                      (u.obj (toDN2 (unN2 c))) :=
                    u.map_comp (toDN2 (unN2 a)) (toDN2 (unN2 b)) (toDN2 (unN2 c))
              _ = ((iab ≫ Lmap a b) ⊗ₘ (ibc ≫ Lmap b c)) ≫
                    eComp SSet.{0} (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 b)))
                      (u.obj (toDN2 (unN2 c))) := by rw [hLab, hLbc]
              _ = (iab ⊗ₘ ibc) ≫ (Lmap a b ⊗ₘ Lmap b c) ≫
                    eComp SSet.{0} (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 b)))
                      (u.obj (toDN2 (unN2 c))) := by
                    rw [← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
          · -- b ⟶[Cat] c is non-discrete: force a = b and σ = eId a
            have hnd : ∃ (f g : (unN2 b ⟶[Cat.{0, 0}] unN2 c)) (η : f ⟶ g),
                ¬ ∃ h : f = g, η = eqToHom h := by
              by_contra h
              apply hbc
              intro f g η
              by_contra hne
              exact h ⟨f, g, η, hne⟩
            obtain ⟨hno_in, hid_b, hdisc_b, _, _, _⟩ := hC (unN2 b) (unN2 c) hnd
            apply NatTrans.ext
            funext Δ
            ext ⟨σ, τ⟩
            have hne_ab : Nonempty (unN2 a ⟶[Cat.{0, 0}] unN2 b) := ⟨σ.obj ⟨0, Nat.succ_pos _⟩⟩
            have hab_eq : a = b := by
              by_contra hne
              exact (hno_in (unN2 a) hne).false hne_ab.some
            subst hab_eq
            have hσ : σ = (eId SSet.{0} a).app Δ PUnit.unit :=
              nerve_eq_of_isDiscrete_subsingleton
                (fun f g => (hid_b f).trans (hid_b g).symm) hdisc_b _ _
            rw [hσ]
            have h1 := congr_arg (fun f => f.app Δ τ)
              (congrArg (· ≫ Lmap a c) (e_id_comp SSet.{0} a c))
            have h2 := congr_arg (fun f => f.app Δ ((Lmap a c).app Δ τ))
              (e_id_comp SSet.{0} (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 c))))
            have h3 : (Lmap a a).app Δ ((eId SSet.{0} a).app Δ PUnit.unit) =
                (eId SSet.{0} (u.obj (toDN2 (unN2 a)))).app Δ PUnit.unit :=
              congr_arg (fun f => f.app Δ PUnit.unit) (hL_id a)
            change (Lmap a c).app Δ
                ((eComp SSet.{0} a a c).app Δ ⟨(eId SSet.{0} a).app Δ PUnit.unit, τ⟩) =
              (eComp SSet.{0} (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 a)))
                  (u.obj (toDN2 (unN2 c)))).app Δ
                ⟨(Lmap a a).app Δ ((eId SSet.{0} a).app Δ PUnit.unit),
                  (Lmap a c).app Δ τ⟩
            rw [h3]
            exact h1.trans h2.symm
        · -- a ⟶[Cat] b is non-discrete: force b = c and τ = eId b
          have hnd : ∃ (f g : (unN2 a ⟶[Cat.{0, 0}] unN2 b)) (η : f ⟶ g),
              ¬ ∃ h : f = g, η = eqToHom h := by
            by_contra h
            apply hab
            intro f g η
            by_contra hne
            exact h ⟨f, g, η, hne⟩
          obtain ⟨_, _, _, hno_out, hid_b, hdisc_b⟩ := hC (unN2 a) (unN2 b) hnd
          apply NatTrans.ext
          funext Δ
          ext ⟨σ, τ⟩
          have hne_bc : Nonempty (unN2 b ⟶[Cat.{0, 0}] unN2 c) := ⟨τ.obj ⟨0, Nat.succ_pos _⟩⟩
          have hbc_eq : b = c := by
            by_contra hne
            exact (hno_out (unN2 c) (Ne.symm hne)).false hne_bc.some
          subst hbc_eq
          have hτ : τ = (eId SSet.{0} b).app Δ PUnit.unit :=
            nerve_eq_of_isDiscrete_subsingleton
              (fun f g => (hid_b f).trans (hid_b g).symm) hdisc_b _ _
          rw [hτ]
          have h1 := congr_arg (fun f => f.app Δ σ)
            (congrArg (· ≫ Lmap a b) (e_comp_id SSet.{0} a b))
          have h2 := congr_arg (fun f => f.app Δ ((Lmap a b).app Δ σ))
            (e_comp_id SSet.{0} (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 b))))
          have h3 : (Lmap b b).app Δ ((eId SSet.{0} b).app Δ PUnit.unit) =
              (eId SSet.{0} (u.obj (toDN2 (unN2 b)))).app Δ PUnit.unit :=
            congr_arg (fun f => f.app Δ PUnit.unit) (hL_id b)
          change (Lmap a b).app Δ
              ((eComp SSet.{0} a b b).app Δ ⟨σ, (eId SSet.{0} b).app Δ PUnit.unit⟩) =
            (eComp SSet.{0} (u.obj (toDN2 (unN2 a))) (u.obj (toDN2 (unN2 b)))
                (u.obj (toDN2 (unN2 b)))).app Δ
              ⟨(Lmap a b).app Δ σ,
                (Lmap b b).app Δ ((eId SSet.{0} b).app Δ PUnit.unit)⟩
          rw [h3]
          exact h1.trans h2.symm }
  refine ⟨L, ?_, ?_⟩
  · refine EnrichedFunctor.ext SSet.{0} (fun _ => rfl) (fun a b => ?_)
    change ((nerve2Incl C).map a b ≫ Lmap (toN2 (unTransportDisc a)) (toN2 (unTransportDisc b))) ≫
        eqToHom rfl = u.map a b
    rw [eqToHom_refl, Category.comp_id]
    exact hL_left (toN2 (unTransportDisc a)) (toN2 (unTransportDisc b))
  · refine EnrichedFunctor.ext SSet.{0} hobj (fun a b => ?_)
    simpa [EnrichedFunctor.comp, L, Category.assoc] using hL_right a b

/-! ### Section 3: Non-vacuity of `HasIsolatedNonDiscreteHoms` -/

private inductive Obj2 : Type where
  | x
  | y

private def homObj2 : Obj2 → Obj2 → Cat.{0, 0}
  | .x, .x => Cat.of PUnit
  | .y, .y => Cat.of PUnit
  | .x, .y => Cat.of OneObj
  | .y, .x => Cat.of PEmpty

private def compObj2 : ∀ a b c : Obj2, homObj2 a b ⊗ homObj2 b c ⟶ homObj2 a c
  | .x, .x, .x => (CategoryTheory.Prod.snd PUnit PUnit).toCatHom
  | .x, .x, .y => (CategoryTheory.Prod.snd PUnit OneObj).toCatHom
  | .x, .y, .x => (emptyRightFunctor OneObj PUnit).toCatHom
  | .x, .y, .y => (CategoryTheory.Prod.fst OneObj PUnit).toCatHom
  | .y, .x, _ => (emptyLeftFunctor _ _).toCatHom
  | .y, .y, .x => (CategoryTheory.Prod.snd PUnit PEmpty).toCatHom
  | .y, .y, .y => (CategoryTheory.Prod.snd PUnit PUnit).toCatHom

private def idObj2 : ∀ a : Obj2, 𝟙_ Cat.{0, 0} ⟶ homObj2 a a
  | .x => (Cat.fromChosenTerminalEquiv.symm PUnit.unit).toCatHom
  | .y => (Cat.fromChosenTerminalEquiv.symm PUnit.unit).toCatHom

private instance instEnrichedObj2 : EnrichedCategory Cat.{0, 0} Obj2 where
  Hom := homObj2
  id := idObj2
  comp := compObj2
  id_comp a b := by
    cases a <;> cases b <;>
    · apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun u => ?_) (fun u v f => ?_)
      · first | exact u.elim | rfl
      · first
        | exact u.elim
        | (change _ = 𝟙 _ ≫ f ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id]; rfl)
  comp_id a b := by
    cases a <;> cases b <;>
    · apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun u => ?_) (fun u v f => ?_)
      · first | exact u.elim | rfl
      · first
        | exact u.elim
        | (change _ = 𝟙 _ ≫ f ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id]; rfl)
  assoc a b c d := by
    cases a <;> cases b <;> cases c <;> cases d <;>
    · apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun u => ?_) (fun u v f => ?_)
      · first
        | exact u.1.elim
        | exact u.2.1.elim
        | exact u.2.2.elim
        | rfl
      · first
        | exact u.1.elim
        | exact u.2.1.elim
        | exact u.2.2.elim
        | (refine eq_eqToHom_comp_eqToHom ?_; rfl)

private lemma exists_nonDiscrete_isolated :
    ∃ (C : Type) (_ : EnrichedCategory Cat.{0, 0} C),
      HasIsolatedNonDiscreteHoms C ∧
      ∃ (a b : C) (f g : (a ⟶[Cat.{0, 0}] b)) (η : f ⟶ g), ¬ ∃ h : f = g, η = eqToHom h := by
  refine ⟨Obj2, instEnrichedObj2, ?_, .x, .y, OneObj.f0, OneObj.f1, SingleHom.g, ?_⟩
  · intro a b hnd
    cases a <;> cases b
    · rcases hnd with ⟨f, g, η, hne⟩
      exfalso
      change PUnit at f g
      cases f; cases g
      exact hne ⟨rfl, Subsingleton.elim (α := PUnit.unit ⟶ PUnit.unit) _ _⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc; cases c
        · exact (hc rfl).elim
        · exact inferInstanceAs (IsEmpty PEmpty)
      · intro f
        change PUnit at f
        cases f; rfl
      · intro f g η
        change PUnit at f g
        cases f; cases g
        exact ⟨rfl, Subsingleton.elim (α := PUnit.unit ⟶ PUnit.unit) _ _⟩
      · intro c hc; cases c
        · exact inferInstanceAs (IsEmpty PEmpty)
        · exact (hc rfl).elim
      · intro g
        change PUnit at g
        cases g; rfl
      · intro f g η
        change PUnit at f g
        cases f; cases g
        exact ⟨rfl, Subsingleton.elim (α := PUnit.unit ⟶ PUnit.unit) _ _⟩
    · rcases hnd with ⟨f, _, _, _⟩; exact f.elim
    · rcases hnd with ⟨f, g, η, hne⟩
      exfalso
      change PUnit at f g
      cases f; cases g
      exact hne ⟨rfl, Subsingleton.elim (α := PUnit.unit ⟶ PUnit.unit) _ _⟩
  · rintro ⟨h, _⟩
    exact OneObj.noConfusion h

end OMA.Proof_mo_333398


theorem OMA.solution : type_of% @OMA.S_mo_333398.main :=
  ⟨OMA.Proof_mo_333398.not_all_nerve2Incl_cofibration,
    OMA.Proof_mo_333398.hasIsolatedNonDiscreteHoms_cofibration,
    OMA.Proof_mo_333398.exists_nonDiscrete_isolated⟩
