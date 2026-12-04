import OMAStatements.S_mo_504139

open CategoryTheory
open scoped unitInterval

namespace OMA.S_mo_504139

universe w u

inductive Two : Type w
  | a | b

inductive Edge : Two.{w} → Two.{w} → Type w
  | aa : Edge .a .a
  | ab : Edge .a .b
  | bb : Edge .b .b

instance : SmallCategory Two.{w} where
  Hom := Edge
  id i := match i with | .a => .aa | .b => .bb
  comp f g := match f, g with
    | .aa, .aa => .aa
    | .aa, .ab => .ab
    | .ab, .bb => .ab
    | .bb, .bb => .bb
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

abbrev e : Two.a.{w} ⟶ Two.b.{w} := Edge.ab

abbrev spanObj (A B : TopCat.{u}) : Two.{w} → TopCat.{u}
  | .a => A
  | .b => B

abbrev walking {A B : TopCat.{u}} (p : A ⟶ B) : Two.{w} ⥤ TopCat.{u} where
  obj := spanObj A B
  map {i j} e := match e with
    | Edge.aa => 𝟙 A
    | Edge.ab => p
    | Edge.bb => 𝟙 B
  map_id i := by cases i <;> rfl
  map_comp f g := by
    change Edge _ _ at f g
    cases f <;> cases g <;> exact (Category.id_comp _).symm

abbrev A : TopCat.{u} := TopCat.of (ULift.{u} ↥unitInterval)
abbrev B : TopCat.{u} := TopCat.of PUnit.{u+1}
abbrev collapse : A.{u} ⟶ B.{u} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)

abbrev witness : Two.{w} ⥤ TopCat.{u} := walking collapse
abbrev cover : Two.{w} ⥤ TopCat.{u} := walking (𝟙 A)
def twoNat {F G : Two.{w} ⥤ TopCat.{u}}
    (f : F.obj .a ⟶ G.obj .a) (g : F.obj .b ⟶ G.obj .b)
    (h : F.map e ≫ g = f ≫ G.map e) : F ⟶ G where
  app i := match i with | .a => f | .b => g
  naturality i j q := by
    change Edge _ _ at q
    cases q with
    | aa => change F.map (𝟙 Two.a) ≫ f = f ≫ G.map (𝟙 Two.a); simp
    | ab => exact h
    | bb => change F.map (𝟙 Two.b) ≫ g = g ≫ G.map (𝟙 Two.b); simp

def projection : cover.{w,u} ⟶ witness.{w,u} :=
  twoNat (𝟙 A) collapse rfl

abbrev origin : A.{u} := ULift.up 0

def scale : C(↥unitInterval × A.{u}, A.{u}) where
  toFun z := ULift.up (z.1 * z.2.down)
  continuous_toFun := by
    apply continuous_uliftUp.comp
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))

@[simp] lemma scale_zero (x : A.{u}) : scale (0, x) = origin := by
  change ULift.up (0 * x.down) = ULift.up 0
  rw [zero_mul]

@[simp] lemma scale_one (x : A.{u}) : scale (1, x) = x := by
  change ULift.up (1 * x.down) = x
  rw [one_mul]

lemma collapse_fibration : IsHurewiczFibration collapse.{u} := by
  intro Z
  constructor
  intro f g s
  apply CommSq.HasLift.mk'
  refine ⟨TopCat.ofHom (f.hom.comp ContinuousMap.snd), ?_, ?_⟩
  · rfl
  · apply TopCat.Hom.ext
    apply ContinuousMap.ext
    intro x
    exact Subsingleton.elim _ _

lemma projection_equiv : PointwiseHomotopyEquivalence projection.{w,u} := by
  intro i
  cases i with
  | a =>
    change ∃ g : A.{u} ⟶ A.{u},
      Nonempty (TopCat.Homotopy (𝟙 A ≫ g) (𝟙 A)) ∧
      Nonempty (TopCat.Homotopy (g ≫ 𝟙 A) (𝟙 A))
    refine ⟨𝟙 A, ?_, ?_⟩ <;> simpa only [Category.id_comp] using
      (show Nonempty (TopCat.Homotopy (𝟙 A.{u}) (𝟙 A)) from
        ⟨ContinuousMap.Homotopy.refl _⟩)
  | b =>
    change ∃ g : B.{u} ⟶ A.{u},
      Nonempty (TopCat.Homotopy (collapse ≫ g) (𝟙 A)) ∧
      Nonempty (TopCat.Homotopy (g ≫ collapse) (𝟙 B))
    refine ⟨TopCat.ofHom (ContinuousMap.const _ origin), ⟨?_⟩, ⟨?_⟩⟩
    · exact { toContinuousMap := scale, map_zero_left := scale_zero, map_one_left := scale_one }
    · exact { toContinuousMap := ContinuousMap.const _ PUnit.unit,
              map_zero_left := fun _ => Subsingleton.elim _ _,
              map_one_left := fun _ => Subsingleton.elim _ _ }

lemma not_cofibrant : ¬ ProjectivelyCofibrant witness.{w,u} := by
  intro h
  obtain ⟨ξ, he⟩ := h cover witness projection (𝟙 witness) projection_equiv (by
    intro i
    cases i with
    | a => change IsHurewiczFibration (𝟙 A); intro Z; infer_instance
    | b => exact collapse_fibration)
  have ha := congrArg (fun τ : witness.{w,u} ⟶ witness.{w,u} => τ.app Two.a) he
  change ξ.app Two.a ≫ 𝟙 A = 𝟙 A at ha
  rw [Category.comp_id] at ha
  have hn := ξ.naturality e
  change collapse ≫ ξ.app Two.b = ξ.app Two.a ≫ 𝟙 A at hn
  rw [ha, Category.id_comp] at hn
  have hx (s : A.{u}) := congrArg (fun f : A.{u} ⟶ A.{u} => f.hom s) hn
  have hend : (ULift.up 1 : A.{u}) = origin := (hx (ULift.up 1)).symm.trans (hx origin)
  have hbad : (1 : ℝ) = 0 := congrArg (fun z : A.{u} => (z.down : ℝ)) hend
  exact one_ne_zero hbad

lemma natural_at {F G : Two.{w} ⥤ TopCat.{u}} (f : F ⟶ G) (a : F.obj Two.a) :
    (f.app Two.b).hom ((F.map e).hom a) = (G.map e).hom ((f.app Two.a).hom a) :=
  congrArg (fun m : F.obj Two.a ⟶ G.obj Two.b => m.hom a) (f.naturality e)

lemma weak_witness (X Y : Two.{w} ⥤ TopCat.{u}) (θ : X ⟶ Y)
    (φ : witness.{w,u} ⟶ Y) (hθ : PointwiseHomotopyEquivalence θ) :
    ∃ ξ : witness.{w,u} ⟶ X, DiagramHomotopic (ξ ≫ θ) φ := by
  obtain ⟨g, _, ⟨H⟩⟩ := hθ Two.a
  let y := (φ.app Two.a).hom origin
  let x := g.hom y
  let ξ : witness.{w,u} ⟶ X := twoNat
    (TopCat.ofHom (ContinuousMap.const A x))
    (TopCat.ofHom (ContinuousMap.const B ((X.map e).hom x))) rfl
  let c : C(A, Y.obj Two.a) := ContinuousMap.const A y
  let H₁a : ContinuousMap.Homotopy (((ξ ≫ θ).app Two.a).hom) c :=
    { toContinuousMap := H.toContinuousMap.comp (ContinuousMap.fst.prodMk (ContinuousMap.const _ y))
      map_zero_left := fun _ => H.apply_zero y
      map_one_left := fun _ => H.apply_one y }
  let H₁b : ContinuousMap.Homotopy (((ξ ≫ θ).app Two.b).hom) (φ.app Two.b).hom :=
    { toContinuousMap := (Y.map e).hom.comp
        (H.toContinuousMap.comp (ContinuousMap.fst.prodMk (ContinuousMap.const _ y)))
      map_zero_left := by
        intro z
        change (Y.map e).hom (H (0, y)) = (θ.app Two.b).hom ((X.map e).hom x)
        rw [H.apply_zero]
        exact (natural_at θ x).symm
      map_one_left := by
        intro z
        change (Y.map e).hom (H (1, y)) = (φ.app Two.b).hom z
        rw [H.apply_one]
        cases z
        exact (natural_at φ origin).symm }
  let H₂a : ContinuousMap.Homotopy c (φ.app Two.a).hom :=
    { toContinuousMap := (φ.app Two.a).hom.comp scale
      map_zero_left := by
        intro z
        change (φ.app Two.a).hom (scale (0, z)) = y
        rw [scale_zero]
      map_one_left := by
        intro z
        change (φ.app Two.a).hom (scale (1, z)) = (φ.app Two.a).hom z
        rw [scale_one] }
  let H₂b := ContinuousMap.Homotopy.refl (φ.app Two.b).hom
  let K : witness ⋙ intervalCylinder ⟶ Y := twoNat
    (TopCat.ofHom (H₁a.trans H₂a).toContinuousMap)
    (TopCat.ofHom (H₁b.trans H₂b).toContinuousMap) (by
      apply TopCat.Hom.ext
      apply ContinuousMap.ext
      rintro ⟨t, z⟩
      change (H₁b.trans H₂b) (t, PUnit.unit) = (Y.map e).hom ((H₁a.trans H₂a) (t, z))
      rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · rw [dif_pos ht, dif_pos ht]
        rfl
      · rw [dif_neg ht, dif_neg ht]
        exact natural_at φ (scale (_, z)))
  refine ⟨ξ, K, ?_⟩
  intro i
  cases i <;> constructor <;> apply TopCat.Hom.ext <;> apply ContinuousMap.ext <;> intro z
  · exact (H₁a.trans H₂a).apply_zero z
  · exact (H₁a.trans H₂a).apply_one z
  · exact (H₁b.trans H₂b).apply_zero z
  · exact (H₁b.trans H₂b).apply_one z

end OMA.S_mo_504139

theorem OMA.solution : type_of% @OMA.S_mo_504139.main := by
  intro h
  apply S_mo_504139.not_cofibrant
  exact h S_mo_504139.Two S_mo_504139.witness S_mo_504139.weak_witness
