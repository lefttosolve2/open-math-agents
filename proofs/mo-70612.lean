import OMAStatements.S_mo_70612

open CategoryTheory OMA.S_mo_70612 Opposite Simplicial

namespace Mo70612

/-! ## The simplicial set of all maps [n] → {0, 1}, the point and the empty simplicial set -/

/-- `S` has as n-simplices all maps `Fin (n+1) → Bool` (the 0-coskeleton of a two-point set);
`S → *` is a trivial fibration. -/
def S : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → Bool
  map g := ↾fun σ => σ ∘ g.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- the point -/
def pt : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit

/-- the map to the point -/
def toPt (X : SSet.{0}) : X ⟶ pt where
  app _ := ↾fun _ => PUnit.unit
  naturality _ _ _ := rfl

lemma toPt_ext {X : SSet.{0}} (f g : X ⟶ pt) : f = g := by
  apply SSet.hom_ext
  intro n
  ext x
  rfl

/-- the empty simplicial set -/
def emptyS : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

/-- the map from the empty simplicial set -/
def fromEmpty (X : SSet.{0}) : emptyS ⟶ X where
  app _ := ↾fun x => x.elim
  naturality _ _ _ := by
    ext x
    exact x.elim

lemma fromEmpty_ext {X : SSet.{0}} (f g : emptyS ⟶ X) : f = g := by
  apply SSet.hom_ext
  intro n
  ext x
  exact x.elim

instance (X : SSet.{0}) : Mono (fromEmpty X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x
  exact x.elim

/-- a map into `S` determined by its values on vertices -/
def toS (B : SSet.{0}) (φ : B _⦋0⦌ → Bool) : B ⟶ S where
  app n := ↾fun τ k => φ (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op τ)
  naturality n m g := by
    ext τ
    funext k
    show φ (B.map (SimplexCategory.const ⦋0⦌ m.unop k).op (B.map g τ)) =
      φ (B.map (SimplexCategory.const ⦋0⦌ n.unop (g.unop.toOrderHom k)).op τ)
    rw [← Functor.map_comp_apply]
    rfl

/-- `S → *` has the right lifting property against every monomorphism -/
lemma S_hasLift {A B : SSet.{0}} (i : A ⟶ B) [Mono i] : HasLiftingProperty i (toPt S) := by
  constructor
  intro f g sq
  classical
  have hinj : Function.Injective (i.app (op ⦋0⦌)) :=
    (mono_iff_injective (i.app (op ⦋0⦌))).1 inferInstance
  let φ : B _⦋0⦌ → Bool := fun v =>
    if h : ∃ u, i.app (op ⦋0⦌) u = v then f.app (op ⦋0⦌) h.choose 0 else false
  have hφ : ∀ u, φ (i.app (op ⦋0⦌) u) = f.app (op ⦋0⦌) u 0 := by
    intro u
    have h : ∃ u', i.app (op ⦋0⦌) u' = i.app (op ⦋0⦌) u := ⟨u, rfl⟩
    simp only [φ, dif_pos h]
    rw [hinj h.choose_spec]
  refine ⟨⟨{ l := toS B φ, fac_left := ?_, fac_right := toPt_ext _ _ }⟩⟩
  apply SSet.hom_ext
  intro n
  ext τ
  funext k
  show φ (B.map (SimplexCategory.const ⦋0⦌ n.unop k).op (i.app n τ)) = f.app n τ k
  rw [← NatTrans.naturality_apply, hφ, NatTrans.naturality_apply]
  rfl

/-! ## Products with `S` -/

/-- the product `K × S` -/
def prodS (K : SSet.{0}) : SSet.{0} where
  obj n := K.obj n × S.obj n
  map g := ↾fun p => (K.map g p.1, S.map g p.2)
  map_id n := by
    ext p
    · simp
    · rfl
  map_comp f g := by
    ext p
    · simp
    · rfl

/-- first projection -/
def fstS (K : SSet.{0}) : prodS K ⟶ K where
  app _ := ↾fun p => p.1
  naturality _ _ _ := rfl

/-- second projection -/
def sndS (K : SSet.{0}) : prodS K ⟶ S where
  app _ := ↾fun p => p.2
  naturality _ _ _ := rfl

/-- pairing -/
def pairS {B K : SSet.{0}} (u : B ⟶ K) (v : B ⟶ S) : B ⟶ prodS K where
  app n := ↾fun x => (u.app n x, v.app n x)
  naturality n m g := by
    ext x
    show (u.app m (B.map g x), v.app m (B.map g x)) = (K.map g (u.app n x), S.map g (v.app n x))
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]

/-- the first projection `K × S → K` is a trivial fibration -/
lemma fst_triv (K : SSet.{0}) : IsTrivialFibration (fstS K) := by
  unfold IsTrivialFibration
  rw [← SSet.rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  constructor
  intro f g sq
  have sq' : CommSq (f ≫ sndS K) i (toPt S) (toPt B) := ⟨toPt_ext _ _⟩
  have := S_hasLift i
  refine ⟨⟨{ l := pairS g sq'.lift, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply SSet.hom_ext
    intro n
    ext x
    have h1 := congrArg (fun φ => φ.app n x) sq.w
    have h2 := congrArg (fun φ => φ.app n x) sq'.fac_left
    exact Prod.ext h1.symm h2
  · apply SSet.hom_ext
    intro n
    ext x
    rfl

/-! ## Disjoint unions -/

/-- the disjoint union `K ⊔ L` -/
def sumS (K L : SSet.{0}) : SSet.{0} where
  obj n := K.obj n ⊕ L.obj n
  map g := ↾Sum.map (K.map g) (L.map g)
  map_id n := by
    ext s
    cases s <;> simp
  map_comp f g := by
    ext s
    cases s <;> simp

/-- left inclusion -/
def inlS (K L : SSet.{0}) : K ⟶ sumS K L where
  app _ := ↾Sum.inl
  naturality _ _ _ := rfl

/-- right inclusion -/
def inrS (K L : SSet.{0}) : L ⟶ sumS K L where
  app _ := ↾Sum.inr
  naturality _ _ _ := rfl

/-- copairing -/
def sumElim {K L Z : SSet.{0}} (u : K ⟶ Z) (v : L ⟶ Z) : sumS K L ⟶ Z where
  app n := ↾Sum.elim (u.app n) (v.app n)
  naturality n m g := by
    ext s
    cases s with
    | inl x =>
      show u.app m (K.map g x) = Z.map g (u.app n x)
      rw [NatTrans.naturality_apply]
    | inr y =>
      show v.app m (L.map g y) = Z.map g (v.app n y)
      rw [NatTrans.naturality_apply]

lemma inl_sumElim {K L Z : SSet.{0}} (u : K ⟶ Z) (v : L ⟶ Z) : inlS K L ≫ sumElim u v = u := by
  apply SSet.hom_ext
  intro n
  ext x
  rfl

lemma inr_sumElim {K L Z : SSet.{0}} (u : K ⟶ Z) (v : L ⟶ Z) : inrS K L ≫ sumElim u v = v := by
  apply SSet.hom_ext
  intro n
  ext x
  rfl

lemma sum_ext {K L Z : SSet.{0}} (u v : sumS K L ⟶ Z) (h1 : inlS K L ≫ u = inlS K L ≫ v)
    (h2 : inrS K L ≫ u = inrS K L ≫ v) : u = v := by
  apply SSet.hom_ext
  intro n
  ext s
  cases s with
  | inl x => exact congrArg (fun φ => φ.app n x) h1
  | inr y => exact congrArg (fun φ => φ.app n y) h2

/-! ## The diagram `S` over {a, b < c} with `a` and `b` sent to different vertices -/

/-- the vertex of `S` to which a point of the poset is sent at `c` -/
def col (p : Cospan) : Bool := decide (p = Cospan.b)

/-- the vertex of `S` of colour `β` -/
def vtx (β : Bool) : S _⦋0⦌ := fun _ => β

/-- the diagram `Θ` -/
def Xd : Cospan ⥤ SSet.{0} where
  obj _ := S
  map {p q} _ := if p = q then 𝟙 S else SSet.const (vtx (col p))
  map_id p := by simp
  map_comp {p q r} f g := by
    by_cases hpq : p = q
    · subst hpq
      by_cases hpr : p = r
      · subst hpr
        simp
      · simp [hpr]
    · by_cases hqr : q = r
      · subst hqr
        simp [hpq]
      · exfalso
        have h1 : p ≤ q := leOfHom f
        have h2 : q ≤ r := leOfHom g
        rcases h1 with h1 | h1
        · exact hpq h1
        · rcases h2 with h2 | h2
          · exact hqr h2
          · exact hqr (h1.trans h2.symm)

/-- the product diagram `F × Θ` -/
def Xprod (F : Cospan ⥤ SSet.{0}) : Cospan ⥤ SSet.{0} where
  obj r := prodS (F.obj r)
  map f := pairS (fstS _ ≫ F.map f) (sndS _ ≫ Xd.map f)
  map_id r := by
    rw [F.map_id, Xd.map_id]
    apply SSet.hom_ext
    intro n
    ext x
    rfl
  map_comp f g := by
    rw [F.map_comp, Xd.map_comp]
    apply SSet.hom_ext
    intro n
    ext x
    rfl

/-- the projection `F × Θ → F`, an objectwise trivial fibration -/
def πX (F : Cospan ⥤ SSet.{0}) : Xprod F ⟶ F where
  app r := fstS (F.obj r)
  naturality _ _ _ := by
    apply SSet.hom_ext
    intro n
    ext x
    rfl

/-! ## Projectively cofibrant implies disjoint images -/

lemma disjoint_of_projCof (F : Cospan ⥤ SSet.{0}) (H : IsProjectivelyCofibrant F)
    (n : SimplexCategoryᵒᵖ) (x : (F.obj Cospan.a).obj n) (y : (F.obj Cospan.b).obj n) :
    (F.map ac).app n x ≠ (F.map bc).app n y := by
  intro hxy
  obtain ⟨h, -⟩ := H (Xprod F) F (πX F) (fun r => fst_triv _) (𝟙 F)
  have ha := h.naturality ac
  have hb := h.naturality bc
  have e1 : ((h.app Cospan.c).app n ((F.map ac).app n x)).2 0 = false :=
    congrArg (fun φ => (φ.app n x).2 0) ha
  have e2 : ((h.app Cospan.c).app n ((F.map bc).app n y)).2 0 = true :=
    congrArg (fun φ => (φ.app n y).2 0) hb
  rw [hxy, e2] at e1
  exact Bool.noConfusion e1

/-! ## Disjoint images implies projectively cofibrant -/

lemma projCof_of_disjoint (F : Cospan ⥤ SSet.{0}) (hF : IsDiagramOfCofibrations F)
    (hd : ∀ (n : SimplexCategoryᵒᵖ) (x : (F.obj Cospan.a).obj n) (y : (F.obj Cospan.b).obj n),
      (F.map ac).app n x ≠ (F.map bc).app n y) : IsProjectivelyCofibrant F := by
  intro X Y π hπ g
  have hL : ∀ r {A B : SSet.{0}} (i : A ⟶ B) [Mono i], HasLiftingProperty i (π.app r) := by
    intro r A B i _
    have h := hπ r
    unfold IsTrivialFibration at h
    rw [← SSet.rlp_monomorphisms] at h
    exact h i (MorphismProperty.monomorphisms.infer_property i)
  -- lifts at `a` and `b`
  have sqa : CommSq (fromEmpty (X.obj Cospan.a)) (fromEmpty (F.obj Cospan.a)) (π.app Cospan.a)
      (g.app Cospan.a) := ⟨fromEmpty_ext _ _⟩
  have sqb : CommSq (fromEmpty (X.obj Cospan.b)) (fromEmpty (F.obj Cospan.b)) (π.app Cospan.b)
      (g.app Cospan.b) := ⟨fromEmpty_ext _ _⟩
  have := hL Cospan.a (fromEmpty (F.obj Cospan.a))
  have := hL Cospan.b (fromEmpty (F.obj Cospan.b))
  set la := sqa.lift with hla
  set lb := sqb.lift with hlb
  have hla' : la ≫ π.app Cospan.a = g.app Cospan.a := sqa.fac_right
  have hlb' : lb ≫ π.app Cospan.b = g.app Cospan.b := sqb.fac_right
  -- the latching map `F(a) ⊔ F(b) → F(c)` is a monomorphism
  let j : sumS (F.obj Cospan.a) (F.obj Cospan.b) ⟶ F.obj Cospan.c := sumElim (F.map ac) (F.map bc)
  have hia : ∀ n, Function.Injective ((F.map ac).app n) := by
    intro n
    have := hF ac
    exact (mono_iff_injective _).1 inferInstance
  have hib : ∀ n, Function.Injective ((F.map bc).app n) := by
    intro n
    have := hF bc
    exact (mono_iff_injective _).1 inferInstance
  have : Mono j := by
    rw [NatTrans.mono_iff_mono_app]
    intro n
    rw [mono_iff_injective]
    rintro (x | x) (y | y) hxy
    · exact congrArg Sum.inl (hia n hxy)
    · exact absurd hxy (hd n x y)
    · exact absurd hxy.symm (hd n y x)
    · exact congrArg Sum.inr (hib n hxy)
  let k : sumS (F.obj Cospan.a) (F.obj Cospan.b) ⟶ X.obj Cospan.c :=
    sumElim (la ≫ X.map ac) (lb ≫ X.map bc)
  have sqc : CommSq k j (π.app Cospan.c) (g.app Cospan.c) := by
    constructor
    apply sum_ext
    · rw [← Category.assoc, inl_sumElim, ← Category.assoc, inl_sumElim, Category.assoc,
        π.naturality, ← Category.assoc, hla', g.naturality]
    · rw [← Category.assoc, inr_sumElim, ← Category.assoc, inr_sumElim, Category.assoc,
        π.naturality, ← Category.assoc, hlb', g.naturality]
  have := hL Cospan.c j
  set lc := sqc.lift with hlc
  have hlc1 : j ≫ lc = k := sqc.fac_left
  have hlc2 : lc ≫ π.app Cospan.c = g.app Cospan.c := sqc.fac_right
  have hac : F.map ac ≫ lc = la ≫ X.map ac := by
    have := congrArg (fun φ => inlS _ _ ≫ φ) hlc1
    rw [← Category.assoc, inl_sumElim, inl_sumElim] at this
    exact this
  have hbc : F.map bc ≫ lc = lb ≫ X.map bc := by
    have := congrArg (fun φ => inrS _ _ ≫ φ) hlc1
    rw [← Category.assoc, inr_sumElim, inr_sumElim] at this
    exact this
  let happ : ∀ r : Cospan, F.obj r ⟶ X.obj r := fun r =>
    Cospan.rec (motive := fun r => F.obj r ⟶ X.obj r) la lb lc r
  have hnat : ∀ ⦃r r' : Cospan⦄ (f : r ⟶ r'), F.map f ≫ happ r' = happ r ≫ X.map f := by
    intro r r' f
    have hf := leOfHom f
    cases r <;> cases r'
    · rw [Subsingleton.elim f (𝟙 _), F.map_id, X.map_id, Category.id_comp, Category.comp_id]
    · rcases hf with h | h <;> cases h
    · rw [Subsingleton.elim f ac]
      exact hac
    · rcases hf with h | h <;> cases h
    · rw [Subsingleton.elim f (𝟙 _), F.map_id, X.map_id, Category.id_comp, Category.comp_id]
    · rw [Subsingleton.elim f bc]
      exact hbc
    · rcases hf with h | h <;> cases h
    · rcases hf with h | h <;> cases h
    · rw [Subsingleton.elim f (𝟙 _), F.map_id, X.map_id, Category.id_comp, Category.comp_id]
  refine ⟨{ app := happ, naturality := hnat }, ?_⟩
  apply NatTrans.ext
  funext r
  cases r
  · exact hla'
  · exact hlb'
  · exact hlc2

/-- the constant diagram at the point -/
def Fd : Cospan ⥤ SSet.{0} := (Functor.const Cospan).obj pt

end Mo70612

theorem OMA.solution : type_of% @OMA.S_mo_70612.main := by
  refine ⟨fun _ => Or.inr rfl,
    fun F hF => ⟨fun H => Mo70612.disjoint_of_projCof F H, Mo70612.projCof_of_disjoint F hF⟩,
    Mo70612.Fd, ?_, ?_⟩
  · intro p q f
    show Mono (𝟙 _)
    infer_instance
  · intro H
    exact Mo70612.disjoint_of_projCof _ H (op ⦋0⦌) PUnit.unit PUnit.unit rfl
