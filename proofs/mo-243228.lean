import OMAStatements.S_mo_243228
open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory MonoidalCategory
open OMA.S_mo_243228
namespace Counter243
universe u
abbrev d := SimplexCategory.mk 0
def A : CosimplicialObject (Type u) where
  obj n := ULift.{u} ((d ⟶ n) × Bool)
  map f := TypeCat.ofHom fun t => ⟨(t.down.1 ≫ f, t.down.2)⟩
  map_id := by intro n; ext t <;> rfl
  map_comp := by intro i j k f g; ext t <;> rfl
def R : SimplicialObject (Type u) ⥤ Type u where
  obj X := X.obj (op d) × Bool
  map f := TypeCat.ofHom fun t => (f.app (op d) t.1, t.2)
  map_id := by intros; rfl
  map_comp := by intros; rfl
def legs : RealizationLegs A.{u} R := fun X _ =>
  TypeCat.ofHom fun t => (X.map t.2.down.1.op t.1, t.2.down.2)
def secMap (X : SimplicialObject (Type u)) : R.obj X ⟶ X.obj (op d) ⊗ A.obj d :=
  TypeCat.ofHom fun t => (t.1, ⟨(𝟙 d, t.2)⟩)
lemma atPt {S T : Type u} {a b : S ⟶ T} (h : a = b) (s : S) : a s = b s := by rw [h]
lemma weighted : IsWeightedRealization A.{u} R legs := by
  constructor
  · intro X
    refine ⟨?_, ⟨?_⟩⟩
    · intro i j f
      apply ConcreteCategory.hom_ext
      rintro ⟨x, ⟨g, b⟩⟩
      change (X.map (g ≫ 𝟙 i).op (X.map f.op x), b) = (X.map (g ≫ f).op (X.map (𝟙 (op j)) x), b)
      simp [op_comp]
    · refine Multicofork.IsColimit.mk _ (fun c => secMap X ≫ c.π d) ?_ ?_
      · intro c j
        change SimplexCategory at j
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨g, b⟩⟩
        have h := atPt (Cowedge.condition c g) (x, (⟨(𝟙 d, b)⟩ : A.obj d))
        change c.π d (X.map g.op x, ⟨(𝟙 d ≫ 𝟙 d, b)⟩) = c.π j (X.map (𝟙 (op j)) x, ⟨(𝟙 d ≫ g,b)⟩) at h
        change c.π d (X.map g.op x, ⟨(𝟙 d,b)⟩) = c.π j (x, ⟨(g,b)⟩)
        simpa only [Category.id_comp, X.map_id, id_apply] using h
      · intro c m hm
        apply ConcreteCategory.hom_ext
        rintro ⟨x, b⟩
        have h := atPt (hm d) (x, (⟨(𝟙 d, b)⟩ : A.obj d))
        change m (X.map (𝟙 (op d)) x, b) = c.π d (x, ⟨(𝟙 d,b)⟩) at h
        change m (x,b) = c.π d (x, ⟨(𝟙 d,b)⟩)
        simpa only [X.map_id, id_apply] using h
  · intro X Y f n
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨g, b⟩⟩
    exact congrArg (fun y => (y, b)) (atPt (f.naturality g.op) x)

instance : R.{u}.LaxBraided where
  ε := TypeCat.ofHom fun t => (t, true)
  μ _ _ := TypeCat.ofHom fun t => ((t.1.1, t.2.1), t.1.2 && t.2.2)
  μ_natural_left := by intros; rfl
  μ_natural_right := by intros; rfl
  associativity := by
    intros; apply ConcreteCategory.hom_ext; rintro ⟨⟨⟨x,b⟩,⟨y,c⟩⟩,⟨z,e⟩⟩
    cases b <;> cases c <;> cases e <;> rfl
  left_unitality := by
    intro X; apply ConcreteCategory.hom_ext; rintro ⟨t, x, b⟩; cases b <;> rfl
  right_unitality := by
    intro X; apply ConcreteCategory.hom_ext; rintro ⟨⟨x,b⟩,t⟩; cases b <;> rfl
  braided := by
    intros; apply ConcreteCategory.hom_ext; rintro ⟨⟨x,b⟩,⟨y,c⟩⟩
    cases b <;> cases c <;> rfl

def flipIso : A.{u} ⋙ 𝟭 _ ≅ A := NatIso.ofComponents (fun n =>
  { hom := TypeCat.ofHom fun t => ⟨(t.down.1, !t.down.2)⟩
    inv := TypeCat.ofHom fun t => ⟨(t.down.1, !t.down.2)⟩
    hom_inv_id := by apply ConcreteCategory.hom_ext; rintro ⟨g,b⟩; cases b <;> rfl
    inv_hom_id := by apply ConcreteCategory.hom_ext; rintro ⟨g,b⟩; cases b <;> rfl }) (by intros; rfl)

def tau : simplicialMap (𝟭 (Type u)) ⋙ R ⟶ R ⋙ 𝟭 _ where
  app _ := TypeCat.ofHom fun t => (t.1, !t.2)
  naturality := by intros; rfl

lemma comparison : IsComparison (𝟭 (Type u)) flipIso legs legs tau := by
  intro X n
  rfl
end Counter243

open Counter243

theorem OMA.solution : type_of% @OMA.S_mo_243228.main := by
  intro h
  have hm := h (Type _) (Type _) A A (𝟭 _) flipIso R R legs legs tau (by constructor <;> intros <;> rfl) weighted weighted comparison
  have hunit := atPt hm.unit PUnit.unit
  have hf : false = true := congrArg Prod.snd hunit
  contradiction