import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Filtered

open CategoryTheory MonoidalCategory Simplicial

namespace OMA.S_mo_429437

/-- Two morphisms `f g : X ⟶ Y` of small simplicial sets are simplicially homotopic if there is a
cylinder morphism `H : X ⊗ Δ[1] ⟶ Y` restricting to `f` at `0` and to `g` at `1`. -/
def SimplicialHomotopic {X Y : SSet.{0}} (f g : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ Y, SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = g

/-- A morphism `f : X ⟶ Y` of small simplicial sets is a Kan weak homotopy equivalence if
precomposition with `f` induces a bijection on simplicial homotopy classes of maps into every Kan
complex `Z`. -/
def IsKanWeakEquivalence {X Y : SSet.{0}} (f : X ⟶ Y) : Prop :=
  ∀ (Z : SSet.{0}), Z.KanComplex →
    (∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, SimplicialHomotopic (f ≫ h) g) ∧
    (∀ h₁ h₂ : Y ⟶ Z, SimplicialHomotopic (f ≫ h₁) (f ≫ h₂) → SimplicialHomotopic h₁ h₂)

/-- A small simplicial set `X` is weakly contractible if its unique morphism to `Δ[0]` is a
Kan weak homotopy equivalence. -/
def IsWeaklyContractible (X : SSet.{0}) : Prop :=
  IsKanWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from X)

/-- Left-cone shift `⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌` fixing `0` and shifting `θ : m ⟶ n` by `1`. -/
def coneShiftHom {m n : SimplexCategory} (θ : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 (fun i ↦ (θ.toOrderHom i).succ)
      monotone' := Fin.cases (fun _ _ ↦ Fin.zero_le _) (fun i ↦
        Fin.cases (fun h ↦ False.elim (Nat.not_succ_le_zero i.1 h))
          (fun _ h ↦ Fin.succ_le_succ_iff.mpr
            (θ.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h)))) }

/-- Tail inclusion `n ⟶ ⦋n.len + 1⦌` sending `i` to `i + 1`. -/
def coneTailHom (n : SimplexCategory) : n ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.succ
      monotone' := fun _ _ h ↦ Fin.succ_le_succ_iff.mpr h }

/-- The covariant under-slice simplicial set `L_{y/}` of `L : SSet.{0}` under a vertex `y : L _⦋0⦌`,
whose `n`-simplices are `(n + 1)`-simplices of `L` with initial vertex `y`. -/
def sliceUnder (L : SSet.{0}) (y : L _⦋0⦌) : SSet.{0} where
  obj n :=
    { σ : L _⦋n.unop.len + 1⦌ //
        L.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ 0).op σ = y }
  map {n m} θ := TypeCat.ofHom fun s ↦
    ⟨L.map (coneShiftHom θ.unop).op s.1,
      ((congrArg (fun α : ⦋0⦌ ⟶ ⦋n.unop.len + 1⦌ ↦ L.map α.op s.1)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext (Fin.cases rfl (fun i ↦ Fin.elim0 i)))))).trans
        (ConcreteCategory.congr_hom
          (L.map_comp (coneShiftHom θ.unop).op
            (SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ 0).op) s.1)).symm.trans s.2⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext
    ((congrArg (fun α : ⦋n.unop.len + 1⦌ ⟶ ⦋n.unop.len + 1⦌ ↦ L.map α.op s.1)
      (SimplexCategory.Hom.ext (coneShiftHom (𝟙 n.unop)) (𝟙 ⦋n.unop.len + 1⦌)
        (OrderHom.ext _ _ (funext (Fin.cases rfl (fun _ ↦ rfl)))))).trans
      (ConcreteCategory.congr_hom (L.map_id (Opposite.op ⦋n.unop.len + 1⦌)) s.1))
  map_comp {n _ k} θ₁ θ₂ := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext
    ((congrArg (fun α : ⦋k.unop.len + 1⦌ ⟶ ⦋n.unop.len + 1⦌ ↦ L.map α.op s.1)
      (SimplexCategory.Hom.ext (coneShiftHom (θ₁ ≫ θ₂).unop)
        (coneShiftHom θ₂.unop ≫ coneShiftHom θ₁.unop)
        (OrderHom.ext _ _ (funext (Fin.cases rfl (fun _ ↦ rfl)))))).trans
      (ConcreteCategory.congr_hom
        (L.map_comp (coneShiftHom θ₁.unop).op (coneShiftHom θ₂.unop).op) s.1))

/-- The forgetful projection `sliceUnder L y ⟶ L` restricting to the last `n + 1` vertices. -/
def sliceUnderProj (L : SSet.{0}) (y : L _⦋0⦌) : sliceUnder L y ⟶ L where
  app n := TypeCat.ofHom fun s ↦ L.map (coneTailHom n.unop).op (Subtype.val s)
  naturality {n m} θ := ConcreteCategory.hom_ext _ _ fun s ↦
    let σ : L _⦋n.unop.len + 1⦌ := Subtype.val s
    ((ConcreteCategory.congr_hom
      (L.map_comp (coneShiftHom θ.unop).op (coneTailHom m.unop).op) σ).symm.trans
      (congrArg (fun α : m.unop ⟶ ⦋n.unop.len + 1⦌ ↦ L.map α.op σ)
        (SimplexCategory.Hom.ext (coneTailHom m.unop ≫ coneShiftHom θ.unop)
          (θ.unop ≫ coneTailHom n.unop)
          (OrderHom.ext _ _ (funext fun _ ↦ rfl))))).trans
      (ConcreteCategory.congr_hom (L.map_comp (coneTailHom n.unop).op θ) σ)

/-- A morphism `f : K ⟶ L` of simplicial sets (with quasicategory target `L`) is final (cofinal in
Lurie's terminology) if for every vertex `y` of `L` the covariant slice fiber `K ×_L L_{y/}` is
weakly contractible. -/
def IsFinal {K L : SSet.{0}} (f : K ⟶ L) : Prop :=
  ∀ y : L _⦋0⦌, IsWeaklyContractible (Limits.pullback f (sliceUnderProj L y))

/-- A quasicategory `C` is sifted if it is nonempty and its diagonal `C ⟶ C ⊗ C` is final. -/
noncomputable def IsSifted (C : SSet.{0}) : Prop :=
  Nonempty (C _⦋0⦌) ∧ IsFinal (CartesianMonoidalCategory.lift (𝟙 C) (𝟙 C))

/-- An edge `e : Q _⦋1⦌` of a quasicategory `Q` is an equivalence if it admits both a right
homotopy inverse and a left homotopy inverse witnessed by `2`-simplices of `Q`. -/
def IsEquivEdge (Q : SSet.{0}) (e : Q _⦋1⦌) : Prop :=
  ∃ (g h : Q _⦋1⦌) (τ₁ τ₂ : Q _⦋2⦌),
    Q.δ 2 τ₁ = e ∧ Q.δ 0 τ₁ = g ∧ Q.δ 1 τ₁ = Q.σ 0 (Q.δ 1 e) ∧
    Q.δ 2 τ₂ = h ∧ Q.δ 0 τ₂ = e ∧ Q.δ 1 τ₂ = Q.σ 0 (Q.δ 0 e)

/-- The maximal Kan-complex core `Q^≃` of a quasicategory `Q`, consisting of all simplices whose
edges are equivalences in `Q`. -/
def quasicategoryCore (Q : SSet.{0}) : SSet.{0} where
  obj n := { σ : Q.obj n // ∀ φ : ⦋1⦌ ⟶ n.unop, IsEquivEdge Q (Q.map φ.op σ) }
  map θ := TypeCat.ofHom fun s ↦
    ⟨Q.map θ s.1, fun φ ↦
      (ConcreteCategory.congr_hom (Q.map_comp θ φ.op) s.1) ▸ s.2 (φ ≫ θ.unop)⟩
  map_id n := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext
    (ConcreteCategory.congr_hom (Q.map_id n) s.1)
  map_comp θ₁ θ₂ := ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext
    (ConcreteCategory.congr_hom (Q.map_comp θ₁ θ₂) s.1)

/-- Functoriality of `quasicategoryCore` on morphisms of small simplicial sets. -/
def quasicategoryCoreFunctor : SSet.{0} ⥤ SSet.{0} where
  obj := quasicategoryCore
  map {P Q} f :=
    { app := fun n ↦ TypeCat.ofHom fun s ↦
        ⟨f.app n s.1, fun φ ↦
          let ⟨g, h, τ₁, τ₂, h₁, h₂, h₃, h₄, h₅, h₆⟩ := s.2 φ
          have he : Q.map φ.op (f.app n s.1) = f.app (Opposite.op ⦋1⦌) (P.map φ.op s.1) :=
            (ConcreteCategory.congr_hom (f.naturality φ.op) s.1).symm
          have hd : ∀ (k : Fin 3) (τ : P _⦋2⦌),
              Q.δ k (f.app (Opposite.op ⦋2⦌) τ) = f.app (Opposite.op ⦋1⦌) (P.δ k τ) :=
            fun k τ ↦ (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ k).op) τ).symm
          have hd0 : ∀ (k : Fin 2) (u : P _⦋1⦌),
              Q.δ k (f.app (Opposite.op ⦋1⦌) u) = f.app (Opposite.op ⦋0⦌) (P.δ k u) :=
            fun k u ↦ (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ k).op) u).symm
          have hs0 : ∀ x : P _⦋0⦌,
              Q.σ 0 (f.app (Opposite.op ⦋0⦌) x) = f.app (Opposite.op ⦋1⦌) (P.σ 0 x) :=
            fun x ↦ (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ 0).op) x).symm
          ⟨f.app (Opposite.op ⦋1⦌) g, f.app (Opposite.op ⦋1⦌) h,
            f.app (Opposite.op ⦋2⦌) τ₁, f.app (Opposite.op ⦋2⦌) τ₂,
            (hd 2 τ₁).trans ((congrArg (f.app (Opposite.op ⦋1⦌)) h₁).trans he.symm),
            (hd 0 τ₁).trans (congrArg (f.app (Opposite.op ⦋1⦌)) h₂),
            (hd 1 τ₁).trans ((congrArg (f.app (Opposite.op ⦋1⦌)) h₃).trans
              ((hs0 _).symm.trans (congrArg (Q.σ 0)
                ((hd0 1 _).symm.trans (congrArg (Q.δ 1) he.symm))))),
            (hd 2 τ₂).trans (congrArg (f.app (Opposite.op ⦋1⦌)) h₄),
            (hd 0 τ₂).trans ((congrArg (f.app (Opposite.op ⦋1⦌)) h₅).trans he.symm),
            (hd 1 τ₂).trans ((congrArg (f.app (Opposite.op ⦋1⦌)) h₆).trans
              ((hs0 _).symm.trans (congrArg (Q.σ 0)
                ((hd0 0 _).symm.trans (congrArg (Q.δ 0) he.symm)))))⟩⟩
      naturality := fun _ _ θ ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext
        (ConcreteCategory.congr_hom (f.naturality θ) s.1) }
  map_id _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- Canonical comparison morphism `colim_j (Fun(C, D_j))^≃ ⟶ (Fun(C, colim_j D_j))^≃` for a small
diagram `D : J ⥤ SSet.{0}`. -/
noncomputable def mappingCoreComparison (C : SSet.{0}) {J : Type} [SmallCategory J]
    (D : J ⥤ SSet.{0}) :
    Limits.colimit (D ⋙ ihom C ⋙ quasicategoryCoreFunctor) ⟶
      quasicategoryCore ((ihom C).obj (Limits.colimit D)) :=
  Limits.colimit.desc (D ⋙ ihom C ⋙ quasicategoryCoreFunctor)
    ((ihom C ⋙ quasicategoryCoreFunctor).mapCocone (Limits.colimit.cocone D))

/-- A quasicategory `C` is compact as an object of the `∞`-category `Cat_∞` of small `∞`-categories
if its mapping-space functor `D ↦ (Fun(C, D))^≃` preserves all small filtered colimits of
quasicategories up to Kan weak homotopy equivalence. -/
def IsCompactInCatInfty (C : SSet.{0}) : Prop :=
  ∀ (J : Type) [SmallCategory J] [IsFiltered J] (D : J ⥤ SSet.{0}),
    (∀ j : J, (D.obj j).Quasicategory) →
    IsKanWeakEquivalence (mappingCoreComparison C D)

/-- The walking-idempotent one-object category with endomorphism monoid `{1, e}`, `e^2 = e`
(encoded by `Bool` under `and`, with `true` as `1` and `false` as `e`). -/
inductive WalkingIdempotent : Type
  | star : WalkingIdempotent

/-- Small category instance on `WalkingIdempotent`. -/
instance instSmallCategoryWalkingIdempotent : SmallCategory WalkingIdempotent where
  Hom _ _ := Bool
  id _ := true
  comp a b := a && b
  id_comp := Bool.true_and
  comp_id := Bool.and_true
  assoc := Bool.and_assoc

/-- The nerve of `WalkingIdempotent` as a small simplicial set. -/
def walkingIdempotent : SSet.{0} :=
  nerve WalkingIdempotent

/-- A quasicategory `C` admits a final idempotent (is trivial in the sense of the question) if
there exists a final functor `walkingIdempotent ⟶ C`. -/
def AdmitsFinalIdempotent (C : SSet.{0}) : Prop :=
  ∃ f : walkingIdempotent ⟶ C, IsFinal f

/-- Does every sifted small quasicategory that is compact as an object of `Cat_∞` admit a final
functor from the walking idempotent `walkingIdempotent`? -/
theorem main :
    ∀ (C : SSet.{0}),
      C.Quasicategory → IsSifted C → IsCompactInCatInfty C → AdmitsFinalIdempotent C := by
  sorry

end OMA.S_mo_429437
