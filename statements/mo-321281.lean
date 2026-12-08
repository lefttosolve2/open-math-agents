import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

/-!
# Reversed-arrow simplicial definition of equivariant derived category of sheaves

Source: https://mathoverflow.net/questions/321281

Let `X` be a topological space and `G` a topological group acting continuously on `X` from the
left. Consider the simplicial topological space `[G \ X]_•` with `[G \ X]_n = G^n × X` (modeled
as `(Fin n → G) × X` with the product topology) and structural face and degeneracy maps:
* `d_0(g_1, …, g_n, x) = (g_2, …, g_n, g_1⁻¹ • x)`,
* `d_i(g_1, …, g_n, x) = (g_1, …, g_i * g_{i+1}, …, g_n, x)` for `1 ≤ i ≤ n - 1`,
* `d_n(g_1, …, g_n, x) = (g_1, …, g_{n-1}, x)`,
* `s_0(g_1, …, g_n, x) = (1, g_1, …, g_n, x)`,
* `s_i(g_1, …, g_n, x) = (g_1, …, g_i, 1, g_{i+1}, …, g_n, x)` for `1 ≤ i ≤ n - 1`,
* `s_n(g_1, …, g_n, x) = (g_1, …, g_n, 1, x)`.

Writing `p_k = g_1 * ⋯ * g_k` (with `p_0 = 1`), any morphism `α : [n] ⟶ [m]` in `SimplexCategory`
induces the continuous map `h_α : [G \ X]_m ⟶ [G \ X]_n` sending `(g, x)` to
`(j ↦ p_{α(j)}⁻¹ * p_{α(j+1)}, p_{α(0)}⁻¹ • x)`, recovering all face and degeneracy maps above.

A standard simplicial sheaf `F` of abelian groups on `[G \ X]_•` assigns to each `n : ℕ` a sheaf
`F_n` of abelian groups on `[G \ X]_n` and to each simplicial arrow `α : [n] ⟶ [m]` (with induced
map `h = h_α : [G \ X]_m ⟶ [G \ X]_n`) a morphism `θ_h : h^* F_n ⟶ F_m` satisfying the standard
unitality condition `θ_{id} = id` and the cocycle condition `θ_{h' ∘ h} = θ_h ∘ h^*(θ_{h'})`. It
is Cartesian if every `θ_h` is an isomorphism. The equivariant derived category `D^b_G(X)` is the
full subcategory of the bounded derived category `D^b(Sh([G \ X]_•))` consisting of objects with
Cartesian cohomology sheaves in all degrees.

A reversed-arrow simplicial sheaf instead carries structural morphisms `θ_h : F_m ⟶ h^* F_n`
satisfying `θ_{id} = id` and `θ_{h' ∘ h} = h^*(θ_{h'}) ∘ θ_h`, forming the abelian category
`Sh_rev([G \ X]_•)` and yielding the full subcategory `D^b_{G, rev}(X)` of
`D^b(Sh_rev([G \ X]_•))` consisting of objects with Cartesian cohomology sheaves in all degrees.

The question asks whether `D^b_{G, rev}(X)` is equivalent to `D^b_G(X)` (formalized here as a
triangulated equivalence between the two equivariant derived categories).
-/

open CategoryTheory CategoryTheory.Limits ZeroObject
  CategoryTheory.Pretriangulated Opposite TopologicalSpace

namespace OMA.S_mo_321281

universe u

section ActionSimplicialSpace

variable (G X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Cumulative left product `p_k = g_0 * g_1 * ⋯ * g_{k - 1}` (with `p_0 = 1`). -/
def prefixProd {n : ℕ} (g : Fin n → G) : Fin (n + 1) → G :=
  Fin.induction 1 (fun j acc => acc * g j)

/-- Degree-`n` topological space `[G \ X]_n = G^n × X` of `[G \ X]_•`. -/
def actionObj (n : ℕ) : TopCat.{u} :=
  TopCat.of ((Fin n → G) × X)

/-- Structural continuous map `h_α : [G \ X]_m ⟶ [G \ X]_n` induced by `α : [n] ⟶ [m]`. -/
def actionMap {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    actionObj G X m ⟶ actionObj G X n :=
  have hCont : ∀ (r : Fin (m + 1)), Continuous (fun g : Fin m → G => prefixProd G g r) :=
    Fin.induction (motive := fun r => Continuous (fun g : Fin m → G => prefixProd G g r))
      continuous_const (fun j ih => ih.mul (continuous_apply j))
  TopCat.ofHom
    { toFun := fun p =>
        (fun j : Fin n =>
          (prefixProd G p.1 (α.toOrderHom (Fin.castSucc j)))⁻¹ *
            prefixProd G p.1 (α.toOrderHom (Fin.succ j)),
         (prefixProd G p.1 (α.toOrderHom 0))⁻¹ • p.2)
      continuous_toFun :=
        (continuous_pi fun j : Fin n =>
          (((hCont (α.toOrderHom (Fin.castSucc j))).comp continuous_fst).inv).mul
            ((hCont (α.toOrderHom (Fin.succ j))).comp continuous_fst)).prodMk
          ((((hCont (α.toOrderHom 0)).comp continuous_fst).inv).smul continuous_snd) }

/-- Category of sheaves of abelian groups on `[G \ X]_n`. -/
abbrev LevelSheaf (n : ℕ) : Type (u + 1) :=
  TopCat.Sheaf AddCommGrpCat.{u} (actionObj G X n)

/-- Pullback functor `h_α^*` on abelian sheaves for `α : [n] ⟶ [m]`. -/
noncomputable def actionPullback {n m : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    LevelSheaf G X n ⥤ LevelSheaf G X m :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} (actionMap G X α)

/-- Pushforward functor `(h_α)_*` on abelian sheaves for `α : [n] ⟶ [m]`. -/
def actionPushforward {n m : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    LevelSheaf G X m ⥤ LevelSheaf G X n :=
  TopCat.Sheaf.pushforward AddCommGrpCat.{u} (actionMap G X α)

/-- Adjunction `h_α^* ⊣ (h_α)_*` on abelian sheaves. -/
noncomputable def actionAdjunction {n m : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    actionPullback G X α ⊣ actionPushforward G X α :=
  TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} (actionMap G X α)

instance instIsLeftAdjointActionPullback {n m : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    (actionPullback G X α).IsLeftAdjoint :=
  (actionAdjunction G X α).isLeftAdjoint

noncomputable instance instPreservesFiniteLimitsActionPullback {n m : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    PreservesFiniteLimits (actionPullback G X α) :=
  let f := actionMap G X α
  haveI : RepresentablyFlat (Opens.map f) :=
    ⟨fun _ =>
      { cone_objs := fun A B =>
          ⟨StructuredArrow.mk (Y := A.right ⊓ B.right)
              (homOfLE (Set.subset_inter (leOfHom A.hom) (leOfHom B.hom))),
            StructuredArrow.homMk (homOfLE inf_le_left) (Subsingleton.elim _ _),
            StructuredArrow.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _), trivial⟩
        cone_maps := fun A _ _ _ => ⟨A, 𝟙 A, StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
        nonempty := ⟨StructuredArrow.mk (Y := ⊤) (homOfLE fun _ _ => trivial)⟩ }⟩
  Functor.sheafPullbackConstruction.preservesFiniteLimits (Opens.map f) AddCommGrpCat.{u}
    (Opens.grothendieckTopology _) (Opens.grothendieckTopology _)

instance instAdditiveActionPullback {n m : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) :
    (actionPullback G X α).Additive :=
  Functor.additive_of_preserves_binary_products (actionPullback G X α)

/-- Canonical isomorphism `(h_{id})_* ≅ 𝟭`. -/
noncomputable def actionPushforwardId (n : ℕ) :
    actionPushforward G X (𝟙 (SimplexCategory.mk n)) ≅ 𝟭 (LevelSheaf G X n) :=
  have hPt : ∀ p : (Fin n → G) × X, actionMap G X (𝟙 (SimplexCategory.mk n)) p = p :=
    fun p => Prod.ext
      (funext fun j : Fin n =>
        (congrArg ((prefixProd G p.1 j.castSucc)⁻¹ * ·)
          (Fin.induction_succ (motive := fun _ => G) (1 : G)
            (fun i acc => acc * p.1 i) j)).trans
          (inv_mul_cancel_left (prefixProd G p.1 j.castSucc) (p.1 j)))
      ((congrArg (fun q : G => q⁻¹ • p.2)
          (Fin.induction_zero (motive := fun _ => G) (1 : G)
            (fun i acc => acc * p.1 i))).trans
        ((congrArg (· • p.2) inv_one).trans (one_smul G p.2)))
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun U => F.obj.mapIso (eqToIso (congrArg op (Opens.ext (Set.ext fun p =>
        iff_of_eq (congrArg (· ∈ (U.unop : Set (actionObj G X n))) (hPt p)))))))
      (fun _ => (F.obj.map_comp _ _).symm.trans
        ((congrArg F.obj.map (Subsingleton.elim _ _)).trans (F.obj.map_comp _ _)))))
    (fun φ => ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun _ => (φ.hom.naturality _).symm)))

/-- Canonical isomorphism `(h_{α ≫ β})_* ≅ (h_β)_* ⋙ (h_α)_*`. -/
noncomputable def actionPushforwardComp {n m k : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (β : SimplexCategory.mk m ⟶ SimplexCategory.mk k) :
    actionPushforward G X (α ≫ β) ≅ actionPushforward G X β ⋙ actionPushforward G X α :=
  have hAlg : ∀ a b c : G, (a⁻¹ * b)⁻¹ * (a⁻¹ * c) = b⁻¹ * c := fun a b c =>
    (congrArg (· * (a⁻¹ * c))
      ((mul_inv_rev a⁻¹ b).trans (congrArg (b⁻¹ * ·) (inv_inv a)))).trans
      ((mul_assoc b⁻¹ a (a⁻¹ * c)).trans (congrArg (b⁻¹ * ·) (mul_inv_cancel_left a c)))
  have hPref : ∀ (g : Fin k → G) (r : Fin (m + 1)),
      prefixProd G (fun j : Fin m =>
        (prefixProd G g (β.toOrderHom j.castSucc))⁻¹ *
          prefixProd G g (β.toOrderHom j.succ)) r =
        (prefixProd G g (β.toOrderHom 0))⁻¹ * prefixProd G g (β.toOrderHom r) :=
    fun g =>
      let step : Fin m → G → G := fun j acc =>
        acc * ((prefixProd G g (β.toOrderHom j.castSucc))⁻¹ *
          prefixProd G g (β.toOrderHom j.succ))
      Fin.induction
        ((Fin.induction_zero (motive := fun _ => G) (1 : G) step).trans
          (inv_mul_cancel (prefixProd G g (β.toOrderHom 0))).symm)
        (fun j ih =>
          (Fin.induction_succ (motive := fun _ => G) (1 : G) step j).trans
            ((congrArg (fun q => step j q) ih).trans
              ((mul_assoc _ _ _).trans
                (congrArg ((prefixProd G g (β.toOrderHom 0))⁻¹ * ·)
                  (mul_inv_cancel_left (prefixProd G g (β.toOrderHom j.castSucc))
                    (prefixProd G g (β.toOrderHom j.succ)))))))
  have hSmul : ∀ (a b : G) (x : X), b⁻¹ • x = (a⁻¹ * b)⁻¹ • (a⁻¹ • x) := fun a b x =>
    (congrArg (· • x)
      ((mul_inv_cancel_right b⁻¹ a).symm.trans
        (congrArg (· * a⁻¹) ((congrArg (b⁻¹ * ·) (inv_inv a).symm).trans
          (mul_inv_rev a⁻¹ b).symm)))).trans (mul_smul (a⁻¹ * b)⁻¹ a⁻¹ x)
  have hPt : ∀ p : (Fin k → G) × X,
      actionMap G X (α ≫ β) p = actionMap G X α (actionMap G X β p) :=
    fun p => Prod.ext
      (funext fun j : Fin n =>
        show (prefixProd G p.1 (β.toOrderHom (α.toOrderHom j.castSucc)))⁻¹ *
            prefixProd G p.1 (β.toOrderHom (α.toOrderHom j.succ)) = _ from
          (hAlg (prefixProd G p.1 (β.toOrderHom 0))
            (prefixProd G p.1 (β.toOrderHom (α.toOrderHom j.castSucc)))
            (prefixProd G p.1 (β.toOrderHom (α.toOrderHom j.succ)))).symm.trans
          (congrArg₂ (fun u v : G => u⁻¹ * v)
            (hPref p.1 (α.toOrderHom j.castSucc)).symm
            (hPref p.1 (α.toOrderHom j.succ)).symm))
      (show (prefixProd G p.1 (β.toOrderHom (α.toOrderHom 0)))⁻¹ • p.2 = _ from
        (hSmul (prefixProd G p.1 (β.toOrderHom 0))
          (prefixProd G p.1 (β.toOrderHom (α.toOrderHom 0))) p.2).trans
          (congrArg (fun q : G => q⁻¹ • ((prefixProd G p.1 (β.toOrderHom 0))⁻¹ • p.2))
            (hPref p.1 (α.toOrderHom 0)).symm))
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun U => F.obj.mapIso (eqToIso (congrArg op (Opens.ext (Set.ext fun p =>
        iff_of_eq (congrArg (· ∈ (U.unop : Set (actionObj G X n))) (hPt p)))))))
      (fun _ => (F.obj.map_comp _ _).symm.trans
        ((congrArg F.obj.map (Subsingleton.elim _ _)).trans (F.obj.map_comp _ _)))))
    (fun φ => ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun _ => (φ.hom.naturality _).symm)))

/-- Canonical isomorphism `(h_{id})^* ≅ 𝟭`. -/
noncomputable def actionPullbackId (n : ℕ) :
    actionPullback G X (𝟙 (SimplexCategory.mk n)) ≅ 𝟭 (LevelSheaf G X n) :=
  Adjunction.leftAdjointUniq (actionAdjunction G X (𝟙 (SimplexCategory.mk n)))
    (Adjunction.id.ofNatIsoRight (actionPushforwardId G X n).symm)

/-- Canonical isomorphism `(h_{α ≫ β})^* ≅ h_α^* ⋙ h_β^*` (i.e. `(h' ∘ h)^* ≅ h^* ∘ h'^*`). -/
noncomputable def actionPullbackComp {n m k : ℕ}
    (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
    (β : SimplexCategory.mk m ⟶ SimplexCategory.mk k) :
    actionPullback G X (α ≫ β) ≅ actionPullback G X α ⋙ actionPullback G X β :=
  Adjunction.leftAdjointUniq (actionAdjunction G X (α ≫ β))
    (((actionAdjunction G X α).comp (actionAdjunction G X β)).ofNatIsoRight
      (actionPushforwardComp G X α β).symm)

/-- A standard simplicial sheaf `F` of abelian groups on `[G \ X]_•`, with structural morphisms
`θ_h : h^* F_n ⟶ F_m` satisfying `θ_{id} = id` and `θ_{h' ∘ h} = θ_h ∘ h^*(θ_{h'})`. -/
structure SimplicialSheaf : Type (u + 1) where
  obj : (n : ℕ) → LevelSheaf G X n
  map : {n m : ℕ} → (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) →
    (actionPullback G X α).obj (obj n) ⟶ obj m
  map_id : ∀ (n : ℕ),
    map (𝟙 (SimplexCategory.mk n)) = (actionPullbackId G X n).hom.app (obj n)
  map_comp : ∀ {n m k : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
      (β : SimplexCategory.mk m ⟶ SimplexCategory.mk k),
    map (α ≫ β) =
      (actionPullbackComp G X α β).hom.app (obj n) ≫
        (actionPullback G X β).map (map α) ≫ map β

/-- A reversed-arrow simplicial sheaf `F` of abelian groups on `[G \ X]_•`, with structural
morphisms `θ_h : F_m ⟶ h^* F_n` satisfying `θ_{id} = id` and `θ_{h' ∘ h} = h^*(θ_{h'}) ∘ θ_h`. -/
structure RevSimplicialSheaf : Type (u + 1) where
  obj : (n : ℕ) → LevelSheaf G X n
  map : {n m : ℕ} → (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m) →
    obj m ⟶ (actionPullback G X α).obj (obj n)
  map_id : ∀ (n : ℕ),
    map (𝟙 (SimplexCategory.mk n)) = (actionPullbackId G X n).inv.app (obj n)
  map_comp : ∀ {n m k : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m)
      (β : SimplexCategory.mk m ⟶ SimplexCategory.mk k),
    map (α ≫ β) =
      map β ≫ (actionPullback G X β).map (map α) ≫
        (actionPullbackComp G X α β).inv.app (obj n)

end ActionSimplicialSpace

namespace SimplicialSheaf

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Morphisms in `SimplicialSheaf G X`. -/
structure Hom (F₁ F₂ : SimplicialSheaf G X) : Type u where
  app : (n : ℕ) → F₁.obj n ⟶ F₂.obj n
  naturality : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
    (actionPullback G X α).map (app n) ≫ F₂.map α = F₁.map α ≫ app m

noncomputable instance instCategory : Category.{u} (SimplicialSheaf G X) where
  Hom := Hom
  id F :=
    { app := fun n => 𝟙 (F.obj n)
      naturality := fun α =>
        ((congrArg (· ≫ F.map α) ((actionPullback G X α).map_id _)).trans
          (Category.id_comp _)).trans (Category.comp_id _).symm }
  comp f g :=
    { app := fun n => f.app n ≫ g.app n
      naturality := fun α =>
        (congrArg (· ≫ _) ((actionPullback G X α).map_comp _ _)).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (g.naturality α)).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) (f.naturality α)).trans (Category.assoc _ _ _))))) }
  id_comp f :=
    have mkEq : ∀ {U V : SimplicialSheaf G X} (u v : Hom U V), (∀ n, u.app n = v.app n) → u = v :=
      fun u v h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    mkEq _ _ fun n => Category.id_comp (f.app n)
  comp_id f :=
    have mkEq : ∀ {U V : SimplicialSheaf G X} (u v : Hom U V), (∀ n, u.app n = v.app n) → u = v :=
      fun u v h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    mkEq _ _ fun n => Category.comp_id (f.app n)
  assoc f g h :=
    have mkEq : ∀ {U V : SimplicialSheaf G X} (u v : Hom U V), (∀ n, u.app n = v.app n) → u = v :=
      fun u v e => match u, v, funext e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    mkEq _ _ fun n => Category.assoc (f.app n) (g.app n) (h.app n)

noncomputable instance instPreadditive : Preadditive (SimplicialSheaf G X) :=
  have hExt : ∀ {F₁ F₂ : SimplicialSheaf G X} {f g : F₁ ⟶ F₂},
      (∀ n, f.app n = g.app n) → f = g :=
    fun {_ _ f g} h => match f, g, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  { homGroup := fun F₁ F₂ =>
      { zero :=
          { app := fun _ => 0
            naturality := fun {n _} α =>
              ((congrArg (· ≫ F₂.map α)
                ((actionPullback G X α).map_zero (F₁.obj n) (F₂.obj n))).trans
                zero_comp).trans comp_zero.symm }
        add := fun f g =>
          { app := fun n => f.app n + g.app n
            naturality := fun α =>
              ((congrArg (· ≫ F₂.map α) ((actionPullback G X α).map_add)).trans
                (Preadditive.add_comp _ _ _ _ _ _)).trans
                ((congrArg₂ (· + ·) (f.naturality α) (g.naturality α)).trans
                  (Preadditive.comp_add _ _ _ _ _ _).symm) }
        neg := fun f =>
          { app := fun n => -f.app n
            naturality := fun α =>
              ((congrArg (· ≫ F₂.map α) ((actionPullback G X α).map_neg)).trans
                (Preadditive.neg_comp _ _)).trans
                ((congrArg Neg.neg (f.naturality α)).trans (Preadditive.comp_neg _ _).symm) }
        sub := fun f g =>
          { app := fun n => f.app n - g.app n
            naturality := fun α =>
              ((congrArg (· ≫ F₂.map α) ((actionPullback G X α).map_sub)).trans
                (Preadditive.sub_comp _ _ _)).trans
                ((congrArg₂ (· - ·) (f.naturality α) (g.naturality α)).trans
                  (Preadditive.comp_sub _ _ _).symm) }
        nsmul := fun k f =>
          { app := fun n => k • f.app n
            naturality := fun α =>
              ((congrArg (· ≫ F₂.map α) ((actionPullback G X α).map_nsmul)).trans
                (Preadditive.nsmul_comp _ _ _)).trans
                ((congrArg (k • ·) (f.naturality α)).trans
                  (Preadditive.comp_nsmul _ _ _).symm) }
        zsmul := fun k f =>
          { app := fun n => k • f.app n
            naturality := fun α =>
              ((congrArg (· ≫ F₂.map α) ((actionPullback G X α).map_zsmul)).trans
                (Preadditive.zsmul_comp _ _ _)).trans
                ((congrArg (k • ·) (f.naturality α)).trans
                  (Preadditive.comp_zsmul _ _ _).symm) }
        add_assoc := fun _ _ _ => hExt fun _ => add_assoc _ _ _
        zero_add := fun _ => hExt fun _ => zero_add _
        add_zero := fun _ => hExt fun _ => add_zero _
        nsmul_zero := fun _ => hExt fun _ => zero_nsmul _
        nsmul_succ := fun _ _ => hExt fun _ => succ_nsmul _ _
        sub_eq_add_neg := fun _ _ => hExt fun _ => sub_eq_add_neg _ _
        zsmul_zero' := fun _ => hExt fun _ => zero_zsmul _
        zsmul_succ' := fun k f => hExt fun n => SubNegMonoid.zsmul_succ' k (f.app n)
        zsmul_neg' := fun k f => hExt fun n => SubNegMonoid.zsmul_neg' k (f.app n)
        neg_add_cancel := fun _ => hExt fun _ => neg_add_cancel _
        add_comm := fun _ _ => hExt fun _ => add_comm _ _ }
    add_comp := fun _ _ _ _ _ _ => hExt fun _ => Preadditive.add_comp _ _ _ _ _ _
    comp_add := fun _ _ _ _ _ _ => hExt fun _ => Preadditive.comp_add _ _ _ _ _ _ }

noncomputable instance instHasZeroObject : HasZeroObject (SimplicialSheaf G X) :=
  have hExt : ∀ {F₁ F₂ : SimplicialSheaf G X} {f g : F₁ ⟶ F₂},
      (∀ n, f.app n = g.app n) → f = g :=
    fun {_ _ f g} h => match f, g, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  ⟨⟨{ obj := fun _ => 0
      map := fun _ => 0
      map_id := fun n => ((actionPullback G X (𝟙 (SimplexCategory.mk n))).map_isZero
        (isZero_zero _)).eq_of_src _ _
      map_comp := fun α β => ((actionPullback G X (α ≫ β)).map_isZero
        (isZero_zero _)).eq_of_src _ _ },
    fun _ => ⟨{ default := 0, uniq := fun _ => hExt fun _ => (isZero_zero _).eq_of_src _ _ }⟩,
    fun _ => ⟨{ default := 0, uniq := fun _ => hExt fun _ => (isZero_zero _).eq_of_tgt _ _ }⟩⟩⟩

/-- Binary biproduct data in `SimplicialSheaf G X`. -/
noncomputable def biprodData (F₁ F₂ : SimplicialSheaf G X) :
    BinaryBiproductData F₁ F₂ :=
  have hExt : ∀ {A B : SimplicialSheaf G X} {f g : A ⟶ B}, (∀ n, f.app n = g.app n) → f = g :=
    fun {_ _ f g} h => match f, g, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  let m : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b),
      (actionPullback G X γ).obj (F₁.obj a ⊞ F₂.obj a) ⟶ F₁.obj b ⊞ F₂.obj b :=
    fun γ =>
      (actionPullback G X γ).map biprod.fst ≫ F₁.map γ ≫ biprod.inl +
        (actionPullback G X γ).map biprod.snd ≫ F₂.map γ ≫ biprod.inr
  have hInl : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b),
      (actionPullback G X γ).map biprod.inl ≫ m γ = F₁.map γ ≫ biprod.inl :=
    fun {a _} γ => (Preadditive.comp_add _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (((actionPullback G X γ).map_comp _ _).symm.trans
            ((congrArg _ biprod.inl_fst).trans ((actionPullback G X γ).map_id _)))).trans
            (Category.id_comp _)))
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (((actionPullback G X γ).map_comp _ _).symm.trans
            ((congrArg _ biprod.inl_snd).trans
              ((actionPullback G X γ).map_zero (F₁.obj a) (F₂.obj a))))).trans
            zero_comp))).trans (add_zero _))
  have hInr : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b),
      (actionPullback G X γ).map biprod.inr ≫ m γ = F₂.map γ ≫ biprod.inr :=
    fun {a _} γ => (Preadditive.comp_add _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·)
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (((actionPullback G X γ).map_comp _ _).symm.trans
            ((congrArg _ biprod.inr_fst).trans
              ((actionPullback G X γ).map_zero (F₂.obj a) (F₁.obj a))))).trans
            zero_comp))
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (((actionPullback G X γ).map_comp _ _).symm.trans
            ((congrArg _ biprod.inr_snd).trans ((actionPullback G X γ).map_id _)))).trans
            (Category.id_comp _)))).trans (zero_add _))
  have hBipExt : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
      {Y : LevelSheaf G X b} {u v : (actionPullback G X γ).obj (F₁.obj a ⊞ F₂.obj a) ⟶ Y},
      (actionPullback G X γ).map biprod.inl ≫ u = (actionPullback G X γ).map biprod.inl ≫ v →
      (actionPullback G X γ).map biprod.inr ≫ u = (actionPullback G X γ).map biprod.inr ≫ v →
      u = v :=
    fun {a _} γ {_ u v} h₁ h₂ =>
      let pb := actionPullback G X γ
      have hId : pb.map (biprod.fst : F₁.obj a ⊞ F₂.obj a ⟶ F₁.obj a) ≫ pb.map biprod.inl +
          pb.map biprod.snd ≫ pb.map biprod.inr = 𝟙 (pb.obj (F₁.obj a ⊞ F₂.obj a)) :=
        (congrArg₂ (· + ·) (pb.map_comp _ _).symm (pb.map_comp _ _).symm).trans
          (pb.map_add.symm.trans ((congrArg pb.map biprod.total).trans (pb.map_id _)))
      (Category.id_comp u).symm.trans
        ((congrArg (· ≫ u) hId.symm).trans
          ((Preadditive.add_comp _ _ _ _ _ _).trans
            ((congrArg₂ (· + ·)
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm))
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))).trans
              ((Preadditive.add_comp _ _ _ _ _ _).symm.trans
                ((congrArg (· ≫ v) hId).trans (Category.id_comp v))))))
  let B : SimplicialSheaf G X :=
    { obj := fun n => F₁.obj n ⊞ F₂.obj n
      map := fun γ => m γ
      map_id := fun n => hBipExt (𝟙 (SimplexCategory.mk n))
        ((hInl _).trans ((congrArg (· ≫ biprod.inl) (F₁.map_id n)).trans
          ((actionPullbackId G X n).hom.naturality biprod.inl).symm))
        ((hInr _).trans ((congrArg (· ≫ biprod.inr) (F₂.map_id n)).trans
          ((actionPullbackId G X n).hom.naturality biprod.inr).symm))
      map_comp := fun {n₁ n₂ n₃} α β =>
        have step : ∀ (S : SimplicialSheaf G X)
            (i₁ : S.obj n₁ ⟶ F₁.obj n₁ ⊞ F₂.obj n₁)
            (i₂ : S.obj n₂ ⟶ F₁.obj n₂ ⊞ F₂.obj n₂)
            (i₃ : S.obj n₃ ⟶ F₁.obj n₃ ⊞ F₂.obj n₃),
            (actionPullback G X α).map i₁ ≫ m α = S.map α ≫ i₂ →
            (actionPullback G X β).map i₂ ≫ m β = S.map β ≫ i₃ →
            (actionPullback G X (α ≫ β)).map i₁ ≫ m (α ≫ β) = S.map (α ≫ β) ≫ i₃ →
            (actionPullback G X (α ≫ β)).map i₁ ≫ m (α ≫ β) =
              (actionPullback G X (α ≫ β)).map i₁ ≫
                (actionPullbackComp G X α β).hom.app (F₁.obj n₁ ⊞ F₂.obj n₁) ≫
                (actionPullback G X β).map (m α) ≫ m β :=
          fun S i₁ _ i₃ eα eβ eαβ =>
            let c := actionPullbackComp G X α β
            let r := (actionPullback G X β).map (m α) ≫ m β
            have hN : (actionPullback G X (α ≫ β)).map i₁ ≫ c.hom.app _ =
                c.hom.app (S.obj n₁) ≫ (actionPullback G X α ⋙ actionPullback G X β).map i₁ :=
              c.hom.naturality i₁
            have hM : (actionPullback G X β).map ((actionPullback G X α).map i₁) ≫ r =
                ((actionPullback G X β).map (S.map α) ≫ S.map β) ≫ i₃ :=
              (Category.assoc _ _ (m β)).symm.trans
                ((congrArg (· ≫ m β) (((actionPullback G X β).map_comp _ _).symm.trans
                  ((congrArg (actionPullback G X β).map eα).trans
                    ((actionPullback G X β).map_comp _ _)))).trans
                  ((Category.assoc _ _ (m β)).trans
                    ((congrArg (_ ≫ ·) eβ).trans (Category.assoc _ _ i₃).symm)))
            eαβ.trans ((congrArg (· ≫ i₃) (S.map_comp α β)).trans
              ((Category.assoc (c.hom.app (S.obj n₁)) _ i₃).trans
                ((congrArg (c.hom.app (S.obj n₁) ≫ ·) hM.symm).trans
                  ((Category.assoc (c.hom.app (S.obj n₁)) _ r).symm.trans
                    ((congrArg (· ≫ r) hN.symm).trans (Category.assoc _ _ r))))))
        hBipExt (α ≫ β)
          (step F₁ biprod.inl biprod.inl biprod.inl (hInl α) (hInl β) (hInl (α ≫ β)))
          (step F₂ biprod.inr biprod.inr biprod.inr (hInr α) (hInr β) (hInr (α ≫ β))) }
  { bicone :=
      { pt := B
        fst :=
          { app := fun _ => biprod.fst
            naturality := fun _ =>
              ((Preadditive.add_comp _ _ _ _ _ _).trans
                ((congrArg₂ (· + ·)
                  ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
                    (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) biprod.inl_fst).trans
                      (Category.comp_id _)))))
                  ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) biprod.inr_fst).trans
                      comp_zero)).trans comp_zero)))).trans (add_zero _))).symm }
        snd :=
          { app := fun _ => biprod.snd
            naturality := fun _ =>
              ((Preadditive.add_comp _ _ _ _ _ _).trans
                ((congrArg₂ (· + ·)
                  ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
                    ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) biprod.inl_snd).trans
                      comp_zero)).trans comp_zero)))
                  ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
                    (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) biprod.inr_snd).trans
                      (Category.comp_id _)))))).trans (zero_add _))).symm }
        inl := { app := fun _ => biprod.inl, naturality := fun γ => hInl γ }
        inr := { app := fun _ => biprod.inr, naturality := fun γ => hInr γ }
        inl_fst := hExt fun _ => biprod.inl_fst
        inl_snd := hExt fun _ => biprod.inl_snd
        inr_fst := hExt fun _ => biprod.inr_fst
        inr_snd := hExt fun _ => biprod.inr_snd }
    isBilimit := isBinaryBilimitOfTotal _ (hExt fun _ => biprod.total) }

noncomputable instance instHasBinaryBiproducts : HasBinaryBiproducts (SimplicialSheaf G X) :=
  ⟨fun F₁ F₂ => ⟨⟨biprodData F₁ F₂⟩⟩⟩

/-- Explicit kernel cone in `SimplicialSheaf G X`. -/
noncomputable def kernelLimitCone {F₁ F₂ : SimplicialSheaf G X} (f : F₁ ⟶ F₂) :
    LimitCone (parallelPair f 0) :=
  have hExt : ∀ {A B : SimplicialSheaf G X} {u v : A ⟶ B}, (∀ n, u.app n = v.app n) → u = v :=
    fun {_ _ u v} h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have hCond : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      ((actionPullback G X α).map (kernel.ι (f.app n)) ≫ F₁.map α) ≫ f.app m = 0 :=
    fun {n _} α => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (f.naturality α).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ F₂.map α)
            (((actionPullback G X α).map_comp _ _).symm.trans
              ((congrArg ((actionPullback G X α).map) (kernel.condition (f.app n))).trans
                ((actionPullback G X α).map_zero (kernel (f.app n)) (F₂.obj n))))).trans
            zero_comp)))
  let km : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      (actionPullback G X α).obj (kernel (f.app n)) ⟶ kernel (f.app m) :=
    fun α => kernel.lift (f.app _) _ (hCond α)
  have hNat : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      km α ≫ kernel.ι (f.app m) = (actionPullback G X α).map (kernel.ι (f.app n)) ≫ F₁.map α :=
    fun α => kernel.lift_ι (f.app _) _ (hCond α)
  let K : SimplicialSheaf G X :=
    { obj := fun n => kernel (f.app n)
      map := fun α => km α
      map_id := fun n => equalizer.hom_ext
        ((hNat (𝟙 (SimplexCategory.mk n))).trans
          ((congrArg (_ ≫ ·) (F₁.map_id n)).trans
            ((actionPullbackId G X n).hom.naturality (kernel.ι (f.app n)))))
      map_comp := fun {n _ k} α β => equalizer.hom_ext
        (let c := actionPullbackComp G X α β
         let ιn := kernel.ι (f.app n)
         let ιk := kernel.ι (f.app k)
         let r := (actionPullback G X β).map (F₁.map α) ≫ F₁.map β
         have hN : (actionPullback G X (α ≫ β)).map ιn ≫ c.hom.app (F₁.obj n) =
             c.hom.app (kernel (f.app n)) ≫
               (actionPullback G X α ⋙ actionPullback G X β).map ιn := c.hom.naturality ιn
         have hM : ((actionPullback G X β).map (km α) ≫ km β) ≫ ιk =
             (actionPullback G X β).map ((actionPullback G X α).map ιn) ≫ r :=
           (Category.assoc _ (km β) ιk).trans
             ((congrArg (_ ≫ ·) (hNat β)).trans
               ((Category.assoc _ _ (F₁.map β)).symm.trans
                 ((congrArg (· ≫ F₁.map β) (((actionPullback G X β).map_comp _ _).symm.trans
                   ((congrArg (actionPullback G X β).map (hNat α)).trans
                     ((actionPullback G X β).map_comp _ _)))).trans
                   (Category.assoc _ _ (F₁.map β)))))
         (hNat (α ≫ β)).trans ((congrArg (_ ≫ ·) (F₁.map_comp α β)).trans
           ((Category.assoc _ (c.hom.app (F₁.obj n)) r).symm.trans
             ((congrArg (· ≫ r) hN).trans
               ((Category.assoc (c.hom.app (kernel (f.app n))) _ r).trans
                 ((congrArg (c.hom.app (kernel (f.app n)) ≫ ·) hM.symm).trans
                   ((Category.assoc (c.hom.app (kernel (f.app n))) _ ιk).symm.trans
                     (congrArg (· ≫ ιk) (Category.assoc _ _ (km β)))))))))) }
  let fk : KernelFork f := KernelFork.ofι (Z := K)
    { app := fun n => kernel.ι (f.app n), naturality := fun α => (hNat α).symm }
    (hExt fun n => (kernel.condition (f.app n) : kernel.ι (f.app n) ≫ f.app n = 0))
  { cone := fk
    isLimit := Fork.IsLimit.mk fk
      (fun s =>
        have hs : ∀ n, s.ι.app n ≫ f.app n = 0 :=
          fun n => (congrArg (fun g : s.pt ⟶ F₂ => g.app n) s.condition).trans
            (comp_zero (f := s.ι.app n))
        { app := fun n => kernel.lift (f.app n) (s.ι.app n) (hs n)
          naturality := fun {n m} α => equalizer.hom_ext
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (hNat α)).trans
                ((Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ F₁.map α)
                    (((actionPullback G X α).map_comp _ _).symm.trans
                      (congrArg ((actionPullback G X α).map)
                        (kernel.lift_ι (f.app n) (s.ι.app n) (hs n))))).trans
                    ((s.ι.naturality α).trans
                      ((congrArg (s.pt.map α ≫ ·)
                        (kernel.lift_ι (f.app m) (s.ι.app m) (hs m)).symm).trans
                        (Category.assoc _ _ _).symm)))))) })
      (fun s => hExt fun n => kernel.lift_ι (f.app n) (s.ι.app n) _)
      (fun s _ hm => hExt fun n => equalizer.hom_ext
        ((congrArg (fun g : s.pt ⟶ F₁ => g.app n) hm).trans
          (kernel.lift_ι (f.app n) (s.ι.app n) _).symm)) }

/-- Explicit cokernel cocone in `SimplicialSheaf G X`. -/
noncomputable def cokernelColimitCocone {F₁ F₂ : SimplicialSheaf G X} (f : F₁ ⟶ F₂) :
    ColimitCocone (parallelPair f 0) :=
  have hExt : ∀ {A B : SimplicialSheaf G X} {u v : A ⟶ B}, (∀ n, u.app n = v.app n) → u = v :=
    fun {_ _ u v} h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have hCond : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      (actionPullback G X α).map (f.app n) ≫ (F₂.map α ≫ cokernel.π (f.app m)) = 0 :=
    fun {_ m} α => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (f.naturality α)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (cokernel.condition (f.app m))).trans comp_zero)))
  let cm : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      (actionPullback G X α).obj (cokernel (f.app n)) ⟶ cokernel (f.app m) :=
    fun {n m} α => (PreservesCokernel.iso (actionPullback G X α) (f.app n)).hom ≫
      cokernel.desc _ (F₂.map α ≫ cokernel.π (f.app m)) (hCond α)
  have hNat : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      (actionPullback G X α).map (cokernel.π (f.app n)) ≫ cm α =
        F₂.map α ≫ cokernel.π (f.app m) :=
    fun {n _} α => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (PreservesCokernel.π_iso_hom (actionPullback G X α) (f.app n))).trans
        (cokernel.π_desc _ _ _))
  have hEpi : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      Epi ((actionPullback G X α).map (cokernel.π (f.app n))) :=
    fun {n _} α => Functor.map_epi (actionPullback G X α) (cokernel.π (f.app n))
  let Q : SimplicialSheaf G X :=
    { obj := fun n => cokernel (f.app n)
      map := fun α => cm α
      map_id := fun n =>
        haveI := hEpi (𝟙 (SimplexCategory.mk n))
        (cancel_epi _).mp
          ((hNat (𝟙 (SimplexCategory.mk n))).trans
            ((congrArg (· ≫ _) (F₂.map_id n)).trans
              ((actionPullbackId G X n).hom.naturality (cokernel.π (f.app n))).symm))
      map_comp := fun {n _ k} α β =>
        haveI := hEpi (α ≫ β)
        (cancel_epi _).mp
          (let c := actionPullbackComp G X α β
           let πn := cokernel.π (f.app n)
           let πk := cokernel.π (f.app k)
           let r := (actionPullback G X β).map (cm α) ≫ cm β
           have hN : (actionPullback G X (α ≫ β)).map πn ≫ c.hom.app (cokernel (f.app n)) =
               c.hom.app (F₂.obj n) ≫
                 (actionPullback G X α ⋙ actionPullback G X β).map πn := c.hom.naturality πn
           have hM : (actionPullback G X β).map ((actionPullback G X α).map πn) ≫ r =
               ((actionPullback G X β).map (F₂.map α) ≫ F₂.map β) ≫ πk :=
             (Category.assoc _ _ (cm β)).symm.trans
               ((congrArg (· ≫ cm β) (((actionPullback G X β).map_comp _ _).symm.trans
                 ((congrArg (actionPullback G X β).map (hNat α)).trans
                   ((actionPullback G X β).map_comp _ _)))).trans
                 ((Category.assoc _ _ (cm β)).trans
                   ((congrArg (_ ≫ ·) (hNat β)).trans (Category.assoc _ _ πk).symm)))
           (hNat (α ≫ β)).trans ((congrArg (· ≫ πk) (F₂.map_comp α β)).trans
             ((Category.assoc (c.hom.app (F₂.obj n)) _ πk).trans
               ((congrArg (c.hom.app (F₂.obj n) ≫ ·) hM.symm).trans
                 ((Category.assoc (c.hom.app (F₂.obj n)) _ r).symm.trans
                   ((congrArg (· ≫ r) hN.symm).trans (Category.assoc _ _ r))))))) }
  let cf : CokernelCofork f := CokernelCofork.ofπ (Z := Q)
    { app := fun n => cokernel.π (f.app n), naturality := fun α => hNat α }
    (hExt fun n => (cokernel.condition (f.app n) : f.app n ≫ cokernel.π (f.app n) = 0))
  { cocone := cf
    isColimit := Cofork.IsColimit.mk cf
      (fun s =>
        have hs : ∀ n, f.app n ≫ s.π.app n = 0 :=
          fun n => (congrArg (fun g : F₁ ⟶ s.pt => g.app n) s.condition).trans
            (zero_comp (f := s.π.app n))
        { app := fun n => cokernel.desc (f.app n) (s.π.app n) (hs n)
          naturality := fun {n m} α =>
            haveI := hEpi α
            (cancel_epi _).mp
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ s.pt.map α)
                  (((actionPullback G X α).map_comp _ _).symm.trans
                    (congrArg ((actionPullback G X α).map)
                      (cokernel.π_desc (f.app n) (s.π.app n) (hs n))))).trans
                  ((s.π.naturality α).trans
                    ((congrArg (F₂.map α ≫ ·)
                      (cokernel.π_desc (f.app m) (s.π.app m) (hs m)).symm).trans
                      ((Category.assoc _ _ _).symm.trans
                        ((congrArg (· ≫ _) (hNat α).symm).trans
                          (Category.assoc _ _ _))))))) })
      (fun s => hExt fun n => cokernel.π_desc (f.app n) (s.π.app n) _)
      (fun s _ hm => hExt fun n => coequalizer.hom_ext
        ((congrArg (fun g : F₂ ⟶ s.pt => g.app n) hm).trans
          (cokernel.π_desc (f.app n) (s.π.app n) _).symm)) }

noncomputable instance instAbelian : Abelian (SimplicialSheaf G X) :=
  have hExt : ∀ {A B : SimplicialSheaf G X} {u v : A ⟶ B}, (∀ n, u.app n = v.app n) → u = v :=
    fun {_ _ u v} h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  letI : HasKernels (SimplicialSheaf G X) := ⟨fun f => ⟨⟨kernelLimitCone f⟩⟩⟩
  letI : HasCokernels (SimplicialSheaf G X) := ⟨fun f => ⟨⟨cokernelColimitCocone f⟩⟩⟩
  letI : HasFiniteProducts (SimplicialSheaf G X) := hasFiniteProducts_of_has_binary_and_terminal
  letI : IsNormalMonoCategory (SimplicialSheaf G X) :=
    ⟨fun {F₁ F₂} f _ =>
      let kf := (kernelLimitCone f).cone
      let cf := (cokernelColimitCocone f).cocone
      have hMono : ∀ n, Mono (f.app n) := fun n =>
        Preadditive.mono_of_kernel_zero
          ((rfl : kernel.ι (f.app n) = (Fork.ι kf).app n).trans
            (congrArg (fun g : kf.pt ⟶ F₁ => g.app n)
              ((cancel_mono f).mp ((KernelFork.condition kf).trans zero_comp.symm))))
      let nm : ∀ n, NormalMono (f.app n) := fun n =>
        haveI := hMono n; normalMonoOfMono (f.app n)
      ⟨{ Z := cf.pt
         g := Cofork.π cf
         w := CokernelCofork.condition cf
         isLimit := Fork.IsLimit.mk _
           (fun s =>
             let liftN : ∀ n, { l : s.pt.obj n ⟶ F₁.obj n // l ≫ f.app n = s.ι.app n } :=
               fun n =>
                 have hw : s.ι.app n ≫ cokernel.π (f.app n) = 0 :=
                   (rfl : s.ι.app n ≫ cokernel.π (f.app n) =
                     s.ι.app n ≫ (Cofork.π cf).app n).trans
                     ((congrArg (fun g : s.pt ⟶ cf.pt => g.app n) s.condition).trans
                       (comp_zero (f := s.ι.app n)))
                 letI := nm n
                 NormalMono.lift' (f.app n) (s.ι.app n)
                   (((congrArg (s.ι.app n ≫ ·)
                       (cokernel.π_desc (f.app n) (nm n).g (nm n).w).symm).trans
                       ((Category.assoc _ _ _).symm.trans
                         ((congrArg (· ≫ _) hw).trans zero_comp))))
             { app := fun n => (liftN n).1
               naturality := fun {n m} α =>
                 haveI := hMono m
                 (cancel_mono (f.app m)).mp
                   ((Category.assoc _ _ _).trans
                     ((congrArg (_ ≫ ·) (f.naturality α).symm).trans
                       ((Category.assoc _ _ _).symm.trans
                         ((congrArg (· ≫ F₂.map α)
                           (((actionPullback G X α).map_comp _ _).symm.trans
                             (congrArg ((actionPullback G X α).map) (liftN n).2))).trans
                           ((s.ι.naturality α).trans
                             ((congrArg (s.pt.map α ≫ ·) (liftN m).2.symm).trans
                               (Category.assoc _ _ _).symm)))))) })
           (fun s => hExt fun n =>
             have hw : s.ι.app n ≫ cokernel.π (f.app n) = 0 :=
               (rfl : s.ι.app n ≫ cokernel.π (f.app n) =
                 s.ι.app n ≫ (Cofork.π cf).app n).trans
                 ((congrArg (fun g : s.pt ⟶ cf.pt => g.app n) s.condition).trans
                   (comp_zero (f := s.ι.app n)))
             letI := nm n
             (NormalMono.lift' (f.app n) (s.ι.app n)
               ((congrArg (s.ι.app n ≫ ·)
                 (cokernel.π_desc (f.app n) (nm n).g (nm n).w).symm).trans
                 ((Category.assoc _ _ _).symm.trans
                   ((congrArg (· ≫ _) hw).trans zero_comp)))).2)
           (fun s _ hm => hExt fun n =>
             haveI := hMono n
             have hw : s.ι.app n ≫ cokernel.π (f.app n) = 0 :=
               (rfl : s.ι.app n ≫ cokernel.π (f.app n) =
                 s.ι.app n ≫ (Cofork.π cf).app n).trans
                 ((congrArg (fun g : s.pt ⟶ cf.pt => g.app n) s.condition).trans
                   (comp_zero (f := s.ι.app n)))
             letI := nm n
             (cancel_mono (f.app n)).mp
               ((congrArg (fun g : s.pt ⟶ F₂ => g.app n) hm).trans
                 (NormalMono.lift' (f.app n) (s.ι.app n)
                   ((congrArg (s.ι.app n ≫ ·)
                     (cokernel.π_desc (f.app n) (nm n).g (nm n).w).symm).trans
                     ((Category.assoc _ _ _).symm.trans
                       ((congrArg (· ≫ _) hw).trans zero_comp)))).2.symm)) }⟩⟩
  letI : IsNormalEpiCategory (SimplicialSheaf G X) :=
    ⟨fun {F₁ F₂} f _ =>
      let kf := (kernelLimitCone f).cone
      let cf := (cokernelColimitCocone f).cocone
      have hEpi : ∀ n, Epi (f.app n) := fun n =>
        Preadditive.epi_of_cokernel_zero
          ((rfl : cokernel.π (f.app n) = (Cofork.π cf).app n).trans
            (congrArg (fun g : F₂ ⟶ cf.pt => g.app n)
              ((cancel_epi f).mp ((CokernelCofork.condition cf).trans comp_zero.symm))))
      let ne : ∀ n, NormalEpi (f.app n) := fun n =>
        haveI := hEpi n; normalEpiOfEpi (f.app n)
      ⟨{ W := kf.pt
         g := Fork.ι kf
         w := KernelFork.condition kf
         isColimit := Cofork.IsColimit.mk _
           (fun s =>
             let descN : ∀ n, { d : F₂.obj n ⟶ s.pt.obj n // f.app n ≫ d = s.π.app n } :=
               fun n =>
                 have hw : kernel.ι (f.app n) ≫ s.π.app n = 0 :=
                   (rfl : kernel.ι (f.app n) ≫ s.π.app n =
                     (Fork.ι kf).app n ≫ s.π.app n).trans
                     ((congrArg (fun g : kf.pt ⟶ s.pt => g.app n) s.condition).trans
                       (zero_comp (f := s.π.app n)))
                 letI := ne n
                 NormalEpi.desc' (f.app n) (s.π.app n)
                   ((congrArg (· ≫ s.π.app n)
                     (kernel.lift_ι (f.app n) (ne n).g (ne n).w).symm).trans
                     ((Category.assoc _ _ _).trans
                       ((congrArg (_ ≫ ·) hw).trans comp_zero)))
             { app := fun n => (descN n).1
               naturality := fun {n m} α =>
                 haveI := hEpi n
                 haveI : Epi ((actionPullback G X α).map (f.app n)) :=
                   Functor.map_epi (actionPullback G X α) (f.app n)
                 (cancel_epi ((actionPullback G X α).map (f.app n))).mp
                   ((Category.assoc _ _ _).symm.trans
                     ((congrArg (· ≫ s.pt.map α)
                       (((actionPullback G X α).map_comp _ _).symm.trans
                         (congrArg ((actionPullback G X α).map) (descN n).2))).trans
                       ((s.π.naturality α).trans
                         ((congrArg (F₁.map α ≫ ·) (descN m).2.symm).trans
                           ((Category.assoc _ _ _).symm.trans
                             ((congrArg (· ≫ _) (f.naturality α).symm).trans
                               (Category.assoc _ _ _))))))) })
           (fun s => hExt fun n =>
             have hw : kernel.ι (f.app n) ≫ s.π.app n = 0 :=
               (rfl : kernel.ι (f.app n) ≫ s.π.app n =
                 (Fork.ι kf).app n ≫ s.π.app n).trans
                 ((congrArg (fun g : kf.pt ⟶ s.pt => g.app n) s.condition).trans
                   (zero_comp (f := s.π.app n)))
             letI := ne n
             (NormalEpi.desc' (f.app n) (s.π.app n)
               ((congrArg (· ≫ s.π.app n)
                 (kernel.lift_ι (f.app n) (ne n).g (ne n).w).symm).trans
                 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans comp_zero)))).2)
           (fun s _ hm => hExt fun n =>
             haveI := hEpi n
             have hw : kernel.ι (f.app n) ≫ s.π.app n = 0 :=
               (rfl : kernel.ι (f.app n) ≫ s.π.app n =
                 (Fork.ι kf).app n ≫ s.π.app n).trans
                 ((congrArg (fun g : kf.pt ⟶ s.pt => g.app n) s.condition).trans
                   (zero_comp (f := s.π.app n)))
             letI := ne n
             (cancel_epi (f.app n)).mp
               ((congrArg (fun g : F₁ ⟶ s.pt => g.app n) hm).trans
                 (NormalEpi.desc' (f.app n) (s.π.app n)
                   ((congrArg (· ≫ s.π.app n)
                     (kernel.lift_ι (f.app n) (ne n).g (ne n).w).symm).trans
                     ((Category.assoc _ _ _).trans
                       ((congrArg (_ ≫ ·) hw).trans comp_zero)))).2.symm)) }⟩⟩
  Abelian.mk

noncomputable instance instHasDerivedCategory :
    HasDerivedCategory.{u + 1} (SimplicialSheaf G X) :=
  HasDerivedCategory.standard (SimplicialSheaf G X)

/-- A standard simplicial sheaf is Cartesian if all structural maps `θ_h` are isomorphisms. -/
def IsCartesian (F : SimplicialSheaf G X) : Prop :=
  ∀ ⦃n m : ℕ⦄ (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m), IsIso (F.map α)

end SimplicialSheaf

namespace RevSimplicialSheaf

variable {G X : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Morphisms in `RevSimplicialSheaf G X`. -/
structure Hom (F₁ F₂ : RevSimplicialSheaf G X) : Type u where
  app : (n : ℕ) → F₁.obj n ⟶ F₂.obj n
  naturality : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
    app m ≫ F₂.map α = F₁.map α ≫ (actionPullback G X α).map (app n)

noncomputable instance instCategory : Category.{u} (RevSimplicialSheaf G X) where
  Hom := Hom
  id F :=
    { app := fun n => 𝟙 (F.obj n)
      naturality := fun α =>
        (Category.id_comp _).trans
          ((Category.comp_id _).symm.trans
            (congrArg (F.map α ≫ ·) ((actionPullback G X α).map_id _).symm)) }
  comp {F₁ _ _} f g :=
    { app := fun n => f.app n ≫ g.app n
      naturality := fun α =>
        (Category.assoc _ _ _).trans
          ((congrArg (f.app _ ≫ ·) (g.naturality α)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (f.naturality α)).trans
                ((Category.assoc _ _ _).trans
                  (congrArg (F₁.map α ≫ ·) ((actionPullback G X α).map_comp _ _).symm))))) }
  id_comp f :=
    have mkEq : ∀ {U V : RevSimplicialSheaf G X} (u v : Hom U V),
        (∀ n, u.app n = v.app n) → u = v :=
      fun u v h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    mkEq _ _ fun n => Category.id_comp (f.app n)
  comp_id f :=
    have mkEq : ∀ {U V : RevSimplicialSheaf G X} (u v : Hom U V),
        (∀ n, u.app n = v.app n) → u = v :=
      fun u v h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    mkEq _ _ fun n => Category.comp_id (f.app n)
  assoc f g h :=
    have mkEq : ∀ {U V : RevSimplicialSheaf G X} (u v : Hom U V),
        (∀ n, u.app n = v.app n) → u = v :=
      fun u v e => match u, v, funext e with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
    mkEq _ _ fun n => Category.assoc (f.app n) (g.app n) (h.app n)

noncomputable instance instPreadditive : Preadditive (RevSimplicialSheaf G X) :=
  have hExt : ∀ {F₁ F₂ : RevSimplicialSheaf G X} {f g : F₁ ⟶ F₂},
      (∀ n, f.app n = g.app n) → f = g :=
    fun {_ _ f g} h => match f, g, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  { homGroup := fun F₁ F₂ =>
      { zero :=
          { app := fun _ => 0
            naturality := fun {n _} α =>
              zero_comp.trans (comp_zero.symm.trans
                (congrArg (F₁.map α ≫ ·)
                  ((actionPullback G X α).map_zero (F₁.obj n) (F₂.obj n)).symm)) }
        add := fun f g =>
          { app := fun n => f.app n + g.app n
            naturality := fun α =>
              (Preadditive.add_comp _ _ _ _ _ _).trans
                ((congrArg₂ (· + ·) (f.naturality α) (g.naturality α)).trans
                  ((Preadditive.comp_add _ _ _ _ _ _).symm.trans
                    (congrArg (F₁.map α ≫ ·) (actionPullback G X α).map_add.symm))) }
        neg := fun f =>
          { app := fun n => -f.app n
            naturality := fun α =>
              (Preadditive.neg_comp _ _).trans
                ((congrArg Neg.neg (f.naturality α)).trans
                  ((Preadditive.comp_neg _ _).symm.trans
                    (congrArg (F₁.map α ≫ ·) ((actionPullback G X α).map_neg).symm))) }
        sub := fun f g =>
          { app := fun n => f.app n - g.app n
            naturality := fun α =>
              (Preadditive.sub_comp _ _ _).trans
                ((congrArg₂ (· - ·) (f.naturality α) (g.naturality α)).trans
                  ((Preadditive.comp_sub _ _ _).symm.trans
                    (congrArg (F₁.map α ≫ ·) ((actionPullback G X α).map_sub).symm))) }
        nsmul := fun k f =>
          { app := fun n => k • f.app n
            naturality := fun α =>
              (Preadditive.nsmul_comp _ _ _).trans
                ((congrArg (k • ·) (f.naturality α)).trans
                  ((Preadditive.comp_nsmul _ _ _).symm.trans
                    (congrArg (F₁.map α ≫ ·) ((actionPullback G X α).map_nsmul).symm))) }
        zsmul := fun k f =>
          { app := fun n => k • f.app n
            naturality := fun α =>
              (Preadditive.zsmul_comp _ _ _).trans
                ((congrArg (k • ·) (f.naturality α)).trans
                  ((Preadditive.comp_zsmul _ _ _).symm.trans
                    (congrArg (F₁.map α ≫ ·) ((actionPullback G X α).map_zsmul).symm))) }
        add_assoc := fun _ _ _ => hExt fun _ => add_assoc _ _ _
        zero_add := fun _ => hExt fun _ => zero_add _
        add_zero := fun _ => hExt fun _ => add_zero _
        nsmul_zero := fun _ => hExt fun _ => zero_nsmul _
        nsmul_succ := fun _ _ => hExt fun _ => succ_nsmul _ _
        sub_eq_add_neg := fun _ _ => hExt fun _ => sub_eq_add_neg _ _
        zsmul_zero' := fun _ => hExt fun _ => zero_zsmul _
        zsmul_succ' := fun k f => hExt fun n => SubNegMonoid.zsmul_succ' k (f.app n)
        zsmul_neg' := fun k f => hExt fun n => SubNegMonoid.zsmul_neg' k (f.app n)
        neg_add_cancel := fun _ => hExt fun _ => neg_add_cancel _
        add_comm := fun _ _ => hExt fun _ => add_comm _ _ }
    add_comp := fun _ _ _ _ _ _ => hExt fun _ => Preadditive.add_comp _ _ _ _ _ _
    comp_add := fun _ _ _ _ _ _ => hExt fun _ => Preadditive.comp_add _ _ _ _ _ _ }

noncomputable instance instHasZeroObject : HasZeroObject (RevSimplicialSheaf G X) :=
  have hExt : ∀ {F₁ F₂ : RevSimplicialSheaf G X} {f g : F₁ ⟶ F₂},
      (∀ n, f.app n = g.app n) → f = g :=
    fun {_ _ f g} h => match f, g, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  ⟨⟨{ obj := fun _ => 0
      map := fun _ => 0
      map_id := fun _ => (isZero_zero _).eq_of_src _ _
      map_comp := fun _ _ => (isZero_zero _).eq_of_src _ _ },
    fun _ => ⟨{ default := 0, uniq := fun _ => hExt fun _ => (isZero_zero _).eq_of_src _ _ }⟩,
    fun _ => ⟨{ default := 0, uniq := fun _ => hExt fun _ => (isZero_zero _).eq_of_tgt _ _ }⟩⟩⟩

/-- Binary biproduct data in `RevSimplicialSheaf G X`. -/
noncomputable def biprodData (F₁ F₂ : RevSimplicialSheaf G X) :
    BinaryBiproductData F₁ F₂ :=
  have hExt : ∀ {A B : RevSimplicialSheaf G X} {u v : A ⟶ B}, (∀ n, u.app n = v.app n) → u = v :=
    fun {_ _ u v} h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  let m : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b),
      F₁.obj b ⊞ F₂.obj b ⟶ (actionPullback G X γ).obj (F₁.obj a ⊞ F₂.obj a) :=
    fun γ =>
      biprod.fst ≫ F₁.map γ ≫ (actionPullback G X γ).map biprod.inl +
        biprod.snd ≫ F₂.map γ ≫ (actionPullback G X γ).map biprod.inr
  have hFst : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b),
      m γ ≫ (actionPullback G X γ).map biprod.fst = biprod.fst ≫ F₁.map γ :=
    fun {a _} γ => (Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·)
        ((Category.assoc _ _ _).trans (congrArg (biprod.fst ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (F₁.map γ ≫ ·) (((actionPullback G X γ).map_comp _ _).symm.trans
              ((congrArg _ biprod.inl_fst).trans ((actionPullback G X γ).map_id _)))).trans
              (Category.comp_id _)))))
        (((Category.assoc _ _ _).trans (congrArg (biprod.snd ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (F₂.map γ ≫ ·) (((actionPullback G X γ).map_comp _ _).symm.trans
              ((congrArg _ biprod.inr_fst).trans
                ((actionPullback G X γ).map_zero (F₂.obj a) (F₁.obj a))))).trans
              comp_zero)))).trans comp_zero)).trans (add_zero _))
  have hSnd : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b),
      m γ ≫ (actionPullback G X γ).map biprod.snd = biprod.snd ≫ F₂.map γ :=
    fun {a _} γ => (Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·)
        (((Category.assoc _ _ _).trans (congrArg (biprod.fst ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (F₁.map γ ≫ ·) (((actionPullback G X γ).map_comp _ _).symm.trans
              ((congrArg _ biprod.inl_snd).trans
                ((actionPullback G X γ).map_zero (F₁.obj a) (F₂.obj a))))).trans
              comp_zero)))).trans comp_zero)
        ((Category.assoc _ _ _).trans (congrArg (biprod.snd ≫ ·)
          ((Category.assoc _ _ _).trans
            ((congrArg (F₂.map γ ≫ ·) (((actionPullback G X γ).map_comp _ _).symm.trans
              ((congrArg _ biprod.inr_snd).trans ((actionPullback G X γ).map_id _)))).trans
              (Category.comp_id _)))))).trans (zero_add _))
  have hBipExt : ∀ {a b : ℕ} (γ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
      {Y : LevelSheaf G X b} {u v : Y ⟶ (actionPullback G X γ).obj (F₁.obj a ⊞ F₂.obj a)},
      u ≫ (actionPullback G X γ).map biprod.fst = v ≫ (actionPullback G X γ).map biprod.fst →
      u ≫ (actionPullback G X γ).map biprod.snd = v ≫ (actionPullback G X γ).map biprod.snd →
      u = v :=
    fun {a _} γ {_ u v} h₁ h₂ =>
      let pb := actionPullback G X γ
      have hId : pb.map (biprod.fst : F₁.obj a ⊞ F₂.obj a ⟶ F₁.obj a) ≫ pb.map biprod.inl +
          pb.map biprod.snd ≫ pb.map biprod.inr = 𝟙 (pb.obj (F₁.obj a ⊞ F₂.obj a)) :=
        (congrArg₂ (· + ·) (pb.map_comp _ _).symm (pb.map_comp _ _).symm).trans
          (pb.map_add.symm.trans ((congrArg pb.map biprod.total).trans (pb.map_id _)))
      (Category.comp_id u).symm.trans
        ((congrArg (u ≫ ·) hId.symm).trans
          ((Preadditive.comp_add _ _ _ _ _ _).trans
            ((congrArg₂ (· + ·)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _)))
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _)))).trans
              ((Preadditive.comp_add _ _ _ _ _ _).symm.trans
                ((congrArg (v ≫ ·) hId).trans (Category.comp_id v))))))
  let B : RevSimplicialSheaf G X :=
    { obj := fun n => F₁.obj n ⊞ F₂.obj n
      map := fun γ => m γ
      map_id := fun n => hBipExt (𝟙 (SimplexCategory.mk n))
        ((hFst _).trans ((congrArg (biprod.fst ≫ ·) (F₁.map_id n)).trans
          ((actionPullbackId G X n).inv.naturality biprod.fst)))
        ((hSnd _).trans ((congrArg (biprod.snd ≫ ·) (F₂.map_id n)).trans
          ((actionPullbackId G X n).inv.naturality biprod.snd)))
      map_comp := fun {n₁ n₂ n₃} α β =>
        have step : ∀ (S : RevSimplicialSheaf G X)
            (p₁ : F₁.obj n₁ ⊞ F₂.obj n₁ ⟶ S.obj n₁)
            (p₂ : F₁.obj n₂ ⊞ F₂.obj n₂ ⟶ S.obj n₂)
            (p₃ : F₁.obj n₃ ⊞ F₂.obj n₃ ⟶ S.obj n₃),
            m α ≫ (actionPullback G X α).map p₁ = p₂ ≫ S.map α →
            m β ≫ (actionPullback G X β).map p₂ = p₃ ≫ S.map β →
            m (α ≫ β) ≫ (actionPullback G X (α ≫ β)).map p₁ = p₃ ≫ S.map (α ≫ β) →
            m (α ≫ β) ≫ (actionPullback G X (α ≫ β)).map p₁ =
              (m β ≫ (actionPullback G X β).map (m α) ≫
                (actionPullbackComp G X α β).inv.app (F₁.obj n₁ ⊞ F₂.obj n₁)) ≫
                (actionPullback G X (α ≫ β)).map p₁ :=
          fun S p₁ _ p₃ eα eβ eαβ =>
            let c := actionPullbackComp G X α β
            let l := m β ≫ (actionPullback G X β).map (m α)
            have hN : (actionPullback G X α ⋙ actionPullback G X β).map p₁ ≫
                c.inv.app (S.obj n₁) =
                c.inv.app _ ≫ (actionPullback G X (α ≫ β)).map p₁ := c.inv.naturality p₁
            have hM : l ≫ (actionPullback G X β).map ((actionPullback G X α).map p₁) =
                p₃ ≫ S.map β ≫ (actionPullback G X β).map (S.map α) :=
              (Category.assoc (m β) _ _).trans
                ((congrArg (m β ≫ ·) (((actionPullback G X β).map_comp _ _).symm.trans
                  ((congrArg (actionPullback G X β).map eα).trans
                    ((actionPullback G X β).map_comp _ _)))).trans
                  ((Category.assoc (m β) _ _).symm.trans
                    ((congrArg (· ≫ _) eβ).trans (Category.assoc p₃ _ _))))
            eαβ.trans ((congrArg (p₃ ≫ ·) (S.map_comp α β)).trans
              ((congrArg (p₃ ≫ ·) (Category.assoc (S.map β) _ _).symm).trans
                ((Category.assoc p₃ _ (c.inv.app (S.obj n₁))).symm.trans
                  ((congrArg (· ≫ c.inv.app (S.obj n₁)) hM.symm).trans
                    ((Category.assoc l _ (c.inv.app (S.obj n₁))).trans
                      ((congrArg (l ≫ ·) hN).trans
                        ((Category.assoc l _ _).symm.trans
                          (congrArg (· ≫ _) (Category.assoc (m β) _ _)))))))))
        hBipExt (α ≫ β)
          (step F₁ biprod.fst biprod.fst biprod.fst (hFst α) (hFst β) (hFst (α ≫ β)))
          (step F₂ biprod.snd biprod.snd biprod.snd (hSnd α) (hSnd β) (hSnd (α ≫ β))) }
  { bicone :=
      { pt := B
        fst := { app := fun _ => biprod.fst, naturality := fun γ => (hFst γ).symm }
        snd := { app := fun _ => biprod.snd, naturality := fun γ => (hSnd γ).symm }
        inl :=
          { app := fun _ => biprod.inl
            naturality := fun _ =>
              (Preadditive.comp_add _ _ _ _ _ _).trans
                ((congrArg₂ (· + ·)
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) biprod.inl_fst).trans (Category.id_comp _)))
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) biprod.inl_snd).trans zero_comp))).trans (add_zero _)) }
        inr :=
          { app := fun _ => biprod.inr
            naturality := fun _ =>
              (Preadditive.comp_add _ _ _ _ _ _).trans
                ((congrArg₂ (· + ·)
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) biprod.inr_fst).trans zero_comp))
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ _) biprod.inr_snd).trans (Category.id_comp _)))).trans
                  (zero_add _)) }
        inl_fst := hExt fun _ => biprod.inl_fst
        inl_snd := hExt fun _ => biprod.inl_snd
        inr_fst := hExt fun _ => biprod.inr_fst
        inr_snd := hExt fun _ => biprod.inr_snd }
    isBilimit := isBinaryBilimitOfTotal _ (hExt fun _ => biprod.total) }

noncomputable instance instHasBinaryBiproducts : HasBinaryBiproducts (RevSimplicialSheaf G X) :=
  ⟨fun F₁ F₂ => ⟨⟨biprodData F₁ F₂⟩⟩⟩

/-- Explicit kernel cone in `RevSimplicialSheaf G X`. -/
noncomputable def kernelLimitCone {F₁ F₂ : RevSimplicialSheaf G X} (f : F₁ ⟶ F₂) :
    LimitCone (parallelPair f 0) :=
  have hExt : ∀ {A B : RevSimplicialSheaf G X} {u v : A ⟶ B}, (∀ n, u.app n = v.app n) → u = v :=
    fun {_ _ u v} h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have hCond : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      (kernel.ι (f.app m) ≫ F₁.map α) ≫ (actionPullback G X α).map (f.app n) = 0 :=
    fun {_ m} α => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (f.naturality α).symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ F₂.map α) (kernel.condition (f.app m))).trans zero_comp)))
  let km : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      kernel (f.app m) ⟶ (actionPullback G X α).obj (kernel (f.app n)) :=
    fun {n m} α => kernel.lift _ (kernel.ι (f.app m) ≫ F₁.map α) (hCond α) ≫
      (PreservesKernel.iso (actionPullback G X α) (f.app n)).inv
  have hNat : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      km α ≫ (actionPullback G X α).map (kernel.ι (f.app n)) = kernel.ι (f.app m) ≫ F₁.map α :=
    fun {n _} α => (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (PreservesKernel.iso_inv_ι (actionPullback G X α) (f.app n))).trans
        (kernel.lift_ι _ _ _))
  have hMono : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      Mono ((actionPullback G X α).map (kernel.ι (f.app n))) :=
    fun {n _} α => Functor.map_mono (actionPullback G X α) (kernel.ι (f.app n))
  let K : RevSimplicialSheaf G X :=
    { obj := fun n => kernel (f.app n)
      map := fun α => km α
      map_id := fun n =>
        haveI := hMono (𝟙 (SimplexCategory.mk n))
        (cancel_mono _).mp
          ((hNat (𝟙 (SimplexCategory.mk n))).trans
            ((congrArg (kernel.ι (f.app n) ≫ ·) (F₁.map_id n)).trans
              ((actionPullbackId G X n).inv.naturality (kernel.ι (f.app n)))))
      map_comp := fun {n _ k} α β =>
        haveI := hMono (α ≫ β)
        (cancel_mono _).mp
          (let c := actionPullbackComp G X α β
           let ιn := kernel.ι (f.app n)
           let ιk := kernel.ι (f.app k)
           let l := km β ≫ (actionPullback G X β).map (km α)
           have hN : (actionPullback G X α ⋙ actionPullback G X β).map ιn ≫
               c.inv.app (F₁.obj n) =
               c.inv.app (kernel (f.app n)) ≫ (actionPullback G X (α ≫ β)).map ιn :=
             c.inv.naturality ιn
           have hM : l ≫ (actionPullback G X β).map ((actionPullback G X α).map ιn) =
               ιk ≫ F₁.map β ≫ (actionPullback G X β).map (F₁.map α) :=
             (Category.assoc (km β) _ _).trans
               ((congrArg (km β ≫ ·) (((actionPullback G X β).map_comp _ _).symm.trans
                 ((congrArg (actionPullback G X β).map (hNat α)).trans
                   ((actionPullback G X β).map_comp _ _)))).trans
                 ((Category.assoc (km β) _ _).symm.trans
                   ((congrArg (· ≫ _) (hNat β)).trans (Category.assoc ιk _ _))))
           (hNat (α ≫ β)).trans ((congrArg (ιk ≫ ·) (F₁.map_comp α β)).trans
             ((congrArg (ιk ≫ ·) (Category.assoc (F₁.map β) _ _).symm).trans
               ((Category.assoc ιk _ (c.inv.app (F₁.obj n))).symm.trans
                 ((congrArg (· ≫ c.inv.app (F₁.obj n)) hM.symm).trans
                   ((Category.assoc l _ (c.inv.app (F₁.obj n))).trans
                     ((congrArg (l ≫ ·) hN).trans
                       ((Category.assoc l _ _).symm.trans
                         (congrArg (· ≫ _) (Category.assoc (km β) _ _)))))))))) }
  let fk : KernelFork f := KernelFork.ofι (Z := K)
    { app := fun n => kernel.ι (f.app n), naturality := fun α => (hNat α).symm }
    (hExt fun n => (kernel.condition (f.app n) : kernel.ι (f.app n) ≫ f.app n = 0))
  { cone := fk
    isLimit := Fork.IsLimit.mk fk
      (fun s =>
        have hs : ∀ n, s.ι.app n ≫ f.app n = 0 :=
          fun n => (congrArg (fun g : s.pt ⟶ F₂ => g.app n) s.condition).trans
            (comp_zero (f := s.ι.app n))
        { app := fun n => kernel.lift (f.app n) (s.ι.app n) (hs n)
          naturality := fun {n m} α =>
            haveI := hMono α
            (cancel_mono _).mp
              ((Category.assoc _ _ _).trans
                ((congrArg (_ ≫ ·) (hNat α)).trans
                  ((Category.assoc _ _ _).symm.trans
                    ((congrArg (· ≫ F₁.map α)
                      (kernel.lift_ι (f.app m) (s.ι.app m) (hs m))).trans
                      ((s.ι.naturality α).trans
                        ((congrArg (s.pt.map α ≫ ·)
                          ((congrArg ((actionPullback G X α).map)
                            (kernel.lift_ι (f.app n) (s.ι.app n) (hs n)).symm).trans
                            ((actionPullback G X α).map_comp _ _))).trans
                          (Category.assoc _ _ _).symm)))))) })
      (fun s => hExt fun n => kernel.lift_ι (f.app n) (s.ι.app n) _)
      (fun s _ hm => hExt fun n => equalizer.hom_ext
        ((congrArg (fun g : s.pt ⟶ F₁ => g.app n) hm).trans
          (kernel.lift_ι (f.app n) (s.ι.app n) _).symm)) }

/-- Explicit cokernel cocone in `RevSimplicialSheaf G X`. -/
noncomputable def cokernelColimitCocone {F₁ F₂ : RevSimplicialSheaf G X} (f : F₁ ⟶ F₂) :
    ColimitCocone (parallelPair f 0) :=
  have hExt : ∀ {A B : RevSimplicialSheaf G X} {u v : A ⟶ B}, (∀ n, u.app n = v.app n) → u = v :=
    fun {_ _ u v} h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have hCond : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      f.app m ≫ (F₂.map α ≫ (actionPullback G X α).map (cokernel.π (f.app n))) = 0 :=
    fun {n _} α => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (f.naturality α)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (F₁.map α ≫ ·)
            (((actionPullback G X α).map_comp _ _).symm.trans
              ((congrArg ((actionPullback G X α).map) (cokernel.condition (f.app n))).trans
                ((actionPullback G X α).map_zero (F₁.obj n) (cokernel (f.app n)))))).trans
            comp_zero)))
  let cm : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      cokernel (f.app m) ⟶ (actionPullback G X α).obj (cokernel (f.app n)) :=
    fun {_ m} α => cokernel.desc (f.app m) _ (hCond α)
  have hNat : ∀ {n m : ℕ} (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m),
      cokernel.π (f.app m) ≫ cm α =
        F₂.map α ≫ (actionPullback G X α).map (cokernel.π (f.app n)) :=
    fun {_ m} α => cokernel.π_desc (f.app m) _ (hCond α)
  let Q : RevSimplicialSheaf G X :=
    { obj := fun n => cokernel (f.app n)
      map := fun α => cm α
      map_id := fun n => coequalizer.hom_ext
        ((hNat (𝟙 (SimplexCategory.mk n))).trans
          ((congrArg (· ≫ _) (F₂.map_id n)).trans
            ((actionPullbackId G X n).inv.naturality (cokernel.π (f.app n))).symm))
      map_comp := fun {n _ k} α β => coequalizer.hom_ext
        (let c := actionPullbackComp G X α β
         let πn := cokernel.π (f.app n)
         let πk := cokernel.π (f.app k)
         let l := F₂.map β ≫ (actionPullback G X β).map (F₂.map α)
         have hN : (actionPullback G X α ⋙ actionPullback G X β).map πn ≫
             c.inv.app (cokernel (f.app n)) =
             c.inv.app (F₂.obj n) ≫ (actionPullback G X (α ≫ β)).map πn := c.inv.naturality πn
         have hM : πk ≫ cm β ≫ (actionPullback G X β).map (cm α) =
             l ≫ (actionPullback G X β).map ((actionPullback G X α).map πn) :=
           (Category.assoc πk (cm β) _).symm.trans
             ((congrArg (· ≫ _) (hNat β)).trans
               ((Category.assoc (F₂.map β) _ _).trans
                 ((congrArg (F₂.map β ≫ ·) (((actionPullback G X β).map_comp _ _).symm.trans
                   ((congrArg (actionPullback G X β).map (hNat α)).trans
                     ((actionPullback G X β).map_comp _ _)))).trans
                   (Category.assoc (F₂.map β) _ _).symm)))
         (hNat (α ≫ β)).trans ((congrArg (· ≫ _) (F₂.map_comp α β)).trans
           ((Category.assoc (F₂.map β) _ _).trans
             ((congrArg (F₂.map β ≫ ·) (Category.assoc _ (c.inv.app (F₂.obj n)) _)).trans
               ((Category.assoc (F₂.map β) _ _).symm.trans
                 ((congrArg (l ≫ ·) hN.symm).trans
                   ((Category.assoc l _ _).symm.trans
                     ((congrArg (· ≫ c.inv.app (cokernel (f.app n))) hM.symm).trans
                       ((Category.assoc πk _ _).trans
                         (congrArg (πk ≫ ·) (Category.assoc (cm β) _ _))))))))))) }
  let cf : CokernelCofork f := CokernelCofork.ofπ (Z := Q)
    { app := fun n => cokernel.π (f.app n), naturality := fun α => hNat α }
    (hExt fun n => (cokernel.condition (f.app n) : f.app n ≫ cokernel.π (f.app n) = 0))
  { cocone := cf
    isColimit := Cofork.IsColimit.mk cf
      (fun s =>
        have hs : ∀ n, f.app n ≫ s.π.app n = 0 :=
          fun n => (congrArg (fun g : F₁ ⟶ s.pt => g.app n) s.condition).trans
            (zero_comp (f := s.π.app n))
        { app := fun n => cokernel.desc (f.app n) (s.π.app n) (hs n)
          naturality := fun {n m} α => coequalizer.hom_ext
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ s.pt.map α)
                (cokernel.π_desc (f.app m) (s.π.app m) (hs m))).trans
                ((s.π.naturality α).trans
                  ((congrArg (F₂.map α ≫ ·)
                    ((congrArg ((actionPullback G X α).map)
                      (cokernel.π_desc (f.app n) (s.π.app n) (hs n)).symm).trans
                      ((actionPullback G X α).map_comp _ _))).trans
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ _) (hNat α).symm).trans
                        (Category.assoc _ _ _))))))) })
      (fun s => hExt fun n => cokernel.π_desc (f.app n) (s.π.app n) _)
      (fun s _ hm => hExt fun n => coequalizer.hom_ext
        ((congrArg (fun g : F₂ ⟶ s.pt => g.app n) hm).trans
          (cokernel.π_desc (f.app n) (s.π.app n) _).symm)) }

noncomputable instance instAbelian : Abelian (RevSimplicialSheaf G X) :=
  have hExt : ∀ {A B : RevSimplicialSheaf G X} {u v : A ⟶ B}, (∀ n, u.app n = v.app n) → u = v :=
    fun {_ _ u v} h => match u, v, funext h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  letI : HasKernels (RevSimplicialSheaf G X) := ⟨fun f => ⟨⟨kernelLimitCone f⟩⟩⟩
  letI : HasCokernels (RevSimplicialSheaf G X) := ⟨fun f => ⟨⟨cokernelColimitCocone f⟩⟩⟩
  letI : HasFiniteProducts (RevSimplicialSheaf G X) := hasFiniteProducts_of_has_binary_and_terminal
  letI : IsNormalMonoCategory (RevSimplicialSheaf G X) :=
    ⟨fun {F₁ F₂} f _ =>
      let kf := (kernelLimitCone f).cone
      let cf := (cokernelColimitCocone f).cocone
      have hMono : ∀ n, Mono (f.app n) := fun n =>
        Preadditive.mono_of_kernel_zero
          ((rfl : kernel.ι (f.app n) = (Fork.ι kf).app n).trans
            (congrArg (fun g : kf.pt ⟶ F₁ => g.app n)
              ((cancel_mono f).mp ((KernelFork.condition kf).trans zero_comp.symm))))
      let nm : ∀ n, NormalMono (f.app n) := fun n =>
        haveI := hMono n; normalMonoOfMono (f.app n)
      ⟨{ Z := cf.pt
         g := Cofork.π cf
         w := CokernelCofork.condition cf
         isLimit := Fork.IsLimit.mk _
           (fun s =>
             let liftN : ∀ n, { l : s.pt.obj n ⟶ F₁.obj n // l ≫ f.app n = s.ι.app n } :=
               fun n =>
                 have hw : s.ι.app n ≫ cokernel.π (f.app n) = 0 :=
                   (rfl : s.ι.app n ≫ cokernel.π (f.app n) =
                     s.ι.app n ≫ (Cofork.π cf).app n).trans
                     ((congrArg (fun g : s.pt ⟶ cf.pt => g.app n) s.condition).trans
                       (comp_zero (f := s.ι.app n)))
                 letI := nm n
                 NormalMono.lift' (f.app n) (s.ι.app n)
                   ((congrArg (s.ι.app n ≫ ·)
                     (cokernel.π_desc (f.app n) (nm n).g (nm n).w).symm).trans
                     ((Category.assoc _ _ _).symm.trans
                       ((congrArg (· ≫ _) hw).trans zero_comp)))
             { app := fun n => (liftN n).1
               naturality := fun {n m} α =>
                 haveI := hMono n
                 haveI : Mono ((actionPullback G X α).map (f.app n)) :=
                   Functor.map_mono (actionPullback G X α) (f.app n)
                 (cancel_mono ((actionPullback G X α).map (f.app n))).mp
                   ((Category.assoc _ _ _).trans
                     ((congrArg (_ ≫ ·) (f.naturality α).symm).trans
                       ((Category.assoc _ _ _).symm.trans
                         ((congrArg (· ≫ F₂.map α) (liftN m).2).trans
                           ((s.ι.naturality α).trans
                             ((congrArg (s.pt.map α ≫ ·)
                               ((congrArg ((actionPullback G X α).map) (liftN n).2.symm).trans
                                 ((actionPullback G X α).map_comp _ _))).trans
                               (Category.assoc _ _ _).symm)))))) })
           (fun s => hExt fun n =>
             have hw : s.ι.app n ≫ cokernel.π (f.app n) = 0 :=
               (rfl : s.ι.app n ≫ cokernel.π (f.app n) =
                 s.ι.app n ≫ (Cofork.π cf).app n).trans
                 ((congrArg (fun g : s.pt ⟶ cf.pt => g.app n) s.condition).trans
                   (comp_zero (f := s.ι.app n)))
             letI := nm n
             (NormalMono.lift' (f.app n) (s.ι.app n)
               ((congrArg (s.ι.app n ≫ ·)
                 (cokernel.π_desc (f.app n) (nm n).g (nm n).w).symm).trans
                 ((Category.assoc _ _ _).symm.trans
                   ((congrArg (· ≫ _) hw).trans zero_comp)))).2)
           (fun s _ hm => hExt fun n =>
             haveI := hMono n
             have hw : s.ι.app n ≫ cokernel.π (f.app n) = 0 :=
               (rfl : s.ι.app n ≫ cokernel.π (f.app n) =
                 s.ι.app n ≫ (Cofork.π cf).app n).trans
                 ((congrArg (fun g : s.pt ⟶ cf.pt => g.app n) s.condition).trans
                   (comp_zero (f := s.ι.app n)))
             letI := nm n
             (cancel_mono (f.app n)).mp
               ((congrArg (fun g : s.pt ⟶ F₂ => g.app n) hm).trans
                 (NormalMono.lift' (f.app n) (s.ι.app n)
                   ((congrArg (s.ι.app n ≫ ·)
                     (cokernel.π_desc (f.app n) (nm n).g (nm n).w).symm).trans
                     ((Category.assoc _ _ _).symm.trans
                       ((congrArg (· ≫ _) hw).trans zero_comp)))).2.symm)) }⟩⟩
  letI : IsNormalEpiCategory (RevSimplicialSheaf G X) :=
    ⟨fun {F₁ F₂} f _ =>
      let kf := (kernelLimitCone f).cone
      let cf := (cokernelColimitCocone f).cocone
      have hEpi : ∀ n, Epi (f.app n) := fun n =>
        Preadditive.epi_of_cokernel_zero
          ((rfl : cokernel.π (f.app n) = (Cofork.π cf).app n).trans
            (congrArg (fun g : F₂ ⟶ cf.pt => g.app n)
              ((cancel_epi f).mp ((CokernelCofork.condition cf).trans comp_zero.symm))))
      let ne : ∀ n, NormalEpi (f.app n) := fun n =>
        haveI := hEpi n; normalEpiOfEpi (f.app n)
      ⟨{ W := kf.pt
         g := Fork.ι kf
         w := KernelFork.condition kf
         isColimit := Cofork.IsColimit.mk _
           (fun s =>
             let descN : ∀ n, { d : F₂.obj n ⟶ s.pt.obj n // f.app n ≫ d = s.π.app n } :=
               fun n =>
                 have hw : kernel.ι (f.app n) ≫ s.π.app n = 0 :=
                   (rfl : kernel.ι (f.app n) ≫ s.π.app n =
                     (Fork.ι kf).app n ≫ s.π.app n).trans
                     ((congrArg (fun g : kf.pt ⟶ s.pt => g.app n) s.condition).trans
                       (zero_comp (f := s.π.app n)))
                 letI := ne n
                 NormalEpi.desc' (f.app n) (s.π.app n)
                   ((congrArg (· ≫ s.π.app n)
                     (kernel.lift_ι (f.app n) (ne n).g (ne n).w).symm).trans
                     ((Category.assoc _ _ _).trans
                       ((congrArg (_ ≫ ·) hw).trans comp_zero)))
             { app := fun n => (descN n).1
               naturality := fun {n m} α =>
                 haveI := hEpi m
                 (cancel_epi (f.app m)).mp
                   ((Category.assoc _ _ _).symm.trans
                     ((congrArg (· ≫ s.pt.map α) (descN m).2).trans
                       ((s.π.naturality α).trans
                         ((congrArg (F₁.map α ≫ ·)
                           ((congrArg ((actionPullback G X α).map) (descN n).2.symm).trans
                             ((actionPullback G X α).map_comp _ _))).trans
                           ((Category.assoc _ _ _).symm.trans
                             ((congrArg (· ≫ _) (f.naturality α).symm).trans
                               (Category.assoc _ _ _))))))) })
           (fun s => hExt fun n =>
             have hw : kernel.ι (f.app n) ≫ s.π.app n = 0 :=
               (rfl : kernel.ι (f.app n) ≫ s.π.app n =
                 (Fork.ι kf).app n ≫ s.π.app n).trans
                 ((congrArg (fun g : kf.pt ⟶ s.pt => g.app n) s.condition).trans
                   (zero_comp (f := s.π.app n)))
             letI := ne n
             (NormalEpi.desc' (f.app n) (s.π.app n)
               ((congrArg (· ≫ s.π.app n)
                 (kernel.lift_ι (f.app n) (ne n).g (ne n).w).symm).trans
                 ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hw).trans comp_zero)))).2)
           (fun s _ hm => hExt fun n =>
             haveI := hEpi n
             have hw : kernel.ι (f.app n) ≫ s.π.app n = 0 :=
               (rfl : kernel.ι (f.app n) ≫ s.π.app n =
                 (Fork.ι kf).app n ≫ s.π.app n).trans
                 ((congrArg (fun g : kf.pt ⟶ s.pt => g.app n) s.condition).trans
                   (zero_comp (f := s.π.app n)))
             letI := ne n
             (cancel_epi (f.app n)).mp
               ((congrArg (fun g : F₁ ⟶ s.pt => g.app n) hm).trans
                 (NormalEpi.desc' (f.app n) (s.π.app n)
                   ((congrArg (· ≫ s.π.app n)
                     (kernel.lift_ι (f.app n) (ne n).g (ne n).w).symm).trans
                     ((Category.assoc _ _ _).trans
                       ((congrArg (_ ≫ ·) hw).trans comp_zero)))).2.symm)) }⟩⟩
  Abelian.mk

noncomputable instance instHasDerivedCategory :
    HasDerivedCategory.{u + 1} (RevSimplicialSheaf G X) :=
  HasDerivedCategory.standard (RevSimplicialSheaf G X)

/-- A reversed-arrow simplicial sheaf is Cartesian if all structural maps `θ_h` are isomorphisms. -/
def IsCartesian (F : RevSimplicialSheaf G X) : Prop :=
  ∀ ⦃n m : ℕ⦄ (α : SimplexCategory.mk n ⟶ SimplexCategory.mk m), IsIso (F.map α)

end RevSimplicialSheaf

section EquivariantDerivedCategories

variable (G X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Objects of `D^b(Sh([G \ X]_•))` whose cohomology sheaves in all degrees are Cartesian. -/
def isEquivariant : ObjectProperty (DerivedCategory.Bounded (SimplicialSheaf G X)) :=
  fun K => ∀ i : ℤ,
    SimplicialSheaf.IsCartesian
      ((DerivedCategory.homologyFunctor (SimplicialSheaf G X) i).obj K.obj)

/-- Objects of `D^b(Sh_rev([G \ X]_•))` whose cohomology sheaves in all degrees are Cartesian. -/
def isRevEquivariant : ObjectProperty (DerivedCategory.Bounded (RevSimplicialSheaf G X)) :=
  fun K => ∀ i : ℤ,
    RevSimplicialSheaf.IsCartesian
      ((DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) i).obj K.obj)

instance instIsStableUnderShiftEquivariant : (isEquivariant G X).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := fun K hK i n m α =>
        let e : (DerivedCategory.homologyFunctor (SimplicialSheaf G X) i).obj (K⟦a⟧).obj ≅
            (DerivedCategory.homologyFunctor (SimplicialSheaf G X) (i + a)).obj K.obj :=
          (DerivedCategory.homologyFunctor (SimplicialSheaf G X) i).mapIso
              ((DerivedCategory.Bounded.ι.commShiftIso a).app K) ≪≫
            ((DerivedCategory.homologyFunctor (SimplicialSheaf G X) 0).shiftIso a i (i + a)
              (add_comm a i)).app K.obj
        haveI : IsIso (((DerivedCategory.homologyFunctor (SimplicialSheaf G X) (i + a)).obj
            K.obj).map α) := hK (i + a) α
        haveI : IsIso (e.hom.app n) := ⟨⟨e.inv.app n,
          congrArg (fun g => g.app n) e.hom_inv_id, congrArg (fun g => g.app n) e.inv_hom_id⟩⟩
        haveI : IsIso (e.inv.app m) := ⟨⟨e.hom.app m,
          congrArg (fun g => g.app m) e.inv_hom_id, congrArg (fun g => g.app m) e.hom_inv_id⟩⟩
        have hEq : ((DerivedCategory.homologyFunctor (SimplicialSheaf G X) i).obj
            (K⟦a⟧).obj).map α =
            (actionPullback G X α).map (e.hom.app n) ≫
              ((DerivedCategory.homologyFunctor (SimplicialSheaf G X) (i + a)).obj K.obj).map α ≫
              e.inv.app m :=
          (Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·) (congrArg (fun g => g.app m) e.hom_inv_id).symm).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ e.inv.app m) (e.hom.naturality α).symm).trans
                  (Category.assoc _ _ _))))
        hEq ▸ IsIso.comp_isIso }

instance instIsStableUnderShiftRevEquivariant : (isRevEquivariant G X).IsStableUnderShift ℤ where
  isStableUnderShiftBy a :=
    { le_shift := fun K hK i n m α =>
        let e : (DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) i).obj (K⟦a⟧).obj ≅
            (DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) (i + a)).obj K.obj :=
          (DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) i).mapIso
              ((DerivedCategory.Bounded.ι.commShiftIso a).app K) ≪≫
            ((DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) 0).shiftIso a i (i + a)
              (add_comm a i)).app K.obj
        haveI : IsIso (((DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) (i + a)).obj
            K.obj).map α) := hK (i + a) α
        haveI : IsIso (e.hom.app m) := ⟨⟨e.inv.app m,
          congrArg (fun g => g.app m) e.hom_inv_id, congrArg (fun g => g.app m) e.inv_hom_id⟩⟩
        haveI : IsIso (e.inv.app n) := ⟨⟨e.hom.app n,
          congrArg (fun g => g.app n) e.inv_hom_id, congrArg (fun g => g.app n) e.hom_inv_id⟩⟩
        have hEq : ((DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) i).obj
            (K⟦a⟧).obj).map α =
            e.hom.app m ≫
              ((DerivedCategory.homologyFunctor (RevSimplicialSheaf G X) (i + a)).obj K.obj).map α ≫
              (actionPullback G X α).map (e.inv.app n) :=
          (Category.comp_id _).symm.trans
            ((congrArg (_ ≫ ·)
              (((actionPullback G X α).map_id _).symm.trans
                ((congrArg ((actionPullback G X α).map)
                  (congrArg (fun g => g.app n) e.hom_inv_id).symm).trans
                  ((actionPullback G X α).map_comp _ _)))).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ (actionPullback G X α).map (e.inv.app n))
                  (e.hom.naturality α).symm).trans
                  (Category.assoc _ _ _))))
        hEq ▸ IsIso.comp_isIso }

end EquivariantDerivedCategories

/-- The standard equivariant derived category `D^b_G(X)`, defined as the full subcategory of
`D^b(Sh([G \ X]_•))` consisting of objects with Cartesian cohomology sheaves. -/
abbrev EquivDerivedCategory (G X : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    Type (u + 1) :=
  (isEquivariant G X).FullSubcategory

/-- The reversed-arrow equivariant derived category `D^b_{G, rev}(X)`, defined as the full
subcategory of `D^b(Sh_rev([G \ X]_•))` consisting of objects with Cartesian cohomology
sheaves. -/
abbrev RevEquivDerivedCategory (G X : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] :
    Type (u + 1) :=
  (isRevEquivariant G X).FullSubcategory

/-- For every topological group `G` acting continuously from the left on a topological space `X`,
the standard equivariant derived category `D^b_G(X)` and the reversed-arrow equivariant derived
category `D^b_{G, rev}(X)` are equivalent as triangulated categories. -/
theorem main :
    ∀ (G X : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X],
      ∃ (E : EquivDerivedCategory G X ≌ RevEquivDerivedCategory G X)
        (_ : E.functor.CommShift ℤ),
        ∀ (T : Triangle (EquivDerivedCategory G X)),
          (isEquivariant G X).ι.mapTriangle.obj T ∈
            distTriang (DerivedCategory.Bounded (SimplicialSheaf G X)) ↔
          (isRevEquivariant G X).ι.mapTriangle.obj (E.functor.mapTriangle.obj T) ∈
            distTriang (DerivedCategory.Bounded (RevSimplicialSheaf G X)) := by
  sorry

end OMA.S_mo_321281
