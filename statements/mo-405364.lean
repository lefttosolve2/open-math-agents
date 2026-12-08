import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sets.Opens

namespace OMA.S_mo_405364

/-- Equivalence relation on `Bool × Circle` identifying `(false, 1)` and `(true, 1)` to form the
wedge of two circles `S¹ ∨ S¹`. -/
def WedgeRel (p q : Bool × Circle) : Prop :=
  p = q ∨ (p.2 = 1 ∧ q.2 = 1)

/-- The wedge of two circles `X = S¹ ∨ S¹`, equipped with the quotient topology. -/
abbrev WedgeOfCircles : Type :=
  Quot WedgeRel

/-- The wedge basepoint `* ∈ S¹ ∨ S¹`. -/
noncomputable def wedgePt : WedgeOfCircles :=
  Quot.mk WedgeRel (false, 1)

/-- Inclusion of the first circle into `S¹ ∨ S¹`. -/
def wedgeInl (z : Circle) : WedgeOfCircles :=
  Quot.mk WedgeRel (false, z)

/-- Inclusion of the second circle into `S¹ ∨ S¹`. -/
def wedgeInr (z : Circle) : WedgeOfCircles :=
  Quot.mk WedgeRel (true, z)

/-- First open-interval stratum `I₁ ⊂ S¹ ∨ S¹`. -/
def stratumI1 : Set WedgeOfCircles :=
  wedgeInl '' { z : Circle | z ≠ 1 }

/-- Second open-interval stratum `I₂ ⊂ S¹ ∨ S¹`. -/
def stratumI2 : Set WedgeOfCircles :=
  wedgeInr '' { z : Circle | z ≠ 1 }

/-- Point stratum `{*} ⊂ S¹ ∨ S¹`. -/
def stratumPt : Set WedgeOfCircles :=
  {wedgePt}

/-- The natural stratification `S = {I₁, I₂, {*}}` of `X = S¹ ∨ S¹`. -/
def wedgeStratification : Set (Set WedgeOfCircles) :=
  {stratumI1, stratumI2, stratumPt}

/-- First circle `I₁ ∪ {*} ⊂ S¹ ∨ S¹`. -/
def circle1 : Set WedgeOfCircles :=
  stratumI1 ∪ stratumPt

/-- Second circle `{*} ∪ I₂ ⊂ S¹ ∨ S¹`. -/
def circle2 : Set WedgeOfCircles :=
  stratumPt ∪ stratumI2

/-- A sheaf of `ℂ`-vector spaces on a topological space `Y`. -/
structure ComplexSheaf (Y : Type) [TopologicalSpace Y] where
  obj : TopologicalSpace.Opens Y → Type
  [addCommGroup : ∀ U, AddCommGroup (obj U)]
  [module : ∀ U, Module ℂ (obj U)]
  res : ∀ {U V : TopologicalSpace.Opens Y}, V ≤ U → obj U →ₗ[ℂ] obj V
  res_id : ∀ (U : TopologicalSpace.Opens Y) (s : obj U), res (le_refl U) s = s
  res_comp : ∀ {U V W : TopologicalSpace.Opens Y} (hWV : W ≤ V) (hVU : V ≤ U) (s : obj U),
    res hWV (res hVU s) = res (hWV.trans hVU) s
  isSheaf : ∀ (U : TopologicalSpace.Opens Y) (ι : Type) (V : ι → TopologicalSpace.Opens Y)
    (hcov : (⨆ i, V i) = U) (s : ∀ i, obj (V i)),
    (∀ i j, res inf_le_left (s i) = res inf_le_right (s j)) →
    ∃! t : obj U, ∀ i, res (hcov ▸ le_iSup V i) t = s i

instance instComplexSheafAddCommGroup {Y : Type} [TopologicalSpace Y]
    (F : ComplexSheaf Y) (U : TopologicalSpace.Opens Y) : AddCommGroup (F.obj U) :=
  F.addCommGroup U

instance instComplexSheafModule {Y : Type} [TopologicalSpace Y]
    (F : ComplexSheaf Y) (U : TopologicalSpace.Opens Y) : Module ℂ (F.obj U) :=
  F.module U

/-- A morphism of sheaves of `ℂ`-vector spaces on `Y`. -/
structure SheafHom {Y : Type} [TopologicalSpace Y] (F G : ComplexSheaf Y) where
  app : ∀ U : TopologicalSpace.Opens Y, F.obj U →ₗ[ℂ] G.obj U
  naturality : ∀ {U V : TopologicalSpace.Opens Y} (h : V ≤ U) (s : F.obj U),
    G.res h (app U s) = app V (F.res h s)

namespace SheafHom

section Ops

variable {Y : Type} [TopologicalSpace Y] {F G H : ComplexSheaf Y}

def id (F : ComplexSheaf Y) : SheafHom F F where
  app _ := LinearMap.id
  naturality _ _ := rfl

def comp (g : SheafHom G H) (f : SheafHom F G) : SheafHom F H where
  app U := (g.app U).comp (f.app U)
  naturality h s := (g.naturality h (f.app _ s)).trans (congrArg (g.app _) (f.naturality h s))

def zero : SheafHom F G where
  app _ := 0
  naturality _ _ := map_zero _

def add (f g : SheafHom F G) : SheafHom F G where
  app U := f.app U + g.app U
  naturality h s := (map_add (G.res h) _ _).trans
    (congrArg₂ (· + ·) (f.naturality h s) (g.naturality h s))

def neg (f : SheafHom F G) : SheafHom F G where
  app U := -f.app U
  naturality h s := (map_neg (G.res h) _).trans (congrArg Neg.neg (f.naturality h s))

def smul (c : ℂ) (f : SheafHom F G) : SheafHom F G where
  app U := c • f.app U
  naturality h s := (map_smul (G.res h) c _).trans (congrArg (c • ·) (f.naturality h s))

noncomputable instance : AddCommGroup (SheafHom F G) :=
  let eqOfApp : ∀ {f g : SheafHom F G}, (∀ U, f.app U = g.app U) → f = g
    | ⟨fa, fna⟩, ⟨_, gna⟩, h =>
      Eq.recOn (motive := fun c _ =>
        ∀ hc : (∀ {U V : TopologicalSpace.Opens Y} (hle : V ≤ U) (s : F.obj U),
          G.res hle (c U s) = c V (F.res hle s)),
        SheafHom.mk fa fna = SheafHom.mk c hc) (funext h) (fun _ => rfl) gna
  { zero := zero
    add := add
    neg := neg
    sub := fun f g => add f (neg g)
    nsmul := fun n f => smul (n : ℂ) f
    zsmul := fun n f => smul (n : ℂ) f
    add_assoc := fun f g k => eqOfApp fun U => add_assoc (f.app U) (g.app U) (k.app U)
    zero_add := fun f => eqOfApp fun U => zero_add (f.app U)
    add_zero := fun f => eqOfApp fun U => add_zero (f.app U)
    add_comm := fun f g => eqOfApp fun U => add_comm (f.app U) (g.app U)
    neg_add_cancel := fun f => eqOfApp fun U => neg_add_cancel (f.app U)
    sub_eq_add_neg := fun _ _ => rfl
    nsmul_zero := fun f =>
      eqOfApp fun U => (congrArg (· • f.app U) Nat.cast_zero).trans (zero_smul ℂ _)
    nsmul_succ := fun n f => eqOfApp fun U =>
      (congrArg (· • f.app U) (Nat.cast_succ n)).trans
        ((add_smul (n : ℂ) 1 (f.app U)).trans (congrArg (_ + ·) (one_smul ℂ _)))
    zsmul_zero' := fun f =>
      eqOfApp fun U => (congrArg (· • f.app U) Int.cast_zero).trans (zero_smul ℂ _)
    zsmul_succ' := fun n f => eqOfApp fun U =>
      (congrArg (· • f.app U) (Nat.cast_succ n)).trans
        ((add_smul (n : ℂ) 1 (f.app U)).trans (congrArg (_ + ·) (one_smul ℂ _)))
    zsmul_neg' := fun n f => eqOfApp fun U =>
      (congrArg (· • f.app U) (Int.cast_negSucc n)).trans
        (neg_smul ((n + 1 : ℕ) : ℂ) (f.app U)) }

instance : Module ℂ (SheafHom F G) :=
  let eqOfApp : ∀ {f g : SheafHom F G}, (∀ U, f.app U = g.app U) → f = g
    | ⟨fa, fna⟩, ⟨_, gna⟩, h =>
      Eq.recOn (motive := fun c _ =>
        ∀ hc : (∀ {U V : TopologicalSpace.Opens Y} (hle : V ≤ U) (s : F.obj U),
          G.res hle (c U s) = c V (F.res hle s)),
        SheafHom.mk fa fna = SheafHom.mk c hc) (funext h) (fun _ => rfl) gna
  { smul := smul
    one_smul := fun f => eqOfApp fun U => one_smul ℂ (f.app U)
    mul_smul := fun a b f => eqOfApp fun U => mul_smul a b (f.app U)
    smul_zero := fun a => eqOfApp fun _ => smul_zero a
    smul_add := fun a f g => eqOfApp fun U => smul_add a (f.app U) (g.app U)
    add_smul := fun a b f => eqOfApp fun U => add_smul a b (f.app U)
    zero_smul := fun f => eqOfApp fun U => zero_smul ℂ (f.app U) }

end Ops

end SheafHom

/-- Monomorphism of sheaves of `ℂ`-vector spaces. -/
def IsMono {Y : Type} [TopologicalSpace Y] {F G : ComplexSheaf Y} (f : SheafHom F G) : Prop :=
  ∀ U : TopologicalSpace.Opens Y, Function.Injective (f.app U)

/-- Categorical injectivity in the category of sheaves of `ℂ`-vector spaces on `Y`. -/
def IsInjective {Y : Type} [TopologicalSpace Y] (I : ComplexSheaf Y) : Prop :=
  ∀ (A B : ComplexSheaf Y) (i : SheafHom A B), IsMono i →
    ∀ f : SheafHom A I, ∃ g : SheafHom B I, f = g.comp i

/-- Zero sheaf of `ℂ`-vector spaces on `Y`. -/
def IsZeroSheaf {Y : Type} [TopologicalSpace Y] (F : ComplexSheaf Y) : Prop :=
  ∀ (U : TopologicalSpace.Opens Y) (s : F.obj U), s = 0

/-- Exactness of `A → B → C` on stalks in the abelian category of sheaves of `ℂ`-vector spaces. -/
def IsStalkExact {Y : Type} [TopologicalSpace Y] {A B C : ComplexSheaf Y}
    (f : SheafHom A B) (g : SheafHom B C) : Prop :=
  g.comp f = 0 ∧
    ∀ (x : Y) (U : TopologicalSpace.Opens Y), x ∈ U → ∀ b : B.obj U, g.app U b = 0 →
      ∃ (V : TopologicalSpace.Opens Y) (hV : V ≤ U), x ∈ V ∧
        ∃ a : A.obj V, f.app V a = B.res hV b

/-- A sheaf `F` on `Y` is constructible with respect to a stratification `S` if along every
stratum `T ∈ S`, the pullback `i_T^* F` is locally isomorphic to a constant sheaf of
finite-dimensional `ℂ`-vector spaces `ℂ^d`. -/
def IsConstructible {Y : Type} [TopologicalSpace Y] (S : Set (Set Y))
    (F : ComplexSheaf Y) : Prop :=
  ∀ T ∈ S, ∀ x : Y, x ∈ T →
    ∃ (W : TopologicalSpace.Opens Y) (d : ℕ)
      (φ : ∀ (U : TopologicalSpace.Opens Y), U ≤ W →
        F.obj U →ₗ[ℂ] (↥((U : Set Y) ∩ T) → (Fin d → ℂ))),
      x ∈ W ∧
      (∀ (U V : TopologicalSpace.Opens Y) (hU : U ≤ W) (hVU : V ≤ U) (s : F.obj U)
        (y : ↥((V : Set Y) ∩ T)),
        φ V (hVU.trans hU) (F.res hVU s) y = φ U hU s ⟨y.1, hVU y.2.1, y.2.2⟩) ∧
      (∀ (U : TopologicalSpace.Opens Y) (hU : U ≤ W) (s : F.obj U),
        IsLocallyConstant (φ U hU s)) ∧
      (∀ (y : Y) (_ : y ∈ W) (hyT : y ∈ T) (U : TopologicalSpace.Opens Y) (hU : U ≤ W)
        (hyU : y ∈ U) (s : F.obj U),
        φ U hU s ⟨y, hyU, hyT⟩ = 0 →
        ∃ (V : TopologicalSpace.Opens Y) (hV : V ≤ U), y ∈ V ∧ F.res hV s = 0) ∧
      (∀ (y : Y) (_ : y ∈ W) (hyT : y ∈ T) (v : Fin d → ℂ),
        ∃ (V : TopologicalSpace.Opens Y) (hV : V ≤ W) (hyV : y ∈ V) (s : F.obj V),
          φ V hV s ⟨y, hyV, hyT⟩ = v)

/-- `F` is the constant sheaf with stalk `ℂ` supported on the closed subspace `Z ⊆ Y`
(i.e. `F ≅ i_{Z*} ℂ_Z`). -/
def IsConstantSheafOn {Y : Type} [TopologicalSpace Y] (F : ComplexSheaf Y) (Z : Set Y) : Prop :=
  ∃ (φ : ∀ U : TopologicalSpace.Opens Y, F.obj U →ₗ[ℂ] (↥((U : Set Y) ∩ Z) → ℂ)),
    (∀ U : TopologicalSpace.Opens Y, Function.Injective (φ U)) ∧
    (∀ (U : TopologicalSpace.Opens Y) (f : ↥((U : Set Y) ∩ Z) → ℂ),
      IsLocallyConstant f ↔ ∃ s : F.obj U, φ U s = f) ∧
    (∀ {U V : TopologicalSpace.Opens Y} (h : V ≤ U) (s : F.obj U)
      (y : ↥((V : Set Y) ∩ Z)),
      φ V (F.res h s) y = φ U s ⟨y.1, h y.2.1, y.2.2⟩)

/-- A `ℤ`-graded cochain complex of sheaves of `ℂ`-vector spaces on `Y`. -/
structure SheafCochainComplex (Y : Type) [TopologicalSpace Y] where
  obj : ℤ → ComplexSheaf Y
  d : ∀ {m n : ℤ}, n = m + 1 → SheafHom (obj m) (obj n)
  d_sq : ∀ {m n k : ℤ} (h1 : n = m + 1) (h2 : k = n + 1), (d h2).comp (d h1) = 0

/-- The `n`-th cohomology sheaf of `C` is isomorphic to `H`. -/
def HasCohomologySheaf {Y : Type} [TopologicalSpace Y] (C : SheafCochainComplex Y) (n : ℤ)
    (H : ComplexSheaf Y) : Prop :=
  ∃ (q : ∀ U : TopologicalSpace.Opens Y,
      LinearMap.ker ((C.d (rfl : n + 1 = n + 1)).app U) →ₗ[ℂ] H.obj U),
    (∀ {U V : TopologicalSpace.Opens Y} (h : V ≤ U)
      (z : LinearMap.ker ((C.d (rfl : n + 1 = n + 1)).app U)),
      H.res h (q U z) = q V ⟨(C.obj n).res h z.1,
        LinearMap.mem_ker.mpr ((((C.d rfl).naturality h z.1).symm.trans
          (congrArg ((C.obj (n + 1)).res h) (LinearMap.mem_ker.mp z.2))).trans (map_zero _))⟩) ∧
    (∀ (U : TopologicalSpace.Opens Y) (w : (C.obj (n - 1)).obj U),
      q U ⟨(C.d (sub_add_cancel n 1).symm).app U w,
        LinearMap.mem_ker.mpr (congrFun (congrArg DFunLike.coe
          (congrArg (fun f => f.app U) (C.d_sq (sub_add_cancel n 1).symm rfl))) w)⟩ = 0) ∧
    (∀ (x : Y) (U : TopologicalSpace.Opens Y), x ∈ U →
      ∀ z : LinearMap.ker ((C.d (rfl : n + 1 = n + 1)).app U), q U z = 0 →
      ∃ (V : TopologicalSpace.Opens Y) (hV : V ≤ U), x ∈ V ∧
        ∃ w : (C.obj (n - 1)).obj V,
          (C.d (sub_add_cancel n 1).symm).app V w = (C.obj n).res hV z.1) ∧
    (∀ (x : Y) (U : TopologicalSpace.Opens Y), x ∈ U → ∀ s : H.obj U,
      ∃ (V : TopologicalSpace.Opens Y) (hV : V ≤ U), x ∈ V ∧
        ∃ z : LinearMap.ker ((C.d (rfl : n + 1 = n + 1)).app V), q V z = H.res hV s)

/-- Objects of the canonical injective dg enhancement `D_S(Y)`: bounded-below cochain complexes of
injective sheaves of `ℂ`-vector spaces with bounded `S`-constructible cohomology sheaves. -/
def IsConstructibleInjectiveComplex {Y : Type} [TopologicalSpace Y] (S : Set (Set Y))
    (C : SheafCochainComplex Y) : Prop :=
  (∃ N : ℤ, ∀ n : ℤ, n < N → IsZeroSheaf (C.obj n)) ∧
  (∀ n : ℤ, IsInjective (C.obj n)) ∧
  (∃ M : ℤ, ∀ n : ℤ, M < n →
    IsStalkExact (C.d (sub_add_cancel n 1).symm) (C.d (rfl : n + 1 = n + 1))) ∧
  (∀ n : ℤ, ∃ H : ComplexSheaf Y, IsConstructible S H ∧ HasCohomologySheaf C n H)

/-- A cochain complex `C` represents the sheaf `F` placed in degree `0` via a quasi-isomorphism
`α : F[0] → C`. -/
def RepresentsInDegreeZero {Y : Type} [TopologicalSpace Y] (F : ComplexSheaf Y)
    (C : SheafCochainComplex Y) : Prop :=
  (∀ n : ℤ, n ≠ 0 →
    IsStalkExact (C.d (sub_add_cancel n 1).symm) (C.d (rfl : n + 1 = n + 1))) ∧
  ∃ α : SheafHom F (C.obj 0),
    (C.d (rfl : (1 : ℤ) = 0 + 1)).comp α = 0 ∧
    (∀ (x : Y) (U : TopologicalSpace.Opens Y), x ∈ U → ∀ s : F.obj U,
      (∃ w : (C.obj (-1)).obj U,
        (C.d (rfl : (0 : ℤ) = -1 + 1)).app U w = α.app U s) →
      ∃ (V : TopologicalSpace.Opens Y) (hV : V ≤ U), x ∈ V ∧ F.res hV s = 0) ∧
    (∀ (x : Y) (U : TopologicalSpace.Opens Y), x ∈ U → ∀ z : (C.obj 0).obj U,
      (C.d (rfl : (1 : ℤ) = 0 + 1)).app U z = 0 →
      ∃ (V : TopologicalSpace.Opens Y) (hV : V ≤ U), x ∈ V ∧
        ∃ (s : F.obj V) (w : (C.obj (-1)).obj V),
          α.app V s + (C.d (rfl : (0 : ℤ) = -1 + 1)).app V w = (C.obj 0).res hV z)

/-- A `ℂ`-linear differential graded (dg) category in cohomological grading. -/
structure DGCategory where
  Obj : Type 1
  Hom : Obj → Obj → ℤ → Type
  [addCommGroup : ∀ X Y n, AddCommGroup (Hom X Y n)]
  [module : ∀ X Y n, Module ℂ (Hom X Y n)]
  d : ∀ {X Y : Obj} {m n : ℤ}, n = m + 1 → Hom X Y m →ₗ[ℂ] Hom X Y n
  d_sq : ∀ {X Y : Obj} {m n k : ℤ} (h1 : n = m + 1) (h2 : k = n + 1) (f : Hom X Y m),
    d h2 (d h1 f) = 0
  id : ∀ X : Obj, Hom X X 0
  d_id : ∀ X : Obj, d (zero_add (1 : ℤ)).symm (id X) = 0
  comp : ∀ {X Y Z : Obj} {p q r : ℤ}, r = p + q → Hom Y Z p →ₗ[ℂ] Hom X Y q →ₗ[ℂ] Hom X Z r
  id_comp : ∀ {X Y : Obj} {n : ℤ} (f : Hom X Y n), comp (zero_add n).symm (id Y) f = f
  comp_id : ∀ {X Y : Obj} {n : ℤ} (f : Hom X Y n), comp (add_zero n).symm f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} {p q r pq qr pqr : ℤ} (hpq : pq = p + q) (hqr : qr = q + r)
    (h1 : pqr = pq + r) (h2 : pqr = p + qr) (h : Hom Y Z p) (g : Hom X Y q) (f : Hom W X r),
    comp h1 (comp hpq h g) f = comp h2 h (comp hqr g f)
  d_comp : ∀ {X Y Z : Obj} {p q p1 q1 pq pq1 : ℤ} (hp : p1 = p + 1) (hq : q1 = q + 1)
    (hpq : pq = p + q) (hpq1 : pq1 = pq + 1) (hL : pq1 = p1 + q) (hR : pq1 = p + q1)
    (g : Hom Y Z p) (f : Hom X Y q),
    d hpq1 (comp hpq g f) = comp hL (d hp g) f + ((-1 : ℂ) ^ p) • comp hR g (d hq f)

instance instDGHomAddCommGroup (A : DGCategory) (X Y : A.Obj) (n : ℤ) :
    AddCommGroup (A.Hom X Y n) :=
  A.addCommGroup X Y n

instance instDGHomModule (A : DGCategory) (X Y : A.Obj) (n : ℤ) :
    Module ℂ (A.Hom X Y n) :=
  A.module X Y n

/-- A degree-`n` morphism in the dg Hom complex between two cochain complexes of sheaves. -/
abbrev SheafDGHom {Y : Type} [TopologicalSpace Y] (C D : SheafCochainComplex Y) (n : ℤ) : Type :=
  ∀ (k l : ℤ), PLift (l = k + n) → SheafHom (C.obj k) (D.obj l)

/-- Differential on the dg Hom complex `Hom•(C, D)`. -/
noncomputable def sheafDGDiff {Y : Type} [TopologicalSpace Y] {C D : SheafCochainComplex Y}
    {m n : ℤ} (hmn : n = m + 1) : SheafDGHom C D m →ₗ[ℂ] SheafDGHom C D n :=
  let eqOfApp : ∀ {F G : ComplexSheaf Y} {f g : SheafHom F G}, (∀ U, f.app U = g.app U) → f = g
    | F, G, ⟨fa, fna⟩, ⟨_, gna⟩, h =>
      Eq.recOn (motive := fun c _ =>
        ∀ hc : (∀ {U V : TopologicalSpace.Opens Y} (hle : V ≤ U) (s : F.obj U),
          G.res hle (c U s) = c V (F.res hle s)),
        SheafHom.mk fa fna = SheafHom.mk c hc) (funext h) (fun _ => rfl) gna
  { toFun := fun f k l hkl =>
      (D.d (hkl.down.trans ((congrArg (k + ·) hmn).trans (add_assoc k m 1).symm))).comp
          (f k (k + m) ⟨rfl⟩) -
        ((-1 : ℂ) ^ m) •
          ((f (k + 1) l ⟨hkl.down.trans ((congrArg (k + ·) hmn).trans
            ((add_assoc k m 1).symm.trans (add_right_comm k m 1)))⟩).comp
            (C.d rfl))
    map_add' := fun f g => funext fun k => funext fun l => funext fun hkl =>
      eqOfApp fun U =>
        LinearMap.ext fun s =>
          let dD := (D.d (hkl.down.trans ((congrArg (k + ·) hmn).trans
            (add_assoc k m 1).symm))).app U
          let hkl' : l = k + 1 + m := hkl.down.trans ((congrArg (k + ·) hmn).trans
            ((add_assoc k m 1).symm.trans (add_right_comm k m 1)))
          let dCs := (C.d (rfl : k + 1 = k + 1)).app U s
          let af := (f k (k + m) ⟨rfl⟩).app U s
          let ag := (g k (k + m) ⟨rfl⟩).app U s
          let bf := (f (k + 1) l ⟨hkl'⟩).app U dCs
          let bg := (g (k + 1) l ⟨hkl'⟩).app U dCs
          show dD (af + ag) + -(((-1 : ℂ) ^ m) • (bf + bg)) =
              (dD af + -(((-1 : ℂ) ^ m) • bf)) + (dD ag + -(((-1 : ℂ) ^ m) • bg)) from
            (congrArg₂ (· + ·) (map_add dD af ag)
              ((congrArg Neg.neg (smul_add ((-1 : ℂ) ^ m) bf bg)).trans (neg_add _ _))).trans
              (add_add_add_comm _ _ _ _)
    map_smul' := fun c f => funext fun k => funext fun l => funext fun hkl =>
      eqOfApp fun U =>
        LinearMap.ext fun s =>
          let dD := (D.d (hkl.down.trans ((congrArg (k + ·) hmn).trans
            (add_assoc k m 1).symm))).app U
          let hkl' : l = k + 1 + m := hkl.down.trans ((congrArg (k + ·) hmn).trans
            ((add_assoc k m 1).symm.trans (add_right_comm k m 1)))
          let af := (f k (k + m) ⟨rfl⟩).app U s
          let bf := (f (k + 1) l ⟨hkl'⟩).app U ((C.d (rfl : k + 1 = k + 1)).app U s)
          show dD (c • af) + -(((-1 : ℂ) ^ m) • (c • bf)) =
              c • (dD af + -(((-1 : ℂ) ^ m) • bf)) from
            (congrArg₂ (· + ·) (map_smul dD c af)
              ((congrArg Neg.neg (smul_comm ((-1 : ℂ) ^ m) c bf)).trans
                (smul_neg c (((-1 : ℂ) ^ m) • bf)).symm)).trans
              (smul_add c (dD af) (-(((-1 : ℂ) ^ m) • bf))).symm }

/-- Graded composition on the dg Hom complexes `Hom•(D, E) ⊗ Hom•(C, D) → Hom•(C, E)`. -/
def sheafDGComp {Y : Type} [TopologicalSpace Y] {C D E : SheafCochainComplex Y}
    {p q r : ℤ} (hr : r = p + q) :
    SheafDGHom D E p →ₗ[ℂ] SheafDGHom C D q →ₗ[ℂ] SheafDGHom C E r :=
  let eqOfApp : ∀ {F G : ComplexSheaf Y} {f g : SheafHom F G}, (∀ U, f.app U = g.app U) → f = g
    | F, G, ⟨fa, fna⟩, ⟨_, gna⟩, h =>
      Eq.recOn (motive := fun c _ =>
        ∀ hc : (∀ {U V : TopologicalSpace.Opens Y} (hle : V ≤ U) (s : F.obj U),
          G.res hle (c U s) = c V (F.res hle s)),
        SheafHom.mk fa fna = SheafHom.mk c hc) (funext h) (fun _ => rfl) gna
  { toFun := fun g =>
      { toFun := fun f k l hkl =>
          (g (k + q) l ⟨hkl.down.trans ((congrArg (k + ·) hr).trans
            ((congrArg (k + ·) (add_comm p q)).trans (add_assoc k q p).symm))⟩).comp
            (f k (k + q) ⟨rfl⟩)
        map_add' := fun f₁ f₂ => funext fun k => funext fun l => funext fun hkl =>
          eqOfApp fun U => LinearMap.ext fun s =>
            map_add ((g (k + q) l ⟨hkl.down.trans ((congrArg (k + ·) hr).trans
              ((congrArg (k + ·) (add_comm p q)).trans (add_assoc k q p).symm))⟩).app U)
              ((f₁ k (k + q) ⟨rfl⟩).app U s) ((f₂ k (k + q) ⟨rfl⟩).app U s)
        map_smul' := fun c f => funext fun k => funext fun l => funext fun hkl =>
          eqOfApp fun U => LinearMap.ext fun s =>
            map_smul ((g (k + q) l ⟨hkl.down.trans ((congrArg (k + ·) hr).trans
              ((congrArg (k + ·) (add_comm p q)).trans (add_assoc k q p).symm))⟩).app U)
              c ((f k (k + q) ⟨rfl⟩).app U s) }
    map_add' := fun _ _ => LinearMap.ext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      eqOfApp fun _ => rfl
    map_smul' := fun _ _ => LinearMap.ext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      eqOfApp fun _ => rfl }

/-- Identity element in `Hom⁰(C, C)`. -/
def sheafDGId {Y : Type} [TopologicalSpace Y] (C : SheafCochainComplex Y) :
    SheafDGHom C C 0 :=
  fun k _ hkl => Eq.recOn (hkl.down.trans (add_zero k)).symm (SheafHom.id (C.obj k))

/-- `D` (with object identification `e`) is the canonical injective dg category `D_S(X)` of
`S`-constructible sheaves of `ℂ`-vector spaces on `X = S¹ ∨ S¹`. -/
def IsConstructibleSheafDGCategory (D : DGCategory)
    (e : D.Obj ≃ { C : SheafCochainComplex WedgeOfCircles //
      IsConstructibleInjectiveComplex wedgeStratification C }) : Prop :=
  ∃ (φ : ∀ (X Y : D.Obj) (n : ℤ),
      D.Hom X Y n ≃ₗ[ℂ] SheafDGHom (e X).1 (e Y).1 n),
    (∀ (X Y : D.Obj) {m n : ℤ} (h : n = m + 1) (f : D.Hom X Y m),
      φ X Y n (D.d h f) = sheafDGDiff h (φ X Y m f)) ∧
    (∀ X : D.Obj, φ X X 0 (D.id X) = sheafDGId (e X).1) ∧
    (∀ (X Y Z : D.Obj) {p q r : ℤ} (hr : r = p + q) (g : D.Hom Y Z p) (f : D.Hom X Y q),
      φ X Z r (D.comp hr g f) = sheafDGComp hr (φ Y Z p g) (φ X Y q f))

/-- The full dg subcategory of a dg category `D` spanned by a subset of objects `S ⊆ D.Obj`. -/
def fullDGSubcategory (D : DGCategory) (S : Set D.Obj) : DGCategory where
  Obj := ↥S
  Hom X Y n := D.Hom X.1 Y.1 n
  d h := D.d h
  d_sq := D.d_sq
  id X := D.id X.1
  d_id X := D.d_id X.1
  comp hr := D.comp hr
  id_comp := D.id_comp
  comp_id := D.comp_id
  comp_assoc := D.comp_assoc
  d_comp := D.d_comp

/-- Degree-`n` cocycles `Zⁿ(A(X, Y))` in a dg category `A`. -/
def dgCocycles (A : DGCategory) (X Y : A.Obj) (n : ℤ) : Submodule ℂ (A.Hom X Y n) :=
  LinearMap.ker (A.d (rfl : n + 1 = n + 1))

/-- Degree-`n` coboundaries `Bⁿ(A(X, Y)) ⊆ Zⁿ(A(X, Y))` in a dg category `A`. -/
def dgCoboundaries (A : DGCategory) (X Y : A.Obj) (n : ℤ) :
    Submodule ℂ (dgCocycles A X Y n) :=
  (LinearMap.range (A.d (sub_add_cancel n 1).symm)).comap (dgCocycles A X Y n).subtype

/-- Degree-`n` cohomology `Hⁿ(A(X, Y)) = Zⁿ(A(X, Y)) / Bⁿ(A(X, Y))` in a dg category `A`. -/
abbrev DGCohomology (A : DGCategory) (X Y : A.Obj) (n : ℤ) : Type :=
  dgCocycles A X Y n ⧸ dgCoboundaries A X Y n

/-- Canonical projection from cocycles `Zⁿ(A(X, Y))` to cohomology `Hⁿ(A(X, Y))`. -/
def toCohomology {A : DGCategory} {X Y : A.Obj} {n : ℤ} :
    dgCocycles A X Y n →ₗ[ℂ] DGCohomology A X Y n :=
  Submodule.mkQ (dgCoboundaries A X Y n)

/-- `H` is the cohomology dg category `H*(A)` of `A`: same objects, zero differentials, and
morphism spaces canonically identified with `Hⁿ(A(X, Y))` preserving identities and composition. -/
def IsCohomologyDGCategory (A H : DGCategory) : Prop :=
  (∀ (X Y : H.Obj) {m n : ℤ} (h : n = m + 1), (H.d h : H.Hom X Y m →ₗ[ℂ] H.Hom X Y n) = 0) ∧
  ∃ (e : A.Obj ≃ H.Obj)
    (ψ : ∀ (X Y : A.Obj) (n : ℤ), DGCohomology A X Y n ≃ₗ[ℂ] H.Hom (e X) (e Y) n),
    (∀ X : A.Obj,
      ψ X X 0 (toCohomology ⟨A.id X, LinearMap.mem_ker.mpr (A.d_id X)⟩) = H.id (e X)) ∧
    (∀ (X Y Z : A.Obj) {p q r : ℤ} (hr : r = p + q)
      (g : dgCocycles A Y Z p) (f : dgCocycles A X Y q)
      (hgf : A.comp hr g.1 f.1 ∈ dgCocycles A X Z r),
      H.comp hr (ψ Y Z p (toCohomology g)) (ψ X Y q (toCohomology f)) =
        ψ X Z r (toCohomology ⟨A.comp hr g.1 f.1, hgf⟩))

/-- A `ℂ`-linear dg functor `F : A → B`. -/
structure DGFunctor (A B : DGCategory) where
  obj : A.Obj → B.Obj
  map : ∀ {X Y : A.Obj} (n : ℤ), A.Hom X Y n →ₗ[ℂ] B.Hom (obj X) (obj Y) n
  map_d : ∀ {X Y : A.Obj} {m n : ℤ} (h : n = m + 1) (f : A.Hom X Y m),
    map n (A.d h f) = B.d h (map m f)
  map_id : ∀ X : A.Obj, map 0 (A.id X) = B.id (obj X)
  map_comp : ∀ {X Y Z : A.Obj} {p q r : ℤ} (hr : r = p + q) (g : A.Hom Y Z p) (f : A.Hom X Y q),
    map r (A.comp hr g f) = B.comp hr (map p g) (map q f)

/-- Map on cohomology `Hⁿ(A(X, Y)) → Hⁿ(B(F X, F Y))` induced by a dg functor `F : A → B`. -/
def DGFunctor.mapCohomology {A B : DGCategory} (F : DGFunctor A B)
    (X Y : A.Obj) (n : ℤ) :
    DGCohomology A X Y n →ₗ[ℂ] DGCohomology B (F.obj X) (F.obj Y) n :=
  Submodule.liftQ (dgCoboundaries A X Y n)
    (toCohomology.comp
      ({ toFun := fun z => ⟨F.map n z.1,
           LinearMap.mem_ker.mpr (((F.map_d rfl z.1).symm.trans
             (congrArg (F.map (n + 1)) (LinearMap.mem_ker.mp z.2))).trans (map_zero _))⟩
         map_add' := fun u v => Subtype.ext (map_add (F.map n) u.1 v.1)
         map_smul' := fun c u => Subtype.ext (map_smul (F.map n) c u.1) } :
        dgCocycles A X Y n →ₗ[ℂ] dgCocycles B (F.obj X) (F.obj Y) n))
    fun _ hz =>
      Exists.elim hz fun w hw =>
        (Submodule.Quotient.mk_eq_zero (dgCoboundaries B (F.obj X) (F.obj Y) n)).mpr
          ⟨F.map (n - 1) w, (F.map_d (sub_add_cancel n 1).symm w).symm.trans
            (congrArg (F.map n) hw)⟩

/-- A dg functor `F : A → B` is a quasi-equivalence if it induces isomorphisms on all cohomology
groups `Hⁿ(A(X, Y)) → Hⁿ(B(F X, F Y))` and is essentially surjective on `H⁰`. -/
def IsQuasiEquivalence {A B : DGCategory} (F : DGFunctor A B) : Prop :=
  (∀ (X Y : A.Obj) (n : ℤ), Function.Bijective (F.mapCohomology X Y n)) ∧
  (∀ Z : B.Obj, ∃ (X : A.Obj)
      (u : dgCocycles B (F.obj X) Z 0) (v : dgCocycles B Z (F.obj X) 0)
      (hvu : B.comp (add_zero 0).symm v.1 u.1 ∈ dgCocycles B (F.obj X) (F.obj X) 0)
      (huv : B.comp (add_zero 0).symm u.1 v.1 ∈ dgCocycles B Z Z 0),
      toCohomology ⟨B.comp (add_zero 0).symm v.1 u.1, hvu⟩ =
        toCohomology ⟨B.id (F.obj X), LinearMap.mem_ker.mpr (B.d_id (F.obj X))⟩ ∧
      toCohomology ⟨B.comp (add_zero 0).symm u.1 v.1, huv⟩ =
        toCohomology ⟨B.id Z, LinearMap.mem_ker.mpr (B.d_id Z)⟩)

/-- Equivalence of `ℂ`-linear dg categories in the homotopy category of dg categories (generated by
quasi-equivalences). -/
inductive DGQuasiEquivalent : DGCategory → DGCategory → Prop
  | of_functor {A B : DGCategory} (F : DGFunctor A B) :
      IsQuasiEquivalence F → DGQuasiEquivalent A B
  | refl (A : DGCategory) : DGQuasiEquivalent A A
  | symm {A B : DGCategory} : DGQuasiEquivalent A B → DGQuasiEquivalent B A
  | trans {A B C : DGCategory} :
      DGQuasiEquivalent A B → DGQuasiEquivalent B C → DGQuasiEquivalent A C

/-- A `ℂ`-linear dg category `A` is formal if it is quasi-equivalent to its cohomology dg category
`H*(A)`. -/
def IsFormalDGCategory (A : DGCategory) : Prop :=
  ∃ H : DGCategory, IsCohomologyDGCategory A H ∧ DGQuasiEquivalent A H

/-- Let `X = S¹ ∨ S¹` with its natural stratification `S = {I₁, I₂, {*}}`, let `D_S(X)` be the dg
category of `S`-constructible sheaves of `ℂ`-vector spaces on `X`, let `F₁, F₂` be the constant
sheaves with stalk `ℂ` in degree `0` on `I₁ ∪ {*}` and `{*} ∪ I₂`, and let `A ⊂ D_S(X)` be the
full dg subcategory with objects `F₁, F₂`. Is `A` formal? -/
theorem main :
    (∃ (D : DGCategory)
        (e : D.Obj ≃ { C : SheafCochainComplex WedgeOfCircles //
          IsConstructibleInjectiveComplex wedgeStratification C })
        (F₁ F₂ : ComplexSheaf WedgeOfCircles) (X₁ X₂ : D.Obj),
      IsConstructibleSheafDGCategory D e ∧
      IsConstantSheafOn F₁ circle1 ∧ IsConstantSheafOn F₂ circle2 ∧
      IsConstructible wedgeStratification F₁ ∧ IsConstructible wedgeStratification F₂ ∧
      RepresentsInDegreeZero F₁ (e X₁).1 ∧ RepresentsInDegreeZero F₂ (e X₂).1) ∧
    (∀ (D : DGCategory)
        (e : D.Obj ≃ { C : SheafCochainComplex WedgeOfCircles //
          IsConstructibleInjectiveComplex wedgeStratification C })
        (F₁ F₂ : ComplexSheaf WedgeOfCircles) (X₁ X₂ : D.Obj),
      IsConstructibleSheafDGCategory D e →
      IsConstantSheafOn F₁ circle1 → IsConstantSheafOn F₂ circle2 →
      RepresentsInDegreeZero F₁ (e X₁).1 → RepresentsInDegreeZero F₂ (e X₂).1 →
      IsFormalDGCategory (fullDGSubcategory D ({X₁, X₂} : Set D.Obj))) := by
  sorry

end OMA.S_mo_405364
