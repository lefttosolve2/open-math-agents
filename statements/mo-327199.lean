import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Order.Minimal
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Metrics with prescribed Levi-Civita connection

Source: https://mathoverflow.net/questions/327199

Let `M` be a smooth manifold and let `G` be a maximal group of smooth vector bundle automorphisms
of `Sym^2(T^* M)` whose action on the smooth non-degenerate sections (pseudo-Riemannian metrics on
`M`) leaves the Levi-Civita connection invariant, i.e., for every `h in G`, every smooth
non-degenerate metric `m`, and all smooth vector fields `X, Y`, the unique torsion-free
metric-compatible connections `nabla_m` and `nabla_{h . m}` satisfy
`(nabla_m X)(Y) = (nabla_{h . m} X)(Y)`. This formalizes the binary question: is `G` finite
dimensional?

Reading choices:
- `M` is a connected, Hausdorff, second-countable smooth (`C^infty`) finite-dimensional manifold
  without boundary of arbitrary dimension `d : Nat` (modeled on `EuclideanSpace R (Fin d)`).
  Connectedness is the standard manifold convention; a manifold with infinitely many connected
  components would allow independent constant rescalings on each component.
- Smooth vector bundle automorphisms `Sym2BundleAut d M` of `Sym^2(T^* M)` are allowed to cover
  any smooth diffeomorphism `base : M -> M` (including, in particular, all strict vector bundle
  automorphisms over `id_M`), acting on smooth sections by pushforward
  `(h . m)(base x) = h_x(m_x)`.
- `G` acts on the set of all smooth non-degenerate sections (pseudo-Riemannian metrics of arbitrary
  signature) and preserves their Levi-Civita connections.
- `Sym2BundleAut d M` is equipped with the topology of pointwise convergence of both `h` and `h^-1`
  on smooth sections (which agrees on finite-dimensional scalar/fiber Lie subgroups with the
  compact-open topology), and `G` is finite dimensional if it is isomorphic as a topological group
  (`ContinuousMulEquiv`) to a smooth `k`-dimensional Hausdorff real Lie group for some `k : Nat`.
-/

namespace OMA.S_mo_327199

open scoped Manifold ContDiff

/-- Smooth real-valued functions `C^infty(M, R)` on a smooth `d`-manifold `M`. -/
abbrev SmoothFun (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : Type :=
  ContMDiffMap (𝓡 d) 𝓘(ℝ, ℝ) M ℝ ∞

/-- Smooth vector fields on a smooth `d`-manifold `M` (smooth sections of `TM`). -/
abbrev VectorField (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] : Type :=
  ContMDiffSection (𝓡 d) (EuclideanSpace ℝ (Fin d)) ∞ (TangentSpace (𝓡 d) (M := M))

/-- Directional derivative `X(f)` of a function `f : M -> R` along a smooth vector field `X`. -/
noncomputable def dirDeriv (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (X : VectorField d M) (f : M → ℝ) (x : M) : ℝ :=
  mfderiv (𝓡 d) 𝓘(ℝ, ℝ) f x (X x)

/-- Pointwise multiplication `f . X` of a smooth vector field `X` by a smooth function `f`. -/
noncomputable def smulField (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (f : SmoothFun d M) (X : VectorField d M) : VectorField d M :=
  ⟨fun x => f x • X x, f.contMDiff.smul_section X.contMDiff⟩

/-- The fiber `Sym^2(T_x^* M)` of symmetric `R`-bilinear forms on `T_x M`. -/
def Sym2Fiber (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) : Type :=
  { b : TangentSpace (𝓡 d) x →ₗ[ℝ] TangentSpace (𝓡 d) x →ₗ[ℝ] ℝ //
    ∀ u v, b u v = b v u }

noncomputable instance instAddCommGroupSym2Fiber (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) :
    AddCommGroup (Sym2Fiber d M x) where
  zero := ⟨0, fun _ _ => rfl⟩
  add a b := ⟨a.1 + b.1, fun u v => congrArg₂ (· + ·) (a.2 u v) (b.2 u v)⟩
  neg a := ⟨-a.1, fun u v => congrArg Neg.neg (a.2 u v)⟩
  sub a b := ⟨a.1 - b.1, fun u v => congrArg₂ (· - ·) (a.2 u v) (b.2 u v)⟩
  nsmul n a := ⟨n • a.1, fun u v => congrArg (n • ·) (a.2 u v)⟩
  zsmul n a := ⟨n • a.1, fun u v => congrArg (n • ·) (a.2 u v)⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)
  nsmul_zero a := Subtype.ext (zero_smul ℕ a.1)
  nsmul_succ n a := Subtype.ext (succ_nsmul a.1 n)
  zsmul_zero' a := Subtype.ext (zero_smul ℤ a.1)
  zsmul_succ' n a := Subtype.ext (SubNegMonoid.zsmul_succ' n a.1)
  zsmul_neg' n a := Subtype.ext (SubNegMonoid.zsmul_neg' n a.1)

noncomputable instance instModuleSym2Fiber (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (x : M) :
    Module ℝ (Sym2Fiber d M x) where
  smul c a := ⟨c • a.1, fun u v => congrArg (c • ·) (a.2 u v)⟩
  one_smul a := Subtype.ext (one_smul ℝ a.1)
  mul_smul r s a := Subtype.ext (mul_smul r s a.1)
  smul_zero r := Subtype.ext (smul_zero r)
  smul_add r a b := Subtype.ext (smul_add r a.1 b.1)
  add_smul r s a := Subtype.ext (add_smul r s a.1)
  zero_smul a := Subtype.ext (zero_smul ℝ a.1)

/-- Smooth sections of `Sym^2(T^* M)`, characterized by smooth evaluation on all pairs of smooth
vector fields. -/
structure Sym2Section (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] : Type where
  val : ∀ x : M, Sym2Fiber d M x
  smooth_eval : ∀ X Y : VectorField d M,
    ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (fun x => (val x).1 (X x) (Y x))

/-- A smooth section `m` of `Sym^2(T^* M)` is non-degenerate (a smooth pseudo-Riemannian metric)
if every fiber `m_x` is a non-degenerate symmetric bilinear form on `T_x M`. -/
def IsNondegenerate (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (m : Sym2Section d M) : Prop :=
  ∀ (x : M) (u : TangentSpace (𝓡 d) x),
    (∀ v : TangentSpace (𝓡 d) x, (m.val x).1 u v = 0) → u = 0

/-- An affine connection `nabla` on the tangent bundle `TM` of a smooth `d`-manifold `M`. -/
structure AffineConnection (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] : Type where
  nabla : VectorField d M → VectorField d M → VectorField d M
  add_left : ∀ X₁ X₂ Y, nabla (X₁ + X₂) Y = nabla X₁ Y + nabla X₂ Y
  smul_left : ∀ (f : SmoothFun d M) X Y,
    nabla (smulField d f X) Y = smulField d f (nabla X Y)
  add_right : ∀ X Y₁ Y₂, nabla X (Y₁ + Y₂) = nabla X Y₁ + nabla X Y₂
  leibniz : ∀ X (f : SmoothFun d M) Y (x : M),
    nabla X (smulField d f Y) x = dirDeriv d X f x • Y x + f x • nabla X Y x

/-- Torsion-freeness `nabla_X Y - nabla_Y X = [X, Y]` of an affine connection on `TM`. -/
def IsTorsionFree (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (conn : AffineConnection d M) : Prop :=
  ∀ (X Y : VectorField d M) (f : SmoothFun d M) (x : M),
    dirDeriv d (conn.nabla X Y - conn.nabla Y X) f x =
      dirDeriv d X (dirDeriv d Y f) x - dirDeriv d Y (dirDeriv d X f) x

/-- Metric compatibility `X(m(Y, Z)) = m(nabla_X Y, Z) + m(Y, nabla_X Z)` of an affine connection
with respect to a smooth symmetric `2`-tensor `m`. -/
def IsMetricCompatible (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (m : Sym2Section d M) (conn : AffineConnection d M) : Prop :=
  ∀ (X Y Z : VectorField d M) (x : M),
    dirDeriv d X (fun y => (m.val y).1 (Y y) (Z y)) x =
      (m.val x).1 (conn.nabla X Y x) (Z x) + (m.val x).1 (Y x) (conn.nabla X Z x)

/-- `conn` is the Levi-Civita connection of `m`: torsion-free and metric-compatible with `m`. -/
def IsLeviCivita (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (m : Sym2Section d M) (conn : AffineConnection d M) : Prop :=
  IsTorsionFree d conn ∧ IsMetricCompatible d m conn

/-- Smooth vector bundle automorphisms of `Sym^2(T^* M)` (covering any smooth diffeomorphism
`base` of `M`, acting on smooth sections by pushforward `(h . m)(base x) = h_x(m_x)`). -/
structure Sym2BundleAut (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] : Type where
  base : Diffeomorph (𝓡 d) (𝓡 d) M M ∞
  act : Sym2Section d M → Sym2Section d M
  invAct : Sym2Section d M → Sym2Section d M
  left_inv : Function.LeftInverse invAct act
  right_inv : Function.RightInverse invAct act
  fiberwise : ∀ x : M, ∃ e : Sym2Fiber d M x ≃ₗ[ℝ] Sym2Fiber d M (base x),
    ∀ m : Sym2Section d M, (act m).val (base x) = e (m.val x)

noncomputable instance instGroupSym2BundleAut (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] :
    Group (Sym2BundleAut d M) where
  one :=
    { base := Diffeomorph.refl (𝓡 d) M ∞
      act := id
      invAct := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      fiberwise := fun x => ⟨LinearEquiv.refl ℝ (Sym2Fiber d M x), fun _ => rfl⟩ }
  mul g h :=
    { base := h.base.trans g.base
      act := g.act ∘ h.act
      invAct := h.invAct ∘ g.invAct
      left_inv := fun m => (congrArg h.invAct (g.left_inv (h.act m))).trans (h.left_inv m)
      right_inv := fun m => (congrArg g.act (h.right_inv (g.invAct m))).trans (g.right_inv m)
      fiberwise := fun x =>
        Exists.elim (h.fiberwise x) fun eh heh =>
          Exists.elim (g.fiberwise (h.base x)) fun eg heg =>
            ⟨eh.trans eg, fun m => (heg (h.act m)).trans (congrArg eg (heh m))⟩ }
  inv h :=
    { base := h.base.symm
      act := h.invAct
      invAct := h.act
      left_inv := h.right_inv
      right_inv := h.left_inv
      fiberwise := fun y =>
        Exists.elim (h.fiberwise (h.base.symm y)) fun e he =>
          let e' : Sym2Fiber d M (h.base.symm y) ≃ₗ[ℝ] Sym2Fiber d M y :=
            h.base.right_inv y ▸ e
          ⟨e'.symm, fun m => (LinearEquiv.eq_symm_apply e').mpr
            (Eq.rec (motive := fun z (hz : h.base (h.base.symm y) = z) =>
              (h.act (h.invAct m)).val z = (hz ▸ e) ((h.invAct m).val (h.base.symm y)))
              (he (h.invAct m)) (h.base.right_inv y) |>.symm.trans
                (congrArg (fun s : Sym2Section d M => s.val y) (h.right_inv m)))⟩ }
  mul_assoc _ _ _ :=
    (Sym2BundleAut.mk.injEq ..).mpr ⟨Diffeomorph.ext fun _ => rfl, rfl, rfl⟩
  one_mul _ :=
    (Sym2BundleAut.mk.injEq ..).mpr ⟨Diffeomorph.ext fun _ => rfl, rfl, rfl⟩
  mul_one _ :=
    (Sym2BundleAut.mk.injEq ..).mpr ⟨Diffeomorph.ext fun _ => rfl, rfl, rfl⟩
  inv_mul_cancel h :=
    (Sym2BundleAut.mk.injEq ..).mpr
      ⟨Diffeomorph.ext h.base.left_inv, funext h.left_inv, funext h.left_inv⟩

/-- Pointwise-convergence topology on `Sym2BundleAut d M` (for both `h` and `h^-1`). -/
noncomputable instance instTopologicalSpaceSym2BundleAut (d : ℕ) (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] : TopologicalSpace (Sym2BundleAut d M) :=
  TopologicalSpace.induced
    (fun (h : Sym2BundleAut d M) (m : Sym2Section d M) (x : M)
      (u v : TangentSpace (𝓡 d) x) =>
        (((h.act m).val x).1 u v, ((h.invAct m).val x).1 u v))
    Pi.topologicalSpace

/-- `h` preserves smooth non-degenerate metrics and leaves their Levi-Civita connections invariant:
`(nabla_m X)(Y) = (nabla_{h . m} X)(Y)` for all smooth vector fields `X, Y`. -/
def LeavesLCCInvariant (d : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (h : Sym2BundleAut d M) : Prop :=
  ∀ m : Sym2Section d M, IsNondegenerate d m →
    IsNondegenerate d (h.act m) ∧
      ∀ (conn₁ conn₂ : AffineConnection d M),
        IsLeviCivita d m conn₁ → IsLeviCivita d (h.act m) conn₂ →
        ∀ X Y : VectorField d M, conn₁.nabla X Y = conn₂.nabla X Y

/-- `H` witnesses that a topological group `G` is isomorphic as a topological group to a
`k`-dimensional smooth Hausdorff second-countable real Lie group. -/
def IsSmoothLieGroupModel (G : Type) [Group G] [TopologicalSpace G]
    (k : ℕ) (H : Type) [Group H] [TopologicalSpace H] [T2Space H]
    [SecondCountableTopology H] [ChartedSpace (EuclideanSpace ℝ (Fin k)) H] : Prop :=
  IsManifold (𝓡 k) ∞ H ∧ LieGroup (𝓡 k) ∞ H ∧ Nonempty (G ≃ₜ* H)

/-- A topological group `G` is finite dimensional if it is isomorphic as a topological group to a
`k`-dimensional smooth Hausdorff second-countable real Lie group for some `k : Nat`. -/
def IsFiniteDimensionalLieGroup (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (k : ℕ) (H : Type),
    ∃ (hGrp : Group H) (hTop : TopologicalSpace H) (_ : @T2Space H hTop)
      (_ : @SecondCountableTopology H hTop)
      (hCh : @ChartedSpace (EuclideanSpace ℝ (Fin k)) _ H hTop),
      @IsSmoothLieGroupModel G _ _ k H hGrp hTop _ _ hCh

/-- For every connected smooth finite-dimensional manifold `M` without boundary, every maximal
subgroup `G` of smooth vector bundle automorphisms of `Sym^2(T^* M)` whose action on the
non-degenerate sections leaves the Levi-Civita connection invariant is finite dimensional. -/
theorem main :
    ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
      [IsManifold (𝓡 d) ∞ M]
      (G : Subgroup (Sym2BundleAut d M)),
      Maximal (fun K : Subgroup (Sym2BundleAut d M) =>
        ∀ h ∈ K, LeavesLCCInvariant d h) G →
      IsFiniteDimensionalLieGroup G := by
  sorry

end OMA.S_mo_327199
