import Mathlib

/-!
# Does local reducibility imply global reducibility of universal covering?

Source: https://mathoverflow.net/questions/184241

Let `M` be a connected complete smooth finite-dimensional Riemannian manifold that is locally
reducible, meaning that every point `p ∈ M` has an open neighborhood `U` Riemannian-isometric
to a nontrivial Riemannian product `X × Y` (with both factors positive-dimensional). If `Mtilde`
is the Riemannian universal covering of `M`, must `Mtilde` be globally Riemannian-isometric to a
nontrivial Riemannian product `Xtilde × Ytilde`?
-/

namespace OMA.S_mo_184241

open Bundle Set
open scoped Bundle ContDiff Manifold

/-- Standard `n`-dimensional Euclidean model space. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A smooth `n`-dimensional Riemannian manifold equipped with its Riemannian distance. -/
structure RiemannianManifold (n : ℕ) : Type 1 where
  Carrier : Type
  [instMetric : MetricSpace Carrier]
  [instCharted : ChartedSpace (Euc n) Carrier]
  [instManifold : IsManifold 𝓘(ℝ, Euc n) ∞ Carrier]
  [instRiemBundle : RiemannianBundle (fun x : Carrier => TangentSpace 𝓘(ℝ, Euc n) x)]
  [instSmoothBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Euc n) ∞ (Euc n)
      (fun x : Carrier => TangentSpace 𝓘(ℝ, Euc n) x)]
  [instIsRiem : IsRiemannianManifold 𝓘(ℝ, Euc n) Carrier]

instance instMetricCarrier {n : ℕ} (M : RiemannianManifold n) : MetricSpace M.Carrier :=
  M.instMetric

instance instChartedCarrier {n : ℕ} (M : RiemannianManifold n) :
    ChartedSpace (Euc n) M.Carrier :=
  M.instCharted

instance instManifoldCarrier {n : ℕ} (M : RiemannianManifold n) :
    IsManifold 𝓘(ℝ, Euc n) ∞ M.Carrier :=
  M.instManifold

noncomputable instance instRiemBundleCarrier {n : ℕ} (M : RiemannianManifold n) :
    RiemannianBundle (fun x : M.Carrier => TangentSpace 𝓘(ℝ, Euc n) x) :=
  M.instRiemBundle

instance instSmoothBundleCarrier {n : ℕ} (M : RiemannianManifold n) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Euc n) ∞ (Euc n)
      (fun x : M.Carrier => TangentSpace 𝓘(ℝ, Euc n) x) :=
  M.instSmoothBundle

instance instIsRiemCarrier {n : ℕ} (M : RiemannianManifold n) :
    IsRiemannianManifold 𝓘(ℝ, Euc n) M.Carrier :=
  M.instIsRiem

/-- A smooth map whose differential preserves the Riemannian inner product on every tangent
space. -/
def IsLocalRiemannianIsometry {m n : ℕ} (M : RiemannianManifold m) (N : RiemannianManifold n)
    (f : M.Carrier → N.Carrier) : Prop :=
  ContMDiff 𝓘(ℝ, Euc m) 𝓘(ℝ, Euc n) ∞ f ∧
    ∀ (p : M.Carrier) (v w : TangentSpace 𝓘(ℝ, Euc m) p),
      inner ℝ (mfderiv 𝓘(ℝ, Euc m) 𝓘(ℝ, Euc n) f p v)
        (mfderiv 𝓘(ℝ, Euc m) 𝓘(ℝ, Euc n) f p w) =
      inner ℝ v w

/-- A subset `U` of `M` is Riemannian-isometric to the Riemannian product `X × Y` if there is a
smooth diffeomorphism `f : X × Y → U` (with smooth inverse `g` on `U`) whose differential sends
the orthogonal direct-sum inner product on `T_x X × T_y Y` to the Riemannian inner product on
`T_{f(x, y)} M`. -/
def IsIsometricToProductOn {m a b : ℕ} (M : RiemannianManifold m) (U : Set M.Carrier)
    (X : RiemannianManifold a) (Y : RiemannianManifold b) : Prop :=
  ∃ (f : X.Carrier × Y.Carrier → M.Carrier) (g : M.Carrier → X.Carrier × Y.Carrier),
    MapsTo f univ U ∧
    (∀ q : X.Carrier × Y.Carrier, g (f q) = q) ∧
    (∀ p ∈ U, f (g p) = p) ∧
    ContMDiff (𝓘(ℝ, Euc a).prod 𝓘(ℝ, Euc b)) 𝓘(ℝ, Euc m) ∞ f ∧
    ContMDiffOn 𝓘(ℝ, Euc m) (𝓘(ℝ, Euc a).prod 𝓘(ℝ, Euc b)) ∞ g U ∧
    ∀ (x : X.Carrier) (y : Y.Carrier)
      (vx wx : TangentSpace 𝓘(ℝ, Euc a) x) (vy wy : TangentSpace 𝓘(ℝ, Euc b) y),
      inner ℝ
        (mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc m) (fun x' => f (x', y)) x vx +
          mfderiv 𝓘(ℝ, Euc b) 𝓘(ℝ, Euc m) (fun y' => f (x, y')) y vy)
        (mfderiv 𝓘(ℝ, Euc a) 𝓘(ℝ, Euc m) (fun x' => f (x', y)) x wx +
          mfderiv 𝓘(ℝ, Euc b) 𝓘(ℝ, Euc m) (fun y' => f (x, y')) y wy) =
      inner ℝ vx wx + inner ℝ vy wy

/-- `M` is locally reducible if every point `p ∈ M` lies in an open set `U` that is
Riemannian-isometric to a product `X × Y` of two positive-dimensional Riemannian manifolds. -/
def IsLocallyReducible {m : ℕ} (M : RiemannianManifold m) : Prop :=
  ∀ p : M.Carrier, ∃ (U : Set M.Carrier) (a b : ℕ)
    (X : RiemannianManifold a) (Y : RiemannianManifold b),
    IsOpen U ∧ p ∈ U ∧ 0 < a ∧ 0 < b ∧ IsIsometricToProductOn M U X Y

/-- `M` is globally reducible if it is Riemannian-isometric to a product `X × Y` of two
positive-dimensional Riemannian manifolds. -/
def IsGloballyReducible {m : ℕ} (M : RiemannianManifold m) : Prop :=
  ∃ (a b : ℕ) (X : RiemannianManifold a) (Y : RiemannianManifold b),
    0 < a ∧ 0 < b ∧ IsIsometricToProductOn M univ X Y

/-- `proj : Mtilde → M` is a Riemannian universal covering if `Mtilde` is simply connected and
`proj` is a covering map and a local Riemannian isometry. -/
def IsRiemannianUniversalCover {m : ℕ} (M Mtilde : RiemannianManifold m)
    (proj : Mtilde.Carrier → M.Carrier) : Prop :=
  SimplyConnectedSpace Mtilde.Carrier ∧
    IsCoveringMap proj ∧
    IsLocalRiemannianIsometry Mtilde M proj

/-- Does local reducibility of a complete connected Riemannian manifold imply global reducibility
of its universal covering? -/
theorem main :
    ∀ (m : ℕ) (M Mtilde : RiemannianManifold m) (proj : Mtilde.Carrier → M.Carrier),
      ConnectedSpace M.Carrier →
      CompleteSpace M.Carrier →
      SecondCountableTopology M.Carrier →
      IsLocallyReducible M →
      IsRiemannianUniversalCover M Mtilde proj →
      IsGloballyReducible Mtilde := by
  sorry

end OMA.S_mo_184241
