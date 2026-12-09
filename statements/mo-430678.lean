import Mathlib

/-!
# Isomorphism of cohomology bundles for smooth homotopic fibrations

Source: https://mathoverflow.net/questions/430678

Let $M, N$ be closed smooth manifolds. Let $f_0, f_1 \colon M \to N$ be two smooth fibrations
which are homotopic to each other in the class of smooth (equivalently, continuous) maps.
Let $E^i_0, E^i_1$ be two flat vector bundles whose fibers over a point $x \in N$ are equal to
the cohomology of the fibers $H^i(f_0^{-1}(x), \mathbb{R}), H^i(f_1^{-1}(x), \mathbb{R})$
respectively. Is it true that $E^i_0, E^i_1$ are isomorphic as flat vector bundles?
-/

namespace OMA.S_mo_430678

/-- The standard topological `k`-simplex as a subspace of `Fin (k + 1) → ℝ`. -/
abbrev StdSimplex (k : ℕ) : Type := ↥(stdSimplex ℝ (Fin (k + 1)))

/-- The `j`-th face map `Δ^k → Δ^{k+1}` inserting `0` at coordinate `j`. -/
def faceMap (k : ℕ) (j : Fin (k + 2)) : C(StdSimplex k, StdSimplex (k + 1)) :=
  ⟨fun t =>
    ⟨Fin.insertNth (α := fun _ => ℝ) j (0 : ℝ) t.1,
      ⟨fun i =>
          @Fin.succAboveCases (k + 1)
            (fun i => 0 ≤ Fin.insertNth (α := fun _ => ℝ) j (0 : ℝ) t.1 i) j
            (Eq.subst (motive := fun x : ℝ => 0 ≤ x)
              (Fin.insertNth_apply_same (α := fun _ => ℝ) j (0 : ℝ) t.1).symm (le_refl (0 : ℝ)))
            (fun r =>
              Eq.subst (motive := fun x : ℝ => 0 ≤ x)
                (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j (0 : ℝ) t.1 r).symm (t.2.1 r))
            i,
        (Fin.sum_univ_succAbove (Fin.insertNth (α := fun _ => ℝ) j (0 : ℝ) t.1) j).trans
          ((congrArg₂ (· + ·)
              (Fin.insertNth_apply_same (α := fun _ => ℝ) j (0 : ℝ) t.1)
              (Finset.sum_congr rfl fun r _ =>
                Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j (0 : ℝ) t.1 r)).trans
            ((zero_add _).trans t.2.2))⟩⟩,
    Continuous.subtype_mk
      (continuous_pi fun i =>
        @Fin.succAboveCases (k + 1)
          (fun i =>
            Continuous fun t : StdSimplex k => Fin.insertNth (α := fun _ => ℝ) j (0 : ℝ) t.1 i) j
          (Eq.subst (motive := Continuous)
            (funext fun t : StdSimplex k =>
              (Fin.insertNth_apply_same (α := fun _ => ℝ) j (0 : ℝ) t.1).symm)
            continuous_const)
          (fun r =>
            Eq.subst (motive := Continuous)
              (funext fun t : StdSimplex k =>
                (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j (0 : ℝ) t.1 r).symm)
              (((continuous_apply r).comp continuous_subtype_val :
                Continuous fun t : StdSimplex k => t.1 r)))
          i)
      _⟩

/-- Singular `k`-cochains on `X` with real coefficients. -/
abbrev SingCochain (X : Type) [TopologicalSpace X] (k : ℕ) : Type :=
  C(StdSimplex k, X) → ℝ

/-- The singular coboundary operator `δ : C^k(X, ℝ) → C^{k+1}(X, ℝ)`. -/
def coboundary (X : Type) [TopologicalSpace X] (k : ℕ) :
    SingCochain X k →ₗ[ℝ] SingCochain X (k + 1) where
  toFun c σ := ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * c (σ.comp (faceMap k j))
  map_add' c₁ c₂ :=
    funext fun σ =>
      (Finset.sum_congr rfl fun (j : Fin (k + 2)) _ =>
        mul_add ((-1 : ℝ) ^ (j : ℕ)) (c₁ (σ.comp (faceMap k j))) (c₂ (σ.comp (faceMap k j)))).trans
        Finset.sum_add_distrib
  map_smul' a c :=
    funext fun σ =>
      (Finset.sum_congr rfl fun (j : Fin (k + 2)) _ =>
        mul_left_comm ((-1 : ℝ) ^ (j : ℕ)) a (c (σ.comp (faceMap k j)))).trans
        (Finset.mul_sum (Finset.univ : Finset (Fin (k + 2)))
          (fun j : Fin (k + 2) => (-1 : ℝ) ^ (j : ℕ) * c (σ.comp (faceMap k j))) a).symm

/-- Singular `i`-cocycles on `X` with real coefficients. -/
def cocycles (X : Type) [TopologicalSpace X] (i : ℕ) : Submodule ℝ (SingCochain X i) :=
  LinearMap.ker (coboundary X i)

/-- Singular `i`-coboundaries inside `i`-cocycles on `X`. -/
def coboundaries (X : Type) [TopologicalSpace X] : (i : ℕ) → Submodule ℝ (cocycles X i)
  | 0 => ⊥
  | k + 1 => (LinearMap.range (coboundary X k)).comap (cocycles X (k + 1)).subtype

/-- Real singular cohomology `H^i(X, ℝ)`. -/
abbrev SingularCohomology (X : Type) [TopologicalSpace X] (i : ℕ) : Type :=
  cocycles X i ⧸ coboundaries X i

/-- Pullback of singular `k`-cochains along a continuous map `g : C(X, Y)`. -/
def cochainPullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (k : ℕ) : SingCochain Y k →ₗ[ℝ] SingCochain X k where
  toFun c σ := c (g.comp σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback of singular `i`-cocycles along a continuous map `g : C(X, Y)`. -/
def cocyclePullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (i : ℕ) : cocycles Y i →ₗ[ℝ] cocycles X i :=
  LinearMap.codRestrict (cocycles X i) ((cochainPullback g i).comp (cocycles Y i).subtype)
    (fun c => LinearMap.mem_ker.mpr
      ((rfl : coboundary X i (cochainPullback g i c.1) =
          cochainPullback g (i + 1) (coboundary Y i c.1)).trans
        ((congrArg (cochainPullback g (i + 1)) (LinearMap.mem_ker.mp c.2)).trans (map_zero _))))

/-- The induced linear map `g^* : H^i(Y, ℝ) → H^i(X, ℝ)` on singular cohomology. -/
def cohomMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) : (i : ℕ) → SingularCohomology Y i →ₗ[ℝ] SingularCohomology X i
  | 0 => Submodule.mapQ (coboundaries Y 0) (coboundaries X 0) (cocyclePullback g 0) bot_le
  | k + 1 =>
    Submodule.mapQ (coboundaries Y (k + 1)) (coboundaries X (k + 1)) (cocyclePullback g (k + 1))
      (fun _ hc => ⟨cochainPullback g k hc.choose,
        (rfl : coboundary X k (cochainPullback g k hc.choose) =
          cochainPullback g (k + 1) (coboundary Y k hc.choose)).trans
          (congrArg (cochainPullback g (k + 1)) hc.choose_spec)⟩)

/-- A smooth fibration between smooth manifolds: a `C^∞` map which is a locally trivial fiber
bundle over `N`. -/
def IsSmoothFibration (m n : ℕ) {M N : Type}
    [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (f : M → N) : Prop :=
  ContMDiff (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin m)))
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) f ∧
  ∀ x : N, ∃ (U : Set N) (_ : IsOpen U) (_ : x ∈ U)
    (φ : (f ⁻¹' U) ≃ₜ (U × (f ⁻¹' ({x} : Set N)))),
    ∀ p : f ⁻¹' U, (φ p).1.1 = f p.1

/-- Fiber restriction `f⁻¹(y) → F` of a local trivialization `φ : f⁻¹(U) ≃ₜ U × F` over `y ∈ U`. -/
def trivFiberTo {M N F : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace F]
    {f : M → N} {U : Set N} (φ : (f ⁻¹' U) ≃ₜ (U × F)) (y : U) :
    C(f ⁻¹' ({y.1} : Set N), F) :=
  ⟨fun p => (φ ⟨p.1, Set.mem_preimage.mpr
      (Eq.subst (motive := fun z => z ∈ U) (Set.mem_singleton_iff.mp p.2).symm y.2)⟩).2,
    continuous_snd.comp (φ.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))⟩

/-- Inverse fiber restriction `F → f⁻¹(y)` of a local trivialization `φ : f⁻¹(U) ≃ₜ U × F`
satisfying `(φ p).1.1 = f p.1` over `y ∈ U`. -/
def trivFiberInv {M N F : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace F]
    {f : M → N} {U : Set N} (φ : (f ⁻¹' U) ≃ₜ (U × F))
    (hφ : ∀ p : f ⁻¹' U, (φ p).1.1 = f p.1) (y : U) :
    C(F, f ⁻¹' ({y.1} : Set N)) :=
  ⟨fun q => ⟨(φ.symm (y, q)).1,
      ((hφ (φ.symm (y, q))).symm.trans (congrArg (fun z => z.1.1) (φ.apply_symm_apply (y, q))))⟩,
    Continuous.subtype_mk
      (continuous_subtype_val.comp (φ.symm.continuous.comp (Continuous.prodMk_right y))) _⟩

/-- Two flat Gauss-Manin cohomology bundles `E^i_0` and `E^i_1` are isomorphic as flat real
vector bundles over `N`. -/
def AreIsoFlatCohomBundles {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (f₀ f₁ : M → N) (i : ℕ) : Prop :=
  ∃ Θ : ∀ x : N, SingularCohomology (f₀ ⁻¹' ({x} : Set N)) i ≃ₗ[ℝ]
      SingularCohomology (f₁ ⁻¹' ({x} : Set N)) i,
    ∀ (U : Set N) (_ : IsOpen U)
      (F₀ F₁ : Type) [TopologicalSpace F₀] [TopologicalSpace F₁]
      (φ₀ : (f₀ ⁻¹' U) ≃ₜ (U × F₀)) (_ : ∀ p : f₀ ⁻¹' U, (φ₀ p).1.1 = f₀ p.1)
      (φ₁ : (f₁ ⁻¹' U) ≃ₜ (U × F₁)) (hφ₁ : ∀ p : f₁ ⁻¹' U, (φ₁ p).1.1 = f₁ p.1),
      IsLocallyConstant fun y : U =>
        (cohomMap (trivFiberInv φ₁ hφ₁ y) i).comp
          ((Θ y.1).toLinearMap.comp (cohomMap (trivFiberTo φ₀ y) i))


theorem main :
    ∀ {m n : ℕ} {M N : Type}
      [TopologicalSpace M] [TopologicalSpace N]
      [T2Space M] [T2Space N]
      [SecondCountableTopology M] [SecondCountableTopology N]
      [CompactSpace M] [CompactSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin m))) (⊤ : ℕ∞) M]
      [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) (⊤ : ℕ∞) N]
      (f₀ f₁ : M → N)
      (hf₀ : IsSmoothFibration m n f₀) (hf₁ : IsSmoothFibration m n f₁)
      (_ : Nonempty (ContinuousMap.Homotopy
        (⟨f₀, hf₀.1.continuous⟩ : C(M, N)) (⟨f₁, hf₁.1.continuous⟩ : C(M, N))))
      (i : ℕ),
      AreIsoFlatCohomBundles f₀ f₁ i := by
  sorry

end OMA.S_mo_430678
