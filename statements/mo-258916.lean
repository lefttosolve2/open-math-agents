import Mathlib

/-!
# Geodesic symmetry of a locally symmetric space

Source: https://mathoverflow.net/questions/258916

Let `M = Γ \ G / K` be a Riemannian locally symmetric space, where `G` is a connected semisimple
Lie group of real rank at least `2`, `K` is a maximal compact subgroup of `G`, and `Γ < G` is an
irreducible lattice. Does `M` always admit a global geodesic symmetry, i.e., an isometry of `M`
fixing a point `x ∈ M` and reversing all geodesics through `x`?

We formalize this for connected closed linear real semisimple Lie groups `G ≤ GL(n, ℝ)` of real
rank at least `2` with Cartan involution `θ` on the Lie algebra `𝔤 = Lie(G)`, maximal compact
subgroup `K ≤ G` with `Lie(K) = 𝔤^θ`, and torsion-free irreducible lattice `Γ ≤ G` (restricting
to linear semisimple groups and torsion-free lattices, where `M` is a smooth Riemannian manifold,
strengthens a refutation of the universal claim).
-/

namespace OMA.S_mo_258916

open Matrix MeasureTheory

/-- The Lie algebra set of a matrix subgroup `G ≤ GL(n, ℝ)` via one-parameter subgroups. -/
def lieAlgSet {n : ℕ} (G : Subgroup (GL (Fin n) ℝ)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | ∀ t : ℝ, ∃ g ∈ G, (g : Matrix (Fin n) (Fin n) ℝ) = NormedSpace.exp (t • X)}

/-- The adjoint linear endomorphism `Y ↦ [X, Y]` on a Lie subalgebra `𝔤 ≤ 𝔤𝔩(n, ℝ)`. -/
def adMap {n : ℕ} (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hlie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤) (X : 𝔤) : 𝔤 →ₗ[ℝ] 𝔤 :=
  { toFun := fun Y => ⟨X.1 * Y.1 - Y.1 * X.1, hlie X.1 X.2 Y.1 Y.2⟩
    map_add' := fun Y Z =>
      Subtype.ext
        (Eq.trans
          (congrArg₂ Sub.sub (mul_add X.1 Y.1 Z.1) (add_mul Y.1 Z.1 X.1))
          (add_sub_add_comm (X.1 * Y.1) (X.1 * Z.1) (Y.1 * X.1) (Z.1 * X.1)))
    map_smul' := fun c Y =>
      Subtype.ext
        (Eq.trans
          (congrArg₂ Sub.sub (mul_smul_comm c X.1 Y.1) (smul_mul_assoc c Y.1 X.1))
          (smul_sub c (X.1 * Y.1) (Y.1 * X.1)).symm) }

/-- The Killing form `B(X, Y) = tr(ad X ∘ ad Y)` of `𝔤`. -/
noncomputable def killingForm {n : ℕ} (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hlie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤) (X Y : 𝔤) : ℝ :=
  LinearMap.trace ℝ 𝔤 ((adMap 𝔤 hlie X).comp (adMap 𝔤 hlie Y))

/-- A Cartan involution `θ` on a real semisimple Lie algebra `𝔤`: a Lie algebra involution such
that `(X, Y) ↦ -B(X, θ Y)` is positive definite (which also implies `B` is nondegenerate). -/
def IsCartanInvolution {n : ℕ} (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hlie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤) (θ : 𝔤 ≃ₗ[ℝ] 𝔤) : Prop :=
  (∀ X : 𝔤, θ (θ X) = X) ∧
  (∀ X Y : 𝔤,
    (θ ⟨X.1 * Y.1 - Y.1 * X.1, hlie X.1 X.2 Y.1 Y.2⟩).1 =
      (θ X).1 * (θ Y).1 - (θ Y).1 * (θ X).1) ∧
  (∀ X : 𝔤, X ≠ 0 → 0 < -killingForm 𝔤 hlie X (θ X))

/-- Real rank at least `2`: the Cartan `(-1)`-eigenspace `𝔭` contains an abelian subspace of
dimension at least `2`. -/
def HasRealRankGeTwo {n : ℕ} (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (θ : 𝔤 ≃ₗ[ℝ] 𝔤) : Prop :=
  ∃ 𝔞 : Submodule ℝ 𝔤,
    (∀ X ∈ 𝔞, θ X = -X) ∧
    (∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, X.1 * Y.1 - Y.1 * X.1 = 0) ∧
    2 ≤ Module.finrank ℝ 𝔞

/-- `K` is a maximal compact subgroup of `G` compatible with the Cartan involution `θ`. -/
def IsMaximalCompact {n : ℕ} (G K : Subgroup (GL (Fin n) ℝ))
    (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) (θ : 𝔤 ≃ₗ[ℝ] 𝔤) : Prop :=
  K ≤ G ∧
  IsCompact (K : Set (GL (Fin n) ℝ)) ∧
  (∀ H : Subgroup (GL (Fin n) ℝ),
    H ≤ G → K ≤ H → IsCompact (H : Set (GL (Fin n) ℝ)) → H = K) ∧
  lieAlgSet K = {X : Matrix (Fin n) (Fin n) ℝ | ∃ hX : X ∈ 𝔤, θ ⟨X, hX⟩ = ⟨X, hX⟩}

/-- `Γ` is a torsion-free irreducible lattice in `G`: a discrete torsion-free subgroup of finite
Haar covolume whose projection into `G / N` is dense for every nontrivial proper closed connected
normal Lie subgroup `N ◁ G`. -/
def IsTorsionFreeIrreducibleLattice {n : ℕ} (G Γ : Subgroup (GL (Fin n) ℝ)) : Prop :=
  Γ ≤ G ∧
  DiscreteTopology ↥Γ ∧
  (∀ γ ∈ Γ, ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1) ∧
  (∃ μ : @Measure ↥G (borel ↥G),
    @Measure.IsHaarMeasure ↥G _ _ (borel ↥G) μ ∧
    ∃ F : Set ↥G,
      @MeasurableSet ↥G (borel ↥G) F ∧
      (∀ g : ↥G, ∃ γ ∈ Γ, ∃ h : ↥G, h.1 = γ * g.1 ∧ h ∈ F) ∧
      μ F < ⊤) ∧
  (∀ N : Subgroup (GL (Fin n) ℝ),
    N ≤ G →
    (∀ g ∈ G, ∀ h ∈ N, g * h * g⁻¹ ∈ N) →
    IsClosed (N : Set (GL (Fin n) ℝ)) →
    IsConnected (N : Set (GL (Fin n) ℝ)) →
    (∃ X ∈ lieAlgSet N, X ≠ 0) →
    (∃ Y ∈ lieAlgSet G, Y ∉ lieAlgSet N) →
    Dense {q : ↥G ⧸ N.subgroupOf G |
      ∃ γ ∈ Γ, ∃ h : ↥G, h.1 = γ ∧ QuotientGroup.mk h = q})

/-- The Riemannian symmetric space `X = G / K`. -/
abbrev SymSpace {n : ℕ} (G K : Subgroup (GL (Fin n) ℝ)) : Type :=
  ↥G ⧸ K.subgroupOf G

/-- The basepoint `o = 1 · K` of `G / K`. -/
def basePt {n : ℕ} (G K : Subgroup (GL (Fin n) ℝ)) : SymSpace G K :=
  QuotientGroup.mk (1 : ↥G)

/-- The locally symmetric space `M = Γ \ G / K`. -/
abbrev LocSymSpace {n : ℕ} (G K Γ : Subgroup (GL (Fin n) ℝ)) : Type :=
  Quotient (MulAction.orbitRel (Γ.subgroupOf G) (SymSpace G K))

/-- The Riemannian covering projection `G / K → Γ \ G / K`. -/
def proj {n : ℕ} (G K Γ : Subgroup (GL (Fin n) ℝ)) :
    SymSpace G K → LocSymSpace G K Γ :=
  Quotient.mk (MulAction.orbitRel (Γ.subgroupOf G) (SymSpace G K))

/-- The `G`-invariant Riemannian distance on `G / K` induced by the Cartan inner product
`-B(Y, θ Y)` on `𝔭`. -/
noncomputable def symDist {n : ℕ} (G K : Subgroup (GL (Fin n) ℝ))
    (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hlie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤)
    (θ : 𝔤 ≃ₗ[ℝ] 𝔤) (p q : SymSpace G K) : ℝ :=
  sInf {r : ℝ | ∃ (g : ↥G) (Y : 𝔤), θ Y = -Y ∧
    g • basePt G K = p ∧
    (∃ h : ↥G,
      (h.1 : Matrix (Fin n) (Fin n) ℝ) =
        (g.1 : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp Y.1 ∧
      h • basePt G K = q) ∧
    r = Real.sqrt (-killingForm 𝔤 hlie Y (θ Y))}

/-- The induced Riemannian quotient distance on `M = Γ \ G / K`. -/
noncomputable def locSymDist {n : ℕ} (G K Γ : Subgroup (GL (Fin n) ℝ))
    (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hlie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤)
    (θ : 𝔤 ≃ₗ[ℝ] 𝔤) (x y : LocSymSpace G K Γ) : ℝ :=
  sInf {r : ℝ | ∃ p q : SymSpace G K,
    proj G K Γ p = x ∧ proj G K Γ q = y ∧ r = symDist G K 𝔤 hlie θ p q}

/-- `M = Γ \ G / K` admits a global geodesic symmetry: an isometry of `M` fixing a point `x ∈ M`
and reversing every geodesic through `x`. -/
def AdmitsGlobalGeodesicSymmetry {n : ℕ} (G K Γ : Subgroup (GL (Fin n) ℝ))
    (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (hlie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤)
    (θ : 𝔤 ≃ₗ[ℝ] 𝔤) : Prop :=
  ∃ (x : LocSymSpace G K Γ) (f : LocSymSpace G K Γ ≃ LocSymSpace G K Γ),
    (∀ y z : LocSymSpace G K Γ,
      locSymDist G K Γ 𝔤 hlie θ (f y) (f z) = locSymDist G K Γ 𝔤 hlie θ y z) ∧
    f x = x ∧
    ∀ g : ↥G, proj G K Γ (g • basePt G K) = x →
      ∀ Y : 𝔤, θ Y = -Y → ∀ (t : ℝ) (h₁ h₂ : ↥G),
        (h₁.1 : Matrix (Fin n) (Fin n) ℝ) =
          (g.1 : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp (t • Y.1) →
        (h₂.1 : Matrix (Fin n) (Fin n) ℝ) =
          (g.1 : Matrix (Fin n) (Fin n) ℝ) * NormedSpace.exp ((-t) • Y.1) →
        f (proj G K Γ (h₁ • basePt G K)) = proj G K Γ (h₂ • basePt G K)

/-- Does every Riemannian locally symmetric space `M = Γ \ G / K` of real rank at least `2` with
`Γ < G` an irreducible lattice admit a global geodesic symmetry? -/
theorem main :
    ∀ (n : ℕ) (G K Γ : Subgroup (GL (Fin n) ℝ))
      (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
      (hlie : ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, X * Y - Y * X ∈ 𝔤)
      (θ : 𝔤 ≃ₗ[ℝ] 𝔤),
      IsClosed (G : Set (GL (Fin n) ℝ)) →
      IsConnected (G : Set (GL (Fin n) ℝ)) →
      (𝔤 : Set (Matrix (Fin n) (Fin n) ℝ)) = lieAlgSet G →
      IsCartanInvolution 𝔤 hlie θ →
      HasRealRankGeTwo 𝔤 θ →
      IsMaximalCompact G K 𝔤 θ →
      IsTorsionFreeIrreducibleLattice G Γ →
      AdmitsGlobalGeodesicSymmetry G K Γ 𝔤 hlie θ := by
  sorry

end OMA.S_mo_258916
