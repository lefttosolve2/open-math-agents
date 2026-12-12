import Mathlib

/-!
# A compact normal cone model for Silva distributions

Source https://mathoverflow.net/questions/283672 (C. Dubussy).
Lozio

Here V is any finite dimensional real Euclidean space and O any nonempty
open convex set. We use the real scalar convention. For each nonempty
compact convex K inside O, take its full normal cone bundle, including
the zero section, and add one point at infinity. A geometric test on this
compactification is the normal jet along y = 0 of

    (x, ξ, y) ↦ exp ⟪ξ,x⟫ f(x + y).

The theorem characterizes Silva distributions by a representation
against an order zero functional on continuous sections there, or
equivalently a finite vector measure in dual jet coordinates. The jet
vanishes at infinity. No derivatives of a support function are used,
so K need not be smooth or strictly convex. The representation holds
on the entire projective limit, and testing the representation on
ordinary compactly supported smooth functions alone suffices. For
fixed K and order n, the same bound C works on both sides. If the
weight set can vary, one can always take K to be a polytope.
-/

namespace OMA.S_mo_283672

open Set TopologicalSpace Filter Topology
open scoped Distributions RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Pointwise form of the Silva bound for one derivative order.
Taking all ξ in K gives the weight exp(h_K(x)). The operator norm
of the total derivative is equivalent to the maximum over partials. -/
def Bound (K : Set V) (i : ℕ) (f : V → ℝ) (M : ℝ) : Prop :=
  ∀ ξ ∈ K, ∀ x : V, Real.exp ⟪ξ,x⟫ * ‖iteratedFDeriv ℝ i f x‖ ≤ M

def Body (O K : Set V) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ O

/-- The projective limit H(V,O) from the question. -/
noncomputable def H (O : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {f | (∀ i : ℕ, ContDiff ℝ i f) ∧
    ∀ K, Body O K → ∀ i, ∃ M, 0 ≤ M ∧ Bound K i f M}
  zero_mem' := by
    refine ⟨fun i => contDiff_zero_fun, fun K hK i => ⟨0,le_rfl,?_⟩⟩
    intro ξ hξ x
    simp [Pi.zero_def]
  add_mem' := by
    rintro f g ⟨hf,af⟩ ⟨hg,ag⟩
    refine ⟨fun i => (hf i).add (hg i), ?_⟩
    intro K hK i
    obtain ⟨A,hA,hfA⟩ := af K hK i
    obtain ⟨B,hB,hgB⟩ := ag K hK i
    refine ⟨A+B,add_nonneg hA hB,?_⟩
    intro ξ hξ x
    rw [iteratedFDeriv_add (hf i) (hg i), Pi.add_apply]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hfA ξ hξ x) (hgB ξ hξ x)
  smul_mem' := by
    rintro c f ⟨hf,af⟩
    refine ⟨fun i => (hf i).const_smul c, ?_⟩
    intro K hK i
    obtain ⟨A,hA,hfA⟩ := af K hK i
    refine ⟨‖c‖*A, mul_nonneg (norm_nonneg _) hA, ?_⟩
    intro ξ hξ x
    rw [iteratedFDeriv_const_smul_apply (hf i).contDiffAt, norm_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hfA ξ hξ x) (norm_nonneg _)

/-- The order, the compact convex weight set, and the positive radius
may vary independently in the projective limit. -/
abbrev Index (O : Set V) := {p : Set V × ℕ × ℝ // Body O p.1 ∧ 0 < p.2.2}

def ball (O : Set V) (p : Index O) : Set ↥(H O) :=
  {f | ∀ i ≤ p.val.2.1, Bound p.val.1 i f.val p.val.2.2}

/-- Zero-neighborhood filter for the projective limit topology.
Closed seminorm balls of positive radius generate the same filter as open balls. -/
def zeroFilter (O : Set V) : Filter ↥(H O) :=
  ⨅ p : Index O, 𝓟 (ball O p)

/-- A linear functional belongs to the dual iff it is continuous at zero. -/
def OnScale (O : Set V) (L : ↥(H O) →ₗ[ℝ] ℝ) : Prop :=
  Tendsto L (zeroFilter O) (𝓝 0)

abbrev Tests (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  𝓓((⊤ : Opens V), ℝ)

def Silva (O : Set V) (T : Tests V →L[ℝ] ℝ) : Prop :=
  ∃ L : ↥(H O) →ₗ[ℝ] ℝ, OnScale O L ∧
    ∀ f : Tests V, ∃ h : (f : V → ℝ) ∈ H O, T f = L ⟨f,h⟩

/-- A point x is an outer normal vector to K at the point ξ. -/
def normals (K : Set V) : Set (V × V) :=
  {p | p.2 ∈ K ∧ ∀ ξ ∈ K, ⟪ξ,p.1⟫ ≤ ⟪p.2,p.1⟫}

abbrev Sections (K : Set V) (n : ℕ) :=
  C(OnePoint ↥(normals K), (i : Fin (n+1)) → (V [×i.val]→L[ℝ] ℝ))

def Lift (K : Set V) (n : ℕ) (f : V → ℝ) (g : Sections K n) : Prop :=
  g OnePoint.infty = 0 ∧
  ∀ (p : ↥(normals K)) (i : Fin (n+1)),
    g p i = Real.exp ⟪p.val.2,p.val.1⟫ • iteratedFDeriv ℝ i.val f p.val.1

theorem main : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (O : Set V), IsOpen O → Convex ℝ O → O.Nonempty →
    (∀ K, Body O K → ∀ (n : ℕ) (C : ℝ), 0 ≤ C → ∀ L : ↥(H O) →ₗ[ℝ] ℝ,
      (∀ (f : ↥(H O)) (M : ℝ), 0 ≤ M → (∀ i ≤ n, Bound K i f.val M) → ‖L f‖ ≤ C*M) ↔
      ∃ U : Sections K n →L[ℝ] ℝ, (∀ g, ‖U g‖ ≤ C * ‖g‖) ∧
        ∀ f : ↥(H O), ∃ g, Lift K n f.val g ∧ L f = U g) ∧
    (∀ L : ↥(H O) →ₗ[ℝ] ℝ, OnScale O L ↔
      ∃ K, Body O K ∧ (∃ s : Finset V, K = convexHull ℝ (s : Set V)) ∧
        ∃ (n : ℕ) (U : Sections K n →L[ℝ] ℝ),
        ∀ f : ↥(H O), ∃ g, Lift K n f.val g ∧ L f = U g) ∧
    (∀ T : Tests V →L[ℝ] ℝ, Silva O T ↔
      ∃ K, Body O K ∧ (∃ s : Finset V, K = convexHull ℝ (s : Set V)) ∧
        ∃ (n : ℕ) (U : Sections K n →L[ℝ] ℝ),
        ∀ f : Tests V, ∃ g, Lift K n f g ∧ T f = U g) := by
  sorry

end OMA.S_mo_283672
