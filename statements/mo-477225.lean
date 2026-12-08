import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.KrullDimension

/-!
# Non-proper intersection between divisors on `ℙ¹`-bundle of Hirzebruch surfaces

Source: https://mathoverflow.net/questions/477225

Over an algebraically closed field `K`, let `𝔽₁ = ℙ(𝒪 ⊕ 𝒪(-1))` be the first Hirzebruch
surface with zero section `C₀` (self-intersection `-1`) and infinity section `C_∞`
(self-intersection `+1`, with `dim H⁰(𝔽₁, 𝒪(2 C_∞)) = 6`). Let
`f : X = ℙ(𝒪 ⊕ 𝒪(-2 C_∞)) → 𝔽₁` be the associated `ℙ¹`-bundle with zero section `ξ` and
infinity section `D` (normal bundle `𝒪(2 C_∞)`, `dim H⁰(X, 𝒪_X(D)) = 7`).

We formalize the claim asked in the post: `f^* C₀` fails to intersect all general elements
of the complete linear system `|D|` properly (that is, there is no nonempty Zariski-open
subset of `|D|` whose members all intersect `f^* C₀` properly in pure dimension `1`).
-/

namespace OMA.S_mo_477225

/-- Cox coordinate space `(K² \ {0})²` of the Hirzebruch surface `𝔽₁ = ℙ(𝒪 ⊕ 𝒪(-1))`,
with base coordinates `(u₀, u₁)` and fiber coordinates `(v₀, v₁)`. -/
def F1Coords (K : Type*) [Field K] : Type _ :=
  {p : (Fin 2 → K) × (Fin 2 → K) // p.1 ≠ 0 ∧ p.2 ≠ 0}

/-- Torus `(Kˣ)²`-equivalence on `F1Coords K` with weights `(1, 0)` on `u₀, u₁`,
`(0, 1)` on `v₀`, and `(1, 1)` on `v₁`. -/
def F1Rel (K : Type*) [Field K] (p q : F1Coords K) : Prop :=
  ∃ a b : Kˣ,
    q.1.1 0 = (a : K) * p.1.1 0 ∧
    q.1.1 1 = (a : K) * p.1.1 1 ∧
    q.1.2 0 = (b : K) * p.1.2 0 ∧
    q.1.2 1 = (a : K) * (b : K) * p.1.2 1

/-- The first Hirzebruch surface `𝔽₁ = ℙ(𝒪 ⊕ 𝒪(-1))` over `K`. -/
def HirzebruchF1 (K : Type*) [Field K] : Type _ :=
  Quot (F1Rel K)

/-- The zero section `C₀ = {v₀ = 0}` (with normal bundle `𝒪(-1)`) on `𝔽₁`. -/
def zeroSectionC0 (K : Type*) [Field K] : Set (HirzebruchF1 K) :=
  {y | ∃ p : F1Coords K, Quot.mk (F1Rel K) p = y ∧ p.1.2 0 = 0}

/-- Cox coordinate space `(K² \ {0})³` of the threefold `X = ℙ_{𝔽₁}(𝒪 ⊕ 𝒪(-2 C_∞))`,
with coordinates `((u₀, u₁), (v₀, v₁), (w₀, w₁))`. -/
def BundleXCoords (K : Type*) [Field K] : Type _ :=
  {p : (Fin 2 → K) × (Fin 2 → K) × (Fin 2 → K) //
    p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0}

/-- Torus `(Kˣ)³`-equivalence on `BundleXCoords K` with weights `(1, 0, 0)` on `u₀, u₁`,
`(0, 1, 0)` on `v₀`, `(1, 1, 0)` on `v₁`, `(0, 0, 1)` on `w₀` (cutting out the zero section
`ξ`), and `(2, 2, 1)` on `w₁` (cutting out the infinity section `D`, so that
`𝒩_{D/X} ≅ 𝒪_{𝔽₁}(2 C_∞)`). -/
def BundleXRel (K : Type*) [Field K] (p q : BundleXCoords K) : Prop :=
  ∃ a b c : Kˣ,
    q.1.1 0 = (a : K) * p.1.1 0 ∧
    q.1.1 1 = (a : K) * p.1.1 1 ∧
    q.1.2.1 0 = (b : K) * p.1.2.1 0 ∧
    q.1.2.1 1 = (a : K) * (b : K) * p.1.2.1 1 ∧
    q.1.2.2 0 = (c : K) * p.1.2.2 0 ∧
    q.1.2.2 1 = (a : K) ^ 2 * (b : K) ^ 2 * (c : K) * p.1.2.2 1

/-- The smooth complete threefold `X = ℙ_{𝔽₁}(𝒪 ⊕ 𝒪(-2 C_∞))` over `K`. -/
def BundleX (K : Type*) [Field K] : Type _ :=
  Quot (BundleXRel K)

/-- The `ℙ¹`-bundle projection `f : X → 𝔽₁`. -/
def bundleProj {K : Type*} [Field K] : BundleX K → HirzebruchF1 K :=
  Quot.lift
    (fun p : BundleXCoords K => Quot.mk (F1Rel K) ⟨(p.1.1, p.1.2.1), ⟨p.2.1, p.2.2.1⟩⟩)
    (fun _ _ ⟨a, b, _, hu0, hu1, hv0, hv1, _, _⟩ =>
      Quot.sound ⟨a, b, hu0, hu1, hv0, hv1⟩)

/-- The pullback divisor `f^* C₀ ⊆ X` of the zero section `C₀` on `𝔽₁`. -/
def pullbackC0 (K : Type*) [Field K] : Set (BundleX K) :=
  bundleProj ⁻¹' zeroSectionC0 K

/-- Evaluation vector `(u₀, u₁, v₀, v₁, w₀, w₁) : Fin 6 → K` of a Cox coordinate tuple. -/
def coxVec {K : Type*} [Field K] (p : BundleXCoords K) : Fin 6 → K
  | 0 => p.1.1 0
  | 1 => p.1.1 1
  | 2 => p.1.2.1 0
  | 3 => p.1.2.1 1
  | 4 => p.1.2.2 0
  | 5 => p.1.2.2 1

/-- A polynomial in `K[u₀, u₁, v₀, v₁, w₀, w₁]` is trihomogeneous of Cox tridegree `(d₁, d₂, d₃)`
with respect to the `(Kˣ)³`-weights of `X`. -/
def IsTrihomogeneous {K : Type*} [Field K] (d₁ d₂ d₃ : ℕ)
    (F : MvPolynomial (Fin 6) K) : Prop :=
  ∀ m : Fin 6 →₀ ℕ, F.coeff m ≠ 0 →
    m 0 + m 1 + m 3 + 2 * m 5 = d₁ ∧
    m 2 + m 3 + 2 * m 5 = d₂ ∧
    m 4 + m 5 = d₃

/-- The zero locus `V(F) ⊆ X` of a trihomogeneous polynomial `F` in the Cox ring of `X`. -/
def coxZeroLocus {K : Type*} [Field K] (F : MvPolynomial (Fin 6) K) : Set (BundleX K) :=
  {x | ∃ p : BundleXCoords K, Quot.mk (BundleXRel K) p = x ∧
    MvPolynomial.eval (coxVec p) F = 0}

/-- The Zariski topology on `X = BundleX K`, whose basic open sets are complements of zero
loci of trihomogeneous elements of the Cox ring. -/
instance instTopologicalSpaceBundleX (K : Type*) [Field K] :
    TopologicalSpace (BundleX K) :=
  TopologicalSpace.generateFrom
    {U | ∃ (d₁ d₂ d₃ : ℕ) (F : MvPolynomial (Fin 6) K),
      IsTrihomogeneous d₁ d₂ d₃ F ∧ U = (coxZeroLocus F)ᶜ}

/-- The space `H⁰(X, 𝒪_X(D))` of global sections of `𝒪_X(D)` (Cox tridegree `(2, 2, 1)`,
matching the tridegree of the infinity section `D = V(w₁)`). -/
def GlobalSectionsD (K : Type*) [Field K] : Submodule K (MvPolynomial (Fin 6) K) where
  carrier := {F | IsTrihomogeneous 2 2 1 F}
  zero_mem' m hm := False.elim (hm (MvPolynomial.coeff_zero m))
  add_mem' {F G} hF hG m hm :=
    Or.elim (not_and_or.mp fun h : F.coeff m = 0 ∧ G.coeff m = 0 =>
      hm ((MvPolynomial.coeff_add m F G).trans ((congrArg₂ (· + ·) h.1 h.2).trans (add_zero 0))))
      (hF m) (hG m)
  smul_mem' c {F} hF m hm :=
    hF m fun h0 => hm ((MvPolynomial.coeff_smul m c F).trans
      ((congrArg (c • ·) h0).trans (smul_zero c)))

/-- The complete linear system `|D| = ℙ(H⁰(X, 𝒪_X(D)))` of effective divisors linearly
equivalent to the infinity section `D`. -/
abbrev LinearSystemD (K : Type*) [Field K] : Type _ :=
  Projectivization K (GlobalSectionsD K)

/-- The support `V(s) ⊆ X` of a divisor `D' = [s] ∈ |D|`. -/
noncomputable def divisorSupport {K : Type*} [Field K] (D' : LinearSystemD K) :
    Set (BundleX K) :=
  coxZeroLocus D'.rep.1

/-- Coordinate-free homogeneous polynomial functions of degree `d` on a `K`-vector space `V`. -/
def IsHomogeneousPoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (d : ℕ) (P : V → K) : Prop :=
  ∃ (n : ℕ) (G : MvPolynomial (Fin n) K) (ℓ : Fin n → V →ₗ[K] K),
    (∀ m : Fin n →₀ ℕ, G.coeff m ≠ 0 → (∑ i : Fin n, m i) = d) ∧
      ∀ v : V, P v = MvPolynomial.eval (fun i => ℓ i v) G

/-- The Zariski topology on the projective space `|D| = LinearSystemD K`. -/
instance instTopologicalSpaceLinearSystemD (K : Type*) [Field K] :
    TopologicalSpace (LinearSystemD K) :=
  TopologicalSpace.generateFrom
    {U | ∃ (d : ℕ) (P : GlobalSectionsD K → K),
      IsHomogeneousPoly d P ∧ U = {D' : LinearSystemD K | P D'.rep ≠ 0}}

/-- Two divisors with supports `Y` and `Z` on the smooth complete threefold `X` intersect
properly if every irreducible component of `Y ∩ Z` (in the subspace Zariski topology) has
Krull dimension `1` (codimension `2 = 1 + 1` in `X`). -/
def IntersectsProperly {K : Type*} [Field K] (Y Z : Set (BundleX K)) : Prop :=
  ∀ W : Set ↥(Y ∩ Z), W ∈ irreducibleComponents ↥(Y ∩ Z) →
    topologicalKrullDim W = 1

theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K],
      ¬ ∃ U : Set (LinearSystemD K),
          IsOpen U ∧ U.Nonempty ∧
            ∀ D' ∈ U, IntersectsProperly (pullbackC0 K) (divisorSupport D') := by
  sorry

end OMA.S_mo_477225
