import Mathlib

/-!
# Is the increasing union of disk bundles a disk bundle?

Source: https://mathoverflow.net/questions/251228
Credit: @SirMacke

Setup (source): `B` is a `C^r` `n`-manifold (`r ≥ 1`), `M` a closed `k`-dimensional `C^r`
submanifold of `B`, and `p : B → M` a `C^r` retraction which is a submersion. There is an
increasing sequence of open neighbourhoods `M ⊆ U₁ ⊆ U₂ ⊆ ⋯` such that
* `p|_{Uᵢ} : Uᵢ → M` is a `C^r` fiber bundle with fiber `D^{n-k}`, the open unit ball of
  `ℝ^{n-k}`;
* for all `i, j` there is a fiber-preserving `C^r` diffeomorphism `h_{ij} : Uᵢ → Uⱼ`
  (`p ∘ h_{ij} = p` on `Uᵢ`).

Question: is `p : B → M` a `C^r` fiber bundle with fiber `D^{n-k}`, and for every `i` is there a
fiber-preserving `C^r` diffeomorphism `Uᵢ → B`? We state the affirmative answer to both.

Formalization choices:
* Manifolds are modelled on `EuclideanSpace ℝ (Fin _)`, Hausdorff and second countable (the usual
  convention for manifolds). The smoothness class is `r : ℕ∞` with `1 ≤ r` (so `r = ∞` is allowed).
* The submanifold `M` is given as an abstract `C^r` `k`-manifold together with a `C^r` map
  `ι : M → B` satisfying `p ∘ ι = id`. Then `ι` is an injective immersion and a homeomorphism onto
  its image `{b | ι (p b) = b}`, which is closed since `B` is Hausdorff; so `ι` identifies `M` with a
  closed embedded `C^r` submanifold of `B`, and `p` is a retraction onto it. We read "closed
  submanifold" as "closed as a subset" (embedded submanifold that is a closed subset).
* The title ("increasing union") means `B = ⋃ i, U i`; the body leaves it implicit. We include it
  as a hypothesis (without it the answer is trivially no, e.g. `B = M × (ℝ \ {5})`).
* "`C^r` fiber bundle with fiber `D`" over an open set `U ⊆ B` is spelled out: every point of `M`
  has an open neighbourhood `V` and a `C^r` diffeomorphism `U ∩ p⁻¹ V ≃ V × D` commuting with the
  projections to `M`.
* A fiber-preserving `C^r` diffeomorphism `U → U'` between open subsets of `B` is a map `h : B → B`
  that is `C^r` on `U`, maps `U` bijectively onto `U'` with a `C^r` inverse on `U'`, and satisfies
  `p ∘ h = p` on `U`.
-/

open Set Manifold
open scoped ContDiff

namespace OMA.S_mo_251228

/-- `p` restricted to the open set `U` is a `C^r` fiber bundle over `M` whose fiber is the open
unit ball of `ℝ^d`: local trivializations `U ∩ p⁻¹ V ≃ V × D` that are `C^r` diffeomorphisms
commuting with the projections. -/
def IsBallBundleOn {n k : ℕ} (d : ℕ) (r : ℕ∞)
    {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
    (p : B → M) (U : Set B) : Prop :=
  ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧
    ∃ φ : B → M × EuclideanSpace ℝ (Fin d), ∃ ψ : M × EuclideanSpace ℝ (Fin d) → B,
      MapsTo φ (U ∩ p ⁻¹' V) (V ×ˢ Metric.ball 0 1) ∧
      MapsTo ψ (V ×ˢ Metric.ball 0 1) (U ∩ p ⁻¹' V) ∧
      (∀ b ∈ U ∩ p ⁻¹' V, ψ (φ b) = b) ∧
      (∀ y ∈ V ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, φ (ψ y) = y) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin k)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) r φ
        (U ∩ p ⁻¹' V) ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin k)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ψ (V ×ˢ Metric.ball 0 1) ∧
      ∀ b ∈ U ∩ p ⁻¹' V, (φ b).1 = p b

/-- There is a fiber-preserving (`p ∘ h = p`) `C^r` diffeomorphism from the open set `U` onto the
open set `U'`. -/
def FiberDiffeo {n : ℕ} (r : ℕ∞)
    {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
    {M : Type*} (p : B → M) (U U' : Set B) : Prop :=
  ∃ h g : B → B, MapsTo h U U' ∧ MapsTo g U' U ∧ InvOn g h U U' ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r h U ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r g U' ∧
    ∀ b ∈ U, p (h b) = p b

theorem main :
    ∀ (n k : ℕ) (r : ℕ∞), 1 ≤ r → k ≤ n →
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) B]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r B]
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanSpace ℝ (Fin k)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) r M]
      (ι : M → B) (p : B → M),
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r ι →
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) r p →
      IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) r p →
      (∀ x, p (ι x) = x) →
      ∀ U : ℕ → Set B, Monotone U → (∀ i, IsOpen (U i)) → (∀ i, range ι ⊆ U i) →
        (⋃ i, U i) = univ →
        (∀ i, IsBallBundleOn (n := n) (k := k) (n - k) r p (U i)) →
        (∀ i j, FiberDiffeo (n := n) r p (U i) (U j)) →
        IsBallBundleOn (n := n) (k := k) (n - k) r p univ ∧
          ∀ i, FiberDiffeo (n := n) r p (U i) univ := by
  sorry

end OMA.S_mo_251228
