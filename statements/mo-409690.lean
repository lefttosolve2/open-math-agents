import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Rat

/-!
# MathOverflow 409690: Exactness of a term after taking Pontryagin dual (Poitou-Tate duality)

Source: https://mathoverflow.net/questions/409690
Title: Exactness of a term after taking Pontryagin dual: a step in the proof of Poitou-Tate duality

In the proof of Poitou-Tate duality (David Harari, Galois Cohomology and Class Field Theory),
one has an exact sequence `0 -> ker f -> H -> P` where `H = H^1(G_S, M')` is discrete,
`P = P^1_S(k, M')` is a Hausdorff locally profinite abelian group (a restricted product of
finite discrete groups, hence possessing a compact open subgroup whose open subgroups separate
points), and the image `f(H)` is discrete in `P`.

Taking Pontryagin duals `G^* = Hom_cont(G, Q/Z)` (with `Q/Z` discrete) yields a complex
`P^* -> H^* -> (ker f)^* -> 0`. We formalize and prove:
1. Right exactness at `(ker f)^*`: every homomorphism `ker f ->+ Q/Z` extends to `H ->+ Q/Z`.
2. Exactness at the middle term `H^*`: a character `phi : H ->+ Q/Z` vanishes on `ker f`
   if and only if it factors through a continuous character `psi : P ->+ Q/Z`.
3. Cokernel isomorphism: any exact sequence `P^* -> H^* -> C -> 0` (such as with
   `C = Sha^2_S(k, M)`) induces a canonical additive isomorphism `C ≃+ (ker f)^*`.
4. Topology on `Q/Z`: when `P` has bounded exponent `n > 0` (as when the Galois module `M`
   is finite), continuity of a homomorphism `P ->+ Q/Z` with respect to the discrete topology
   on `Q/Z` is equivalent to continuity with respect to the Euclidean quotient topology on
   `Q/Z = AddCircle (1 : Q)`.
-/

namespace OMA.S_mo_409690

/-- The rational circle `Q / Z`, carrying its standard Euclidean quotient topology. -/
abbrev QModZ : Type := AddCircle (1 : ℚ)

/-- Continuous homomorphisms from a topological abelian group `G` into discrete `Q / Z`. -/
structure ContChar (G : Type) [AddCommGroup G] [TopologicalSpace G] where
  toHom : G →+ QModZ
  continuous_toHom : @Continuous G QModZ _ ⊥ toHom

/-- A topological abelian group has a compact open subgroup whose open subgroups separate points
(locally profinite / non-archimedean locally compact abelian group). -/
def HasCompactOpenProfiniteSubgroup (P : Type) [AddCommGroup P] [TopologicalSpace P] : Prop :=
  ∃ U : AddSubgroup P,
    IsOpen (U : Set P) ∧
    IsCompact (U : Set P) ∧
    ∀ x ∈ U, x ≠ 0 → ∃ V : AddSubgroup P, IsOpen (V : Set P) ∧ x ∉ V

/-- Exactness of the Pontryagin dual sequence `P^* -> H^* -> (ker f)^* -> 0`, the resulting
canonical cokernel isomorphism `C ≃+ (ker f)^*`, and equivalence of discrete vs. Euclidean
topologies on `Q / Z` for bounded-exponent groups. -/
theorem main :
    ∀ {H P : Type} [AddCommGroup H] [AddCommGroup P]
      [TopologicalSpace P] [IsTopologicalAddGroup P] [T2Space P],
      HasCompactOpenProfiniteSubgroup P →
      ∀ (f : H →+ P), DiscreteTopology (Set.range f) →
      (∀ χ : f.ker →+ QModZ, ∃ φ : H →+ QModZ, φ.comp f.ker.subtype = χ) ∧
      (∀ φ : H →+ QModZ,
        φ.comp f.ker.subtype = 0 ↔ ∃ ψ : ContChar P, ψ.toHom.comp f = φ) ∧
      (∀ (C : Type) [AddCommGroup C] (g : (H →+ QModZ) →+ C),
        Function.Surjective g →
        (∀ φ : H →+ QModZ, g φ = 0 ↔ ∃ ψ : ContChar P, ψ.toHom.comp f = φ) →
        ∃ e : C ≃+ (f.ker →+ QModZ), ∀ φ : H →+ QModZ, e (g φ) = φ.comp f.ker.subtype) ∧
      (∀ (n : ℕ), 0 < n → (∀ p : P, n • p = 0) →
        ∀ ψ : P →+ QModZ, @Continuous P QModZ _ ⊥ ψ ↔ Continuous ψ) := by
  sorry

end OMA.S_mo_409690
