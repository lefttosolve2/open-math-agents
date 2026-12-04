import Mathlib

/-!
# Can we get fixed points sets of principal isotropy groups of orthogonal representations via iteration of involutions?

Source: https://mathoverflow.net/questions/65899
Credit: @bufoproover

Let a compact Lie group `G` act on a Euclidean space `V` by an orthogonal
representation, and fix a nontrivial principal isotropy subgroup `H`. Must
there always be a subgroup `L` of `H` that is a finitely iterated `ℤ₂`-extension
of the trivial group and has the same fixed point set as `H` in `V`?

Here `G` is a compact Hausdorff smooth real Lie group modeled on a
finite-dimensional real normed space without boundary, and `V` is a
finite-dimensional real inner product space. The representation is a jointly
continuous action by real-linear isometries; faithfulness is not required.
The subgroup `H` is principal if the stabilizer of every point in some open
dense subset of `V` is conjugate in `G` to `H`.

The inclusion `L ≤ H` need not be strict. An iterated extension is a subgroup
chain indexed by `0, …, n`, starting at the trivial subgroup and ending at `L`.
For each `0 ≤ i < n`, the subgroup at `i` has index two in the subgroup at
`i + 1`, so it is normal there and the quotient is cyclic of order two.
The case `n = 0` is allowed and gives the trivial subgroup. The fixed point
set of a subgroup consists of all vectors fixed by every element of that
subgroup.
-/

namespace OMA.S_mo_65899

open scoped Manifold ContDiff

def IsPrincipalIsotropy {G : Type*} [Group G] (V : Type*)
    [TopologicalSpace V] [MulAction G V] (H : Subgroup G) : Prop :=
  ∃ U : Set V, IsOpen U ∧ Dense U ∧
    ∀ v ∈ U, ∃ g : G, MulAction.stabilizer G v = H.map (MulAut.conj g).toMonoidHom

def IsIteratedZ2Extension {G : Type*} [Group G] (L : Subgroup G) : Prop :=
  ∃ (n : ℕ) (K : Fin (n + 1) → Subgroup G),
    K 0 = ⊥ ∧ K (Fin.last n) = L ∧
      ∀ i : Fin n, K i.castSucc ≤ K i.succ ∧ (K i.castSucc).relIndex (K i.succ) = 2

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
      [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [DistribMulAction G V] [SMulCommClass G ℝ V] [IsIsometricSMul G V]
      [ContinuousSMul G V] (H : Subgroup G),
      H ≠ ⊥ → IsPrincipalIsotropy V H →
        ∃ L : Subgroup G, L ≤ H ∧ IsIteratedZ2Extension L ∧
          MulAction.fixedPoints ↥L V = MulAction.fixedPoints ↥H V := by
  sorry

end OMA.S_mo_65899
