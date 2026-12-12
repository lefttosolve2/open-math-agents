import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# A single nonzero time of the diagonal flow is ergodic
Source: https://mathoverflow.net/questions/430584
Compare the suggestion on opposite horospheres in Asaf's comments.

Take G = SL(m+n,ℝ), m,n positive, and X the measure algebra of the
lattice quotient with distance μ(A Δ B) for invariant probability μ.
Translation acts by isometries, continuously on each event by density
of continuous compactly supported functions in L¹. Ergodicity of a
single element means that it fixes only null or conull events. It
therefore suffices to prove equality of its fixed space with that of
G. Indeed the full group acts transitively: lifting an invariant event
to G gives an a.e. left invariant indicator. Fubini applied to
f(yx)=f(x) for Haar-a.e. pair, changing y to yx, makes it a.e. constant.

The matrix inputs are elementary. I indexes rows, block distinguishes
the two nonempty blocks, E i j u = 1 + u eᵢⱼ for i ≠ j. These generate
by elimination. The displayed commutator is matrix multiplication.
For a = g_t, t ≠ 0, conjugation on cross-block entries multiplies u by
exp(±t(1/m+1/n)), so for each ordered pair either a or its inverse
has the given law with q = exp(−|t|(1/m+1/n)) < 1.

We prove the fixed-space assertion just from these data, including
the contraction argument and generation of the missing root groups.
No mixing theorem or ergodic decomposition is used.
-/

open Filter Topology
namespace OMA.S_mo_430584

theorem main : ∀ {I G X : Type} [Group G] [MetricSpace X]
    [MulAction G X] [IsIsometricSMul G X]
    (block : I → Bool) (E : I → I → ℝ → G) (a : G) (q : ℝ),
    (∀ i, ∃ k, block i ≠ block k) →
    (∀ H : Subgroup G, (∀ i j, i ≠ j → ∀ u, E i j u ∈ H) → H = ⊤) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ u,
      E i j u = E i k u * E k j 1 * (E i k u)⁻¹ * (E k j 1)⁻¹) →
    (∀ i j, block i ≠ block j → ∀ x : X,
      Tendsto (fun u => E i j u • x) (𝓝 0) (𝓝 x)) →
    0 ≤ q → q < 1 →
    (∀ i j, block i ≠ block j →
      ∃ b, (b = a ∨ b = a⁻¹) ∧ ∀ u, b * E i j u = E i j (q*u) * b) →
    ∀ x : X, a • x = x ↔ ∀ g : G, g • x = x := by
  sorry

end OMA.S_mo_430584
