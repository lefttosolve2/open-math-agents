import Mathlib

/-!
# Does every locally convex space with a Schauder basis have the approximation property?

Source: https://mathoverflow.net/questions/348277 (MathOverflow question posed by Christian,
tagged fa.functional-analysis, locally-convex-spaces). Listed on the desk as
https://lefttosolve.com/p/mo-348277

The source's main question: "Is there a locally convex space with a Schauder basis but without
the approximation property?" Its title asks whether every locally convex space with a Schauder
basis has the approximation property (AP). The source remarks that every Banach space with a
Schauder basis has the AP and that every Fréchet space with a Schauder basis has it.

Which part is stated. `main` states the yes/no question of the title in its universal reading:
for every (Hausdorff) locally convex space `E` over `𝕜 ∈ {ℝ, ℂ}` (`RCLike 𝕜`) that has a
Schauder basis, `E` has the approximation property. A proof answers the question yes; a
counterexample (a locally convex space with a Schauder basis without the AP) refutes it. The
source's remark about barrelled spaces is not part of the statement. (The two comments under the
question point to Köthe, Topological Vector Spaces II, §43, and to Litvinov, arXiv:1108.1721,
which shows that a space with a Schauder basis has a bounded approximation property and that
barrelled spaces with it have the AP; neither settles the general question.)

Conventions.
- Locally convex spaces are as in Mathlib (`LocallyConvexSpace ℝ E`): `E` is a real
  topological vector space with a neighbourhood base of convex sets. For a complex space
  `E` (`Module 𝕜 E` with `IsScalarTower ℝ 𝕜 E`), convexity refers to the underlying real
  structure, which is the standard meaning. Real spaces are the case `𝕜 = ℝ`.
- Topological vector spaces are Hausdorff (`T2Space E`), the standard convention for
  locally convex spaces in this setting, with continuous scalar multiplication.
- `E` is presented with its canonical uniform structure (`UniformSpace E` with
  `IsUniformAddGroup E`), which is how Mathlib speaks of precompact sets in a topological
  vector space. Every topological vector space carries exactly one such uniformity
  compatible with its topology (`uniformity_eq_comap_nhds_zero`), so no generality is lost.
- A Schauder basis of `E` is a sequence `e : ℕ → E` with continuous coordinate functionals
  `f n : E →L[𝕜] 𝕜` such that `f m (e n) = δ_{mn}` and every `x` is the limit of its partial
  sums `∑_{n < N} f n x • e n` (as in Mathlib's `GeneralSchauderBasis`, which is only given for
  normed spaces). Uniqueness of the expansion follows from biorthogonality and continuity.
- The approximation property is Grothendieck's: the identity of `E` lies in the closure of the
  continuous finite-rank operators for the topology of uniform convergence on precompact sets
  (as in Schaefer, Topological Vector Spaces, III.9, and in Litvinov, arXiv:1108.1721, §3.1).
  Spelled out: for every precompact (`TotallyBounded`) `K ⊆ E` and every neighbourhood `U`
  of `0` there is a continuous finite-rank operator `T : E → E` with `x - T x ∈ U` for all
  `x ∈ K`. Here `TotallyBounded` is the usual vector-space notion of precompactness: for every
  neighbourhood `V` of `0`, `K` is covered by finitely many translates of `V`
  (`totallyBounded_iff_subset_finite_iUnion_nhds_zero`). For quasi-complete spaces this is the
  same as approximating on compact sets; in general it asks for more, and the source asks about
  arbitrary locally convex spaces, so precompact sets are used.
-/

namespace OMA.S_mo_348277

open Filter Topology

/-- `e` is a Schauder basis of the topological vector space `E` over `𝕜`: there are continuous
coordinate functionals `f n : E →L[𝕜] 𝕜` with `f m (e n) = δ_{mn}` such that every `x : E` is
the limit of its partial sums `∑_{n < N} f n x • e n`. -/
def IsSchauderBasis (𝕜 E : Type) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    (e : ℕ → E) : Prop :=
  ∃ f : ℕ → E →L[𝕜] 𝕜,
    (∀ m n : ℕ, f m (e n) = if m = n then 1 else 0) ∧
    ∀ x : E, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n x • e n) atTop (𝓝 x)

/-- The approximation property of `E` over `𝕜`: for every precompact (totally bounded)
`K ⊆ E` and every neighbourhood `U` of `0` there is a continuous finite-rank linear operator
`T : E → E` with `x - T x ∈ U` for all `x ∈ K`, i.e. the identity is a limit of continuous
finite-rank operators uniformly on precompact sets. -/
def HasApproximationProperty (𝕜 E : Type) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] : Prop :=
  ∀ K : Set E, TotallyBounded K → ∀ U ∈ 𝓝 (0 : E),
    ∃ T : E →L[𝕜] E, FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) ∧
      ∀ x ∈ K, x - T x ∈ U

/-- Every Hausdorff locally convex topological vector space `E` over `𝕜 ∈ {ℝ, ℂ}` that has a
Schauder basis has the approximation property. -/
theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (E : Type) [AddCommGroup E] [Module ℝ E] [Module 𝕜 E]
      [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
      [ContinuousSMul 𝕜 E] [T2Space E] [LocallyConvexSpace ℝ E],
      (∃ e : ℕ → E, IsSchauderBasis 𝕜 E e) → HasApproximationProperty 𝕜 E := by
  sorry

end OMA.S_mo_348277
