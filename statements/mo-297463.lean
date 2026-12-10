import Mathlib

/-!
# Maximal subgroups of infinite index and profinite completion

Source: https://mathoverflow.net/questions/297463
Credit: @moopmopper

The question (paraphrased). Let `G` be a finitely generated residually finite group, endowed with
the profinite topology, and let `Ĝ` be its profinite completion (so `G` embeds in `Ĝ`). Taking
closures `H ↦ H̄` sends closed subgroups of `G` to closed subgroups of `Ĝ`, and `K ↦ K ∩ G` goes
back. Suppose moreover that `G` is a `p`-group (so `Ĝ` is a pro-`p` group). Call a closed subgroup
of `G` (respectively of `Ĝ`) an MCI if it has infinite index and is maximal among the closed
subgroups of infinite index (not necessarily maximal among all proper closed subgroups).
Question 2 of the source: let `M < G` be an MCI. Is `M̄` an MCI of `Ĝ`?

Formalized here: Question 2, in the positive form asked, for every prime `p`, every finitely
generated residually finite `p`-group `G` and every MCI `M` of `G`. The source is mainly
interested in the first Grigorchuk group, but asks the question in this generality. Question 1
(whether the closure maps can be lattice isomorphisms) and Question 3 (whether `K ∩ G` is an MCI of
`G` for every MCI `K` of `Ĝ`) are not formalized.

Conventions:
* `Ĝ` is Mathlib's profinite completion `ProfiniteGrp.ProfiniteCompletion.completion`, the limit
  of the finite quotients `G ⧸ N` (`N` normal of finite index), with its profinite topology; the
  canonical map `G → Ĝ` is `etaFn`. It is injective because `G` is residually finite, and the
  closure of `M` in `Ĝ` is the closure of the image of `M` under this map.
* The profinite topology on `G` is the topology induced by `etaFn` (`profTop`); its open sets are
  the unions of cosets of normal subgroups of finite index, which is the usual profinite topology.
* Infinite index is `Subgroup.index = 0` (Mathlib's convention for subgroups of infinite index).
* `p`-group means Mathlib's `IsPGroup p G` (every element has order a power of `p`), with `p`
  prime; finitely generated is `Group.FG G`; residually finite is `Group.ResiduallyFinite G`.
* The groups live in `Type`.
-/

-- Credit: @moopmopper

namespace OMA.S_mo_297463

/-- The profinite completion `Ĝ` of `G`, as a type. -/
abbrev Comp (G : Type) [Group G] : Type :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of G)

/-- The profinite topology on `G`: the topology induced by the canonical map `G → Ĝ`. -/
def profTop (G : Type) [Group G] : TopologicalSpace G :=
  TopologicalSpace.induced (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G)) inferInstance

/-- `M` is an MCI of `G`: closed in the profinite topology, of infinite index, and maximal among
the closed subgroups of infinite index. -/
def IsMCI (G : Type) [Group G] (M : Subgroup G) : Prop :=
  @IsClosed G (profTop G) (M : Set G) ∧ M.index = 0 ∧
    ∀ H : Subgroup G, @IsClosed G (profTop G) (H : Set G) → H.index = 0 → M ≤ H → H = M

/-- `K` is an MCI of `Ĝ`: closed, of infinite index, and maximal among the closed subgroups of
infinite index. -/
def IsMCIhat (G : Type) [Group G] (K : Subgroup (Comp G)) : Prop :=
  IsClosed (K : Set (Comp G)) ∧ K.index = 0 ∧
    ∀ L : Subgroup (Comp G), IsClosed (L : Set (Comp G)) → L.index = 0 → K ≤ L → L = K

/-- Question 2 of the source, positive form: the closure in `Ĝ` of an MCI of a finitely generated
residually finite `p`-group `G` is an MCI of `Ĝ`. -/
theorem main : ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G], Group.FG G →
    Group.ResiduallyFinite G → IsPGroup p G → ∀ M : Subgroup G, IsMCI G M →
      ∃ K : Subgroup (Comp G),
        (K : Set (Comp G)) =
          closure (ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of G) '' (M : Set G)) ∧
        IsMCIhat G K := by
  sorry

end OMA.S_mo_297463
