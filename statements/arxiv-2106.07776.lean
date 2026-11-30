import Mathlib

/-!
# The center of the iterated wreath product `S₂ ≀ S₂ ≀ ⋯ ≀ S₂`

Source: https://arxiv.org/abs/2106.07776 (Mee Seong Im, Can Ozan Oğuz, *Natural transformations
between induction and restriction on iterated wreath product of symmetric group of order 2*,
Lemma 3.6)

> The center of $\mathsf{A}_n$ is
> $Z(\mathsf{A}_n) = \{\mathrm{id}, (1,2)(3,4)\cdots(2^n-1,2^n)\}$.

Here (Section 2 of the paper) $\mathsf{A}_n = S_2 \wr \cdots \wr S_2$ is identified with the
automorphism group of the complete binary tree $T_n$ of height $n$, acting faithfully on its
$2^n$ leaves, which are labelled $1, 2, \dots, 2^n$.

What is stated: the lemma for every `n ≥ 1` (written `n + 1`, `n : ℕ`); for `n = 0` the group is
trivial and the displayed permutation is not defined. The center of `A (n + 1)`, viewed inside
the permutations of the leaves, is exactly `{1, flipLast n}`.

Conventions: the leaves of the complete binary tree of height `N` are the words
`x : Fin N → Bool`; coordinate `i` records which child is taken at level `i + 1`, so the vertices
at level `k` are the prefixes of length `k`, and two leaves have the same ancestor at level `k`
iff they agree on all coordinates `i < k`. A tree automorphism fixes the root and preserves
levels, so it is determined by the permutation it induces on the leaves, and a permutation `σ`
of the leaves comes from a tree automorphism iff for every `k` it preserves (in both directions)
the relation of having the same ancestor at level `k`. This is the subgroup `A N`. With the
labelling `x ↦ 1 + ∑ᵢ [x i] 2^(N-1-i)` (left-to-right order of the leaves) the pairs `2m - 1, 2m`
are the pairs of leaves differing only in the last coordinate `Fin.last n` (here `N = n + 1`),
so `(1,2)(3,4)⋯(2^N - 1, 2^N)` is `flipLast n`, which negates the last coordinate. The center is
Mathlib's `Subgroup.center`, mapped into `Equiv.Perm (Fin N → Bool)` by the inclusion.
-/

namespace OMA.S_arxiv_2106_07776

/-- The leaf permutations of the complete binary tree of height `N` induced by tree
automorphisms: those preserving, for every level `k`, the relation of agreeing on the first `k`
coordinates. -/
def A (N : ℕ) : Subgroup (Equiv.Perm (Fin N → Bool)) where
  carrier := {σ | ∀ (k : ℕ) (x y : Fin N → Bool),
    (∀ i : Fin N, (i : ℕ) < k → σ x i = σ y i) ↔ (∀ i : Fin N, (i : ℕ) < k → x i = y i)}
  mul_mem' := by
    intro σ τ hσ hτ k x y
    exact (hσ k (τ x) (τ y)).trans (hτ k x y)
  one_mem' := by
    intro k x y
    exact Iff.rfl
  inv_mem' := by
    intro σ hσ k x y
    have h := hσ k (σ⁻¹ x) (σ⁻¹ y)
    rw [show σ (σ⁻¹ x) = x by simp, show σ (σ⁻¹ y) = y by simp] at h
    exact h.symm

/-- The swap of the two children of every vertex at level `n`: it negates the last coordinate of
a leaf of the tree of height `n + 1`, i.e. it is `(1,2)(3,4)⋯(2^(n+1) - 1, 2^(n+1))`. -/
def flipLast (n : ℕ) : Equiv.Perm (Fin (n + 1) → Bool) :=
  Function.Involutive.toPerm (fun x i => if i = Fin.last n then !x i else x i) (by
    intro x
    funext i
    by_cases h : i = Fin.last n <;> simp [h])

theorem main : ∀ n : ℕ,
    (((Subgroup.center (A (n + 1))).map (A (n + 1)).subtype : Subgroup _) :
      Set (Equiv.Perm (Fin (n + 1) → Bool))) = {1, flipLast n} := by
  sorry

end OMA.S_arxiv_2106_07776
