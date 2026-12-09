import Mathlib

/-!
# A255517: Growth of rooted identity trees with coloured non-root nodes
Source: https://oeis.org/A255517 (comment of Vaclav Kotesovec, Feb 24 2015)

QUESTION (in your own words): A(n,k) counts rooted identity trees with n nodes whose non-root nodes
are coloured with k colours, up to isomorphism; a coloured rooted tree is an identity tree when its
only root-fixing, colour-preserving automorphism is the identity. The entry tabulates
lim_{n -> infinity} A(n,k)^(1/n) for k = 1, ..., 10 and k = 100, and states:
Conjecture: For big k the limit asymptotically approaches k*exp(1).

ANSWER: true. For every k >= 1 the limit lambda_k = lim_n A(n,k)^(1/n) exists, and
lambda_k / (k e) -> 1 as k -> infinity, that is lambda_k ~ k e.
The statement interprets "asymptotically" as convergence of the ratio. In the table,
k e − lambda_k is about 0.184 at both k = 10 and k = 100.

HOW THE LEAN STATEMENT ENCODES IT: a rooted tree with n + 1 nodes is presented on the node set
`Option (Fin n)`: the root is `none`, the other nodes are `some v`. Each non-root node `v` has a parent
`parent v` (`none` is the root) and a colour `color v : Fin k`, and repeatedly passing to the parent
leads from every node to the root; this is exactly a rooted tree (every rooted tree with n + 1 nodes
has such a presentation). An isomorphism `e` from `s` to `t` is a bijection of the non-root nodes
(the root stays fixed) that carries the parent of `v` to the parent of `e v` and keeps colours; for
rooted trees this is the same as a root-fixing, colour-preserving graph isomorphism. `IsRigid`: the
only automorphism is the identity. `A N k` is the number of isomorphism classes of rigid trees with
`N` nodes (`Nat.card` of the quotient of the rigid presentations by isomorphism), and `A 0 k = 0`
as in the entry. `main` says: there are numbers `L k` with `A N k ^ (1 / N) -> L k` for every
`k >= 1`, and `L k / (k * exp 1) -> 1`.

KNOWN: no publication found; the proof is our own (Fekete's lemma, Stirling-type bounds, a cycle-lemma
count of rooted labelled forests).
-/

namespace OMA.S_oeis_a255517

open Filter Topology

/-- A rooted tree whose root is `none` and whose non-root nodes are the elements of `V`; every
non-root node has a parent (`none` = the root) and one of `k` colours, and following parents from
any node reaches the root. -/
structure ColoredRootedTree (V : Type) (k : ℕ) where
  parent : V → Option V
  color : V → Fin k
  reaches_root : ∀ v : V, ∃ d : ℕ, (fun x : Option V => x.bind parent)^[d] (some v) = none

/-- `e` is an isomorphism from `s` to `t`: a bijection of the non-root nodes (the root is fixed)
that maps the parent of each node to the parent of its image and preserves colours. -/
def IsIso {V W : Type} {k : ℕ} (s : ColoredRootedTree V k) (t : ColoredRootedTree W k)
    (e : V ≃ W) : Prop :=
  (∀ v, t.parent (e v) = (s.parent v).map e) ∧ ∀ v, t.color (e v) = s.color v

/-- A rooted identity tree: its only root-fixing, colour-preserving automorphism is the identity. -/
def IsRigid {V : Type} {k : ℕ} (t : ColoredRootedTree V k) : Prop :=
  ∀ e : V ≃ V, IsIso t t e → e = Equiv.refl V

/-- `A N k`: the number of isomorphism classes of rooted identity trees with `N` nodes whose
non-root nodes are coloured with `k` colours. -/
noncomputable def A : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, k => Nat.card (Quot fun s t : {t : ColoredRootedTree (Fin n) k // IsRigid t} =>
      ∃ e, IsIso s.1 t.1 e)

/-- For every `k ≥ 1` the limit `L k = lim A(N,k)^(1/N)` exists, and `L k ~ k * e`. -/
theorem main : ∃ L : ℕ → ℝ,
    (∀ k : ℕ, 1 ≤ k →
      Tendsto (fun N : ℕ => (A N k : ℝ) ^ ((1 : ℝ) / N)) atTop (𝓝 (L k))) ∧
    Tendsto (fun k : ℕ => L k / (k * Real.exp 1)) atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a255517
