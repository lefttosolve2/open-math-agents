import Mathlib

/-!
Formal statement of the physics problem random-cluster-connectivity-positive-correlation:
Are two connectivity events positively correlated in the random-cluster model below one?
https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: for every finite simple undirected graph, every `0 < q < 1`, every positive edge activity and
every four distinct vertices `a, b, c, d`,

    Z(B_ab ∩ B_cd) · Z ≥ Z(B_ab) · Z(B_cd),

where `w(A) = q^{k(A)} ∏_{e ∈ A} z_e` with `k(A)` the number of connected components of `(V, A)` counting
isolated vertices, `Z(B) = Σ_{A ∈ B} w(A)`, `Z = Z(2^E)`, and `B_xy` is the set of edge sets in which `x`
and `y` are joined by a path. The graph is given by its loopless edge set `E ⊆ Sym2 V`; configurations are
the subsets `A ⊆ E`.
-/

namespace OMA.Physics.random_cluster_connectivity_positive_correlation

open scoped BigOperators

/-- Reachability from `u` to `v` using only edges of `A`. -/
def reach {V : Type*} (A : Finset (Sym2 V)) (u v : V) : Prop :=
  Relation.ReflTransGen (fun x y => s(x, y) ∈ A) u v

theorem reach_refl {V : Type*} (A : Finset (Sym2 V)) (u : V) : reach A u u :=
  Relation.ReflTransGen.refl

theorem reach_symm {V : Type*} (A : Finset (Sym2 V)) {u v : V} (h : reach A u v) : reach A v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
      exact Relation.ReflTransGen.head (by rw [← Sym2.eq_swap]; exact hbc) ih

theorem reach_trans {V : Type*} (A : Finset (Sym2 V)) {u v w : V}
    (h1 : reach A u v) (h2 : reach A v w) : reach A u w :=
  Relation.ReflTransGen.trans h1 h2

/-- The equivalence relation "joined by a path in `A`". -/
def reachSetoid {V : Type*} (A : Finset (Sym2 V)) : Setoid V where
  r := reach A
  iseqv := ⟨reach_refl A, fun h => reach_symm A h, fun h1 h2 => reach_trans A h1 h2⟩

/-- `k(A)`: the number of connected components of `(V, A)`, isolated vertices included. -/
noncomputable def numComp {V : Type*} [Fintype V] (A : Finset (Sym2 V)) : ℕ :=
  @Fintype.card (Quotient (reachSetoid A))
    (@Quotient.fintype V _ (reachSetoid A) (Classical.decRel _))

/-- The random-cluster weight `w(A) = q^{k(A)} ∏_{e ∈ A} z_e`. -/
noncomputable def weight {V : Type*} [Fintype V] (q : ℝ) (z : Sym2 V → ℝ)
    (A : Finset (Sym2 V)) : ℝ :=
  q ^ numComp A * ∏ e ∈ A, z e

/-- `Z(B)`: the total weight of the configurations in the event `B`. -/
noncomputable def Zsum {V : Type*} [Fintype V] (q : ℝ) (z : Sym2 V → ℝ)
    (B : Finset (Finset (Sym2 V))) : ℝ :=
  ∑ A ∈ B, weight q z A

/-- The connectivity event `B_xy = {A | x and y are connected in A}` inside the configuration space
`E.powerset`, where `E` is the graph's edge set. -/
noncomputable def connEvent {V : Type*} (E : Finset (Sym2 V)) (x y : V) : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V)) (fun A => reach A x y) (Classical.decPred _) E.powerset

/-- **The problem.** For every finite vertex set with a loopless edge set `E`, every `0 < q < 1`, every
positive activity on `E` and every four distinct vertices,
`Z(B_ab ∩ B_cd) Z ≥ Z(B_ab) Z(B_cd)`. -/
theorem main :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (E : Finset (Sym2 V))
      (hE : ∀ e ∈ E, ¬ e.IsDiag) (q : ℝ) (z : Sym2 V → ℝ),
      0 < q → q < 1 → (∀ e ∈ E, 0 < z e) →
      ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        Zsum (V := V) q z (connEvent E a b ∩ connEvent E c d) * Zsum (V := V) q z E.powerset
          ≥ Zsum (V := V) q z (connEvent E a b) * Zsum (V := V) q z (connEvent E c d) := by
  sorry

end OMA.Physics.random_cluster_connectivity_positive_correlation
