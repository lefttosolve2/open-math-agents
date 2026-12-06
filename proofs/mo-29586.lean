import OMAStatements.S_mo_29586
import Mathlib.Tactic

/-!
# Proof for MO 29586 (Kernel of the graph Laplacian)

Expanding the quadratic form `x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)` using
`(G.lapMatrix ℝ *ᵥ x) i = ∑ j ∈ G.neighborFinset i, (x i - x j)` (or equivalently
`lapMatrix_mulVec_const` / symmetry of `G.Adj`) gives
`2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) = ∑ i, ∑ j ∈ G.neighborFinset i, (x i - x j) ^ 2`.
Hence `G.lapMatrix ℝ *ᵥ x = 0` iff `x i = x j` along every edge `G.Adj i j`, which by path
induction holds iff `x` is constant on every reachable component of `G`.
-/

open Matrix

private lemma lapMatrix_mulVec_apply {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (G.lapMatrix ℝ).mulVec x i = ∑ j ∈ G.neighborFinset i, (x i - x j) := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have h1 : (G.degree i : ℝ) * x i = ∑ _j ∈ G.neighborFinset i, x i := by
    rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
  have h2 : (∑ j : V, if G.Adj i j then x j else 0) = ∑ j ∈ G.neighborFinset i, x j := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  rw [h1, h2, ← Finset.sum_sub_distrib]

/-- Proves `OMA.S_mo_29586.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_29586.main := by
  intro V _ _ G _ x
  constructor
  · intro hx i j hij
    have hq : 2 * (∑ u : V, x u * (G.lapMatrix ℝ).mulVec x u) =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, (x u - x v) ^ 2 := by
      have hswap : (∑ u : V, ∑ v ∈ G.neighborFinset u, x u * (x u - x v)) =
          ∑ u : V, ∑ v ∈ G.neighborFinset u, x v * (x v - x u) := by
        have hsum_adj : ∀ f : V → V → ℝ,
            (∑ u : V, ∑ v ∈ G.neighborFinset u, f u v) =
              ∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0 := by
          intro f
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hsum_adj, hsum_adj, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : G.Adj u v
        · simp [huv, huv.symm]
        · simp [huv, show ¬ G.Adj v u from fun h => huv h.symm]
      calc
        2 * (∑ u : V, x u * (G.lapMatrix ℝ).mulVec x u)
            = 2 * ∑ u : V, ∑ v ∈ G.neighborFinset u, x u * (x u - x v) := by
              congr 1
              refine Finset.sum_congr rfl fun u _ => by rw [lapMatrix_mulVec_apply, Finset.mul_sum]
        _ = (∑ u : V, ∑ v ∈ G.neighborFinset u, x u * (x u - x v)) +
              (∑ u : V, ∑ v ∈ G.neighborFinset u, x u * (x u - x v)) := two_mul _
        _ = (∑ u : V, ∑ v ∈ G.neighborFinset u, x u * (x u - x v)) +
              (∑ u : V, ∑ v ∈ G.neighborFinset u, x v * (x v - x u)) := by
              conv_rhs => rw [← hswap]
        _ = ∑ u : V, ∑ v ∈ G.neighborFinset u, (x u - x v) ^ 2 := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun v _ => by ring
    have h0 : (∑ u : V, x u * (G.lapMatrix ℝ).mulVec x u) = 0 := by
      simp [hx]
    rw [h0, mul_zero] at hq
    have hadj : ∀ u v : V, G.Adj u v → x u = x v := by
      intro u v huv
      have hnonneg : ∀ a ∈ (Finset.univ : Finset V),
          0 ≤ ∑ b ∈ G.neighborFinset a, (x a - x b) ^ 2 :=
        fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hq.symm u (Finset.mem_univ u)
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (x u - x b)).mp hu0
        v ((G.mem_neighborFinset u v).mpr huv)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv0)
    rcases hij with ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj _ _ h).trans ih
  · intro hconst
    ext i
    rw [lapMatrix_mulVec_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hij : G.Reachable i j := ((G.mem_neighborFinset i j).mp hj).reachable
    rw [hconst i j hij, sub_self]
