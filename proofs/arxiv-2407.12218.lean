import OMAStatements.S_arxiv_2407_12218

open BinaryTree Finset PowerSeries OMA.S_arxiv_2407_12218
open scoped PowerSeries

private theorem weight_node {R : Type} [CommRing R] (t q : R) (l r : BinaryTree Unit) :
    weight t q (.node () l r) =
      (t * weight 0 q l + (t * q) * (weight 1 q l - weight 0 q l)) * weight t q r := by
  cases l with
  | nil =>
    simp [weight, rightDepth, jumps, pow_succ]
    ac_rfl
  | node u a b =>
    simp [weight, rightDepth, jumps, pow_add]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_12218.main := by
  classical
  intro R _ t q
  rw [mul_assoc]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [enumerator, weight, rightDepth, jumps]
  | succ n =>
    simp only [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_one, Nat.succ_ne_zero,
      if_false, zero_add, PowerSeries.coeff_succ_X_mul, enumerator]
    rw [treesOfNumNodesEq_succ, sum_biUnion, PowerSeries.coeff_mul]
    · apply sum_congr rfl
      intro ij _
      simp only [pairwiseNode, sum_map, sum_product, map_add, map_sub,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      change (∑ l ∈ treesOfNumNodesEq ij.1, ∑ r ∈ treesOfNumNodesEq ij.2,
        weight t q (.node () l r)) = _
      simp_rw [weight_node, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, disjoint_left]
      aesop
