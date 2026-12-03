import OMAStatements.S_arxiv_2007_15496
import Mathlib

/-!
For a linear isometry `O` and a shift `μ`, the cost of a permutation `q` after transformation is
its original cost plus `n ‖μ‖ ^ 2 + 2 ⟪μ, O (∑ z - ∑ grid)⟫`, which does not depend on `q`
(the sum of the grid points is the same for every permutation). So the optimal assignments are
the same. Norms, and inner products of normalised vectors, are preserved by `O`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496.main := by
  intro n d nR z grid μ O p
  have key : ∀ q : Equiv.Perm (Fin n),
      ∑ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2
        = (n : ℝ) * ‖μ‖ ^ 2 + 2 * inner ℝ μ (O (∑ i, z i - ∑ i, grid i))
          + ∑ i, dist (z i) (grid (q i)) ^ 2 := by
    intro q
    have hterm : ∀ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2
        = ‖μ‖ ^ 2 + 2 * inner ℝ μ (O (z i - grid (q i))) + dist (z i) (grid (q i)) ^ 2 := by
      intro i
      rw [dist_eq_norm, dist_eq_norm, add_sub_assoc, ← O.map_sub, norm_add_sq_real,
        LinearIsometryEquiv.norm_map]
    have h1 : ∑ i, (z i - grid (q i)) = ∑ i, z i - ∑ i, grid i := by
      rw [Finset.sum_sub_distrib, Equiv.sum_comp q grid]
    have h2 : ∑ i, inner ℝ μ (O (z i - grid (q i)))
        = inner ℝ μ (O (∑ i, z i - ∑ i, grid i)) := by
      rw [← h1, map_sum, inner_sum]
    calc ∑ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2
        = ∑ i, (‖μ‖ ^ 2 + 2 * inner ℝ μ (O (z i - grid (q i)))
            + dist (z i) (grid (q i)) ^ 2) := Finset.sum_congr rfl (fun i _ => hterm i)
      _ = (n : ℝ) * ‖μ‖ ^ 2 + 2 * inner ℝ μ (O (∑ i, z i - ∑ i, grid i))
          + ∑ i, dist (z i) (grid (q i)) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [OMA.S_arxiv_2007_15496.IsAssignment]
    constructor
    · intro h q
      have h3 := h q
      rw [key p, key q] at h3
      linarith
    · intro h q
      rw [key p, key q]
      linarith [h q]
  · intro i
    unfold OMA.S_arxiv_2007_15496.rank
    rw [LinearIsometryEquiv.norm_map]
  · intro i j
    unfold OMA.S_arxiv_2007_15496.direction
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ← O.map_smul, ← O.map_smul,
      LinearIsometryEquiv.inner_map_map]
