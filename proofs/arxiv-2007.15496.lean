import OMAStatements.S_arxiv_2007_15496
import Mathlib


open OMA.S_arxiv_2007_15496 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496.main := by
  intro n d nR z grid μ O p
  have hterm : ∀ a b : Point d, dist (μ + O a) (O b) ^ 2 =
      ‖μ‖ ^ 2 + 2 * (inner ℝ μ (O a) - inner ℝ μ (O b)) + dist a b ^ 2 := by
    intro a b
    rw [dist_eq_norm, dist_eq_norm, show μ + O a - O b = μ + O (a - b) by
      rw [map_sub]; abel, norm_add_sq_real, LinearIsometryEquiv.norm_map, map_sub, inner_sub_right]
  have key : ∀ q : Equiv.Perm (Fin n),
      (∑ i, dist (μ + O (z i)) (O (grid (q i))) ^ 2) =
        (n * ‖μ‖ ^ 2 + 2 * ((∑ i, inner ℝ μ (O (z i))) - ∑ i, inner ℝ μ (O (grid i)))) +
          ∑ i, dist (z i) (grid (q i)) ^ 2 := by
    intro q
    simp only [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Equiv.sum_comp q (fun i => inner ℝ μ (O (grid i)))]
    simp
  refine ⟨?_, ?_, ?_⟩
  · unfold IsAssignment
    constructor
    · intro h q
      have := h q
      rw [key, key] at this
      linarith
    · intro h q
      rw [key, key]
      linarith [h q]
  · intro i
    simp [rank]
  · intro i j
    simp only [direction, LinearIsometryEquiv.norm_map]
    rw [← map_smul, ← map_smul, LinearIsometryEquiv.inner_map_map]
