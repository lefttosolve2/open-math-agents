import OMAStatements.S_arxiv_2007_15496
import Mathlib

open OMA.S_arxiv_2007_15496

private lemma cost {n d : ℕ} (z g : Fin n → Point d) (μ : Point d) (O : Point d ≃ₗᵢ[ℝ] Point d) (q : Equiv.Perm (Fin n)) :
    (∑ i, dist (μ + O (z i)) (O (g (q i))) ^ 2) =
    ((∑ _i : Fin n, ‖μ‖ ^ 2) + ((∑ i, 2 * inner ℝ μ (O (z i))) - ∑ i, 2 * inner ℝ μ (O (g i)))) + ∑ i, dist (z i) (g (q i)) ^ 2 := by
  simp only [dist_eq_norm, add_sub_assoc, norm_add_sq_real, ← map_sub, O.norm_map, Finset.sum_add_distrib] 
  simp only [map_sub, inner_sub_right, mul_sub, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp q (fun i => 2 * inner ℝ μ (O (g i)))]

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15496.main := by
  intro n d nR z grid μ O p
  constructor
  · unfold IsAssignment
    simp only [cost, add_le_add_iff_left]
  · constructor
    · intro i
      simp [rank]
    · intro i j
      simp [direction, real_inner_smul_left, real_inner_smul_right, O.inner_map_map]
