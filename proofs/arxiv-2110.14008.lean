import OMAStatements.S_arxiv_2110_14008
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hq
  have hj0 : ∀ x, 0 ≤ joint.val x := fun x => joint.2.1 x
  have hπ0 : ∀ x, 0 ≤ π.val x := fun x => π.2.1 x
  have hjs : ∑ x, joint.val x = 1 := joint.2.2
  have hπs : ∑ x, π.val x = 1 := π.2.2
  have hsplit : ∑ x, joint.val x = q + ∑ ξ, joint.val (ξ, false) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
    rfl
  have hq1 : q ≤ 1 := by
    have : 0 ≤ ∑ ξ, joint.val (ξ, false) := Finset.sum_nonneg (fun ξ _ => hj0 _)
    linarith
  calc ∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0
      ≤ ∑ ξ, (1 - q) * π.val ξ := by
        apply Finset.sum_le_sum
        intro ξ _
        apply max_le
        · rw [hq ξ]; nlinarith [hj0 (ξ, false)]
        · exact mul_nonneg (by linarith) (hπ0 ξ)
    _ = ∑ ξ, joint.val (ξ, false) := by
        rw [← Finset.mul_sum, hπs]; linarith
