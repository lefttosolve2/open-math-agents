import OMAStatements.S_arxiv_2110_14008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π
  intro q hq
  have hqdef : q = ∑ ξ, joint.val (ξ, true) := rfl
  have hj0 : ∀ p, 0 ≤ joint.val p := fun p => joint.2.1 p
  have hj1 : ∑ p, joint.val p = 1 := joint.2.2
  have hp0 : ∀ ξ, 0 ≤ π.val ξ := fun ξ => π.2.1 ξ
  have hp1 : ∑ ξ, π.val ξ = 1 := π.2.2
  have hsplit : q + ∑ ξ, joint.val (ξ, false) = 1 := by
    rw [hqdef, ← hj1, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_add_distrib]
  have hqle : q ≤ 1 := by
    have : 0 ≤ ∑ ξ, joint.val (ξ, false) := Finset.sum_nonneg (fun ξ _ => hj0 _)
    linarith
  calc ∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0
      ≤ ∑ ξ, (1 - q) * π.val ξ := by
        apply Finset.sum_le_sum
        intro ξ _
        apply max_le
        · rw [hq ξ]; nlinarith [hj0 (ξ, false)]
        · exact mul_nonneg (by linarith) (hp0 ξ)
    _ = 1 - q := by rw [← Finset.mul_sum, hp1, mul_one]
    _ = ∑ ξ, joint.val (ξ, false) := by linarith
