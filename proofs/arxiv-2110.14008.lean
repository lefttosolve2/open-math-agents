import OMAStatements.S_arxiv_2110_14008

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hq
  have hj0 : ∀ x, 0 ≤ joint.val x := joint.2.1
  have hj1 : ∑ x, joint.val x = 1 := joint.2.2
  have hp0 : ∀ x, 0 ≤ π.val x := π.2.1
  have hp1 : ∑ x, π.val x = 1 := π.2.2
  have htot : q + ∑ ξ, joint.val (ξ, false) = 1 := by
    rw [← hj1, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_add_distrib]
  have hF : 0 ≤ ∑ ξ, joint.val (ξ, false) := Finset.sum_nonneg (fun ξ _ => hj0 _)
  have hq1 : 0 ≤ 1 - q := by linarith
  calc (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0)
      ≤ ∑ ξ, (1 - q) * π.val ξ := by
        apply Finset.sum_le_sum
        intro ξ _
        apply max_le
        · rw [hq ξ]
          nlinarith [hj0 (ξ, false)]
        · exact mul_nonneg hq1 (hp0 ξ)
    _ = 1 - q := by rw [← Finset.mul_sum, hp1, mul_one]
    _ = ∑ ξ, joint.val (ξ, false) := by linarith
