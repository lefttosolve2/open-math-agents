import OMAStatements.S_arxiv_2110_14008

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q hstrong
  have htotal : q + (∑ ξ, joint.val (ξ, false)) = 1 := by
    have hsum : (∑ p, joint.val p) = 1 := joint.property.2
    rw [Fintype.sum_prod_type] at hsum
    simp only [Fintype.sum_bool, Finset.sum_add_distrib] at hsum
    dsimp [q]
    linarith
  have hq : 0 ≤ 1 - q := by
    have h : 0 ≤ ∑ ξ, joint.val (ξ, false) :=
      Finset.sum_nonneg fun ξ _ => joint.property.1 (ξ, false)
    linarith
  have hπ : (∑ ξ, π.val ξ) = 1 := π.property.2
  calc
    (∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0) ≤
        ∑ ξ, (1 - q) * π.val ξ := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [max_le_iff]
      constructor
      · rw [hstrong ξ]
        linarith [joint.property.1 (ξ, false)]
      · exact mul_nonneg hq (π.property.1 ξ)
    _ = 1 - q := by rw [← Finset.mul_sum, hπ, mul_one]
    _ = ∑ ξ, joint.val (ξ, false) := by linarith
