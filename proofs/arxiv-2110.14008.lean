import OMAStatements.S_arxiv_2110_14008

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π
  dsimp only
  intro hq
  set q := ∑ ξ, joint.val (ξ, true) with hqdef
  have hj0 : ∀ x, 0 ≤ joint.val x := joint.2.1
  have hj1 : ∑ x, joint.val x = 1 := joint.2.2
  have hπ0 : ∀ x, 0 ≤ π.val x := π.2.1
  have hπ1 : ∑ x, π.val x = 1 := π.2.2
  have htot : q + ∑ ξ, joint.val (ξ, false) = 1 := by
    rw [← hj1, Fintype.sum_prod_type, hqdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    rw [Fintype.sum_bool]
  have hF0 : 0 ≤ ∑ ξ, joint.val (ξ, false) := Finset.sum_nonneg (fun ξ _ => hj0 _)
  have hq1 : 1 - q ≥ 0 := by linarith
  calc ∑ ξ, max (π.val ξ - (joint.val (ξ, true) + joint.val (ξ, false))) 0
      ≤ ∑ ξ, (1 - q) * π.val ξ := by
        refine Finset.sum_le_sum (fun ξ _ => max_le ?_ (mul_nonneg hq1 (hπ0 ξ)))
        rw [hq ξ]
        nlinarith [hj0 (ξ, false)]
    _ = ∑ ξ, joint.val (ξ, false) := by
        rw [← Finset.mul_sum, hπ1]; linarith
