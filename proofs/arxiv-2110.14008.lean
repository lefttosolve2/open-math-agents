import OMAStatements.S_arxiv_2110_14008

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2110_14008.main := by
  intro V _ joint π q h
  have hj : q + ∑ i : V, joint.val (i, false) = 1 := by
    have hs := joint.property.2
    rw [Fintype.sum_prod_type] at hs
    simp only [Fintype.sum_bool, sum_add_distrib] at hs
    simpa [q, add_comm] using hs
  have hf : 0 ≤ ∑ i : V, joint.val (i, false) :=
    sum_nonneg fun i _ => joint.property.1 _
  have hq : 0 ≤ 1 - q := by linarith
  calc
    _ ≤ ∑ i : V, (1 - q) * π.val i := by
      apply sum_le_sum
      intro i _
      rw [h]
      exact max_le (by linarith [joint.property.1 (i, false)]) (mul_nonneg hq (π.property.1 i))
    _ = _ := by rw [← mul_sum, π.property.2, mul_one]; linarith
