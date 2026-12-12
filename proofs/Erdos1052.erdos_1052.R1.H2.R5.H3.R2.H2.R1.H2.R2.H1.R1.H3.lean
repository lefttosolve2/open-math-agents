import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1

-- Credit: @NathanNT
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf6301851d11f36de39cf1633e29d82c1e61d1db/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R3.H1.R1.lean#L20-L31 (via LTS Wiki)
private theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R2_H2_R1_H2_R2_H1_R1.H3 := by
  intro S hS hsum
  -- The given budget uses p - 1, so it also controls the smaller reciprocal 1/p.
  have budget : (∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 3 := by
    refine le_trans (Finset.sum_le_sum ?_) hsum
    intro p hp
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hS p hp
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have bound := one_sub_sum_mul_prod_le S (fun p => 1 / (p : ℚ)) (by intros; positivity)
  have nonneg : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (by intros; positivity)
  have left : (2 : ℚ) / 3 ≤ 1 - ∑ p ∈ S, 1 / (p : ℚ) := by linarith
  linarith only [(mul_le_mul_of_nonneg_right left nonneg).trans bound]
