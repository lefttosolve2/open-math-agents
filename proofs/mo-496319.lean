import OMAStatements.S_mo_496319

open OMA.S_mo_496319

theorem OMA.solution : type_of% @OMA.S_mo_496319.main := by
  intro I _ _ S hS x hx
  let w : I → ℝ := fun i => if i ∈ S then 1/(S.card:ℝ) else 0
  have hc : 0 < (S.card:ℝ) := by exact_mod_cast hS.card_pos
  have hnonneg : ∀ i, 0 ≤ w i := by intro i; dsimp [w]; split <;> positivity
  have hsum : (∑ i, w i) = 1 := by
    unfold w
    rw [← Finset.sum_filter]
    simp [hc.ne']
  refine ⟨w, hnonneg, hsum, ?_, ?_, ?_⟩
  · intro i hi
    simp [w,hi]
  · intro i hi
    simp [w,hi]
  · rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ S
    · have hs : 1 ≤ score S x i := by
        rw [score, if_pos hi]
        exact Finset.one_le_prod fun j _ => hx j
      simpa using mul_le_mul_of_nonneg_left hs (hnonneg i)
    · simp [w,hi]