import OMAStatements.S_mo_211790

theorem OMA.solution : type_of% @OMA.S_mo_211790.main := by
  intro n w m i₀ hm hwi₀ hw
  refine ⟨?_, ?_⟩
  · intro x hx0 hxsum
    have hxle1 : ∀ i : Fin n, x i ≤ 1 := by
      intro i
      have hsq : x i ^ 2 ≤ 1 := by
        rw [← hxsum]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      nlinarith [hx0 i]
    have hsum1 : 1 ≤ ∑ i : Fin n, x i := by
      rw [← hxsum]
      apply Finset.sum_le_sum
      intro i _
      nlinarith [hx0 i, hxle1 i]
    calc
      m = m * 1 := (mul_one m).symm
      _ ≤ m * ∑ i : Fin n, x i := mul_le_mul_of_nonneg_left hsum1 hm
      _ = ∑ i : Fin n, m * x i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, w i * x i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hw i) (hx0 i)
  · refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
    · intro i; dsimp only; split_ifs <;> norm_num
    · simp
    · simp [hwi₀]
