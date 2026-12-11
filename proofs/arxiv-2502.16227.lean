import OMAStatements.S_arxiv_2502_16227

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ h
  let v : ZMod n → ℂ := fun j => (y j : ℂ)
  let b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1
  change (n : ℂ) * v 0 = ∑ j, v j * ZMod.dft b j
  calc
    _ = ∑ k, ZMod.dft v k := by
      rw [← ZMod.dft_apply_zero, ZMod.dft_dft]
      simp [smul_eq_mul]
    _ = ∑ k, b k * ZMod.dft v k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k ∈ E
      · have hz : ZMod.dft v k = 0 := h k hk
        simp [b, hk, hz]
      · simp [b, hk]
    _ = _ := by
      simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_comm k j]
      ring
