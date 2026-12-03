import OMAStatements.S_arxiv_2502_16227

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hE
  dsimp only
  set Y : ZMod n → ℂ := fun j => (y j : ℂ) with hY
  set D := ZMod.dft Y with hD
  set b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1 with hb
  have swap : ∑ j, Y j * ZMod.dft b j = ∑ k, b k * D k := by
    simp only [hD, ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [mul_comm j k]
    ring
  have h1 : ∑ k, b k * D k = ∑ k, D k := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : k ∈ E
    · rw [show D k = 0 from hE k hk]; ring
    · simp [hb, hk]
  have h2 : ∑ k, D k = (n : ℂ) * Y 0 := by
    rw [← ZMod.dft_apply_zero, hD, ZMod.dft_dft]
    simp
  show (n : ℂ) * (y 0 : ℂ) = ∑ j, Y j * ZMod.dft b j
  rw [swap, h1, h2]
