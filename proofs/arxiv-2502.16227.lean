import OMAStatements.S_arxiv_2502_16227

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hyE
  dsimp only
  let yc : ZMod n → ℂ := fun j => (y j : ℂ)
  let b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1
  have hsymm : ∑ j, yc j * ZMod.dft b j = ∑ k, b k * ZMod.dft yc k := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm j k]
    ring
  have hdrop : ∑ k, b k * ZMod.dft yc k = ∑ k, ZMod.dft yc k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [b]
    split_ifs with hk
    · rw [hyE k hk, mul_zero]
    · rw [one_mul]
  have hinv : ZMod.dft (ZMod.dft yc) 0 = (n : ℂ) * yc 0 := by
    have h1 : (ZMod.dft.symm (ZMod.dft yc)) 0 = yc 0 :=
      congrFun (ZMod.dft.symm_apply_apply yc) 0
    rw [ZMod.invDFT_apply', neg_zero, smul_eq_mul] at h1
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    calc ZMod.dft (ZMod.dft yc) 0
        = (n : ℂ) * ((n : ℂ)⁻¹ * ZMod.dft (ZMod.dft yc) 0) := by
          rw [mul_inv_cancel_left₀ hn]
      _ = (n : ℂ) * yc 0 := by rw [h1]
  change (n : ℂ) * yc 0 = ∑ j, yc j * ZMod.dft b j
  rw [hsymm, hdrop, ← ZMod.dft_apply_zero, hinv]
