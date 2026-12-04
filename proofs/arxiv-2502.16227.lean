import OMAStatements.S_arxiv_2502_16227

namespace OMA.P_arxiv_2502_16227

open OMA.S_arxiv_2502_16227

theorem solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hvanish
  dsimp only
  let b : ZMod n → ℂ := fun k => if k ∈ E then -1 else 1
  -- Plancherel/Fubini: ∑ j, y j * dft b j = ∑ k, b k * dft y k!
  have hswap : (∑ j : ZMod n, (y j : ℂ) * ZMod.dft b j) =
      ∑ k : ZMod n, b k * ZMod.dft (fun j => (y j : ℂ)) k := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm k j]
    ring
  rw [hswap]
  have hterm : ∀ k : ZMod n, b k * ZMod.dft (fun j => (y j : ℂ)) k =
      ZMod.dft (fun j => (y j : ℂ)) k := by
    intro k
    dsimp only [b]
    split_ifs with hk
    · rw [hvanish k hk, mul_zero]
    · rw [one_mul]
  simp_rw [hterm]
  have hinv := congrFun (ZMod.dft_dft (fun j : ZMod n => (y j : ℂ))) 0
  simp only [ZMod.dft_apply, mul_zero, AddChar.map_zero_eq_one, neg_zero,
    smul_eq_mul, one_mul] at hinv
  simpa only [ZMod.dft_apply, smul_eq_mul] using hinv.symm

end OMA.P_arxiv_2502_16227

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main :=
  OMA.P_arxiv_2502_16227.solution
