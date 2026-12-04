import OMAStatements.S_arxiv_2502_16227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hE b
  set Y : ZMod n → ℂ := fun j => (y j : ℂ) with hY
  -- swap the double sum
  have hswap : ∑ j, Y j * ZMod.dft b j = ∑ k, b k * ZMod.dft Y k := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm j k]; ring
  -- b k * dft Y k = dft Y k
  have hb : ∀ k, b k * ZMod.dft Y k = ZMod.dft Y k := by
    intro k
    by_cases hk : k ∈ E
    · rw [hE k hk, mul_zero]
    · simp [b, hk]
  have hsum : ∑ k, ZMod.dft Y k = (n : ℂ) * Y 0 := by
    have := congrFun (ZMod.dft_dft Y) 0
    rw [ZMod.dft_apply] at this
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul] at this
    rw [this]
    rw [smul_eq_mul]
  show (n : ℂ) * Y 0 = ∑ j, Y j * ZMod.dft b j
  rw [hswap]
  simp_rw [hb]
  rw [hsum]

