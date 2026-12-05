import OMAStatements.S_arxiv_2502_16227
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hE b
  -- Fourier inversion at 0: the sum of the transform is n times the value at 0
  have h3 : ∑ k, ZMod.dft (fun j => (y j : ℂ)) k = (n : ℂ) * (y 0 : ℂ) := by
    have h := congrFun (ZMod.dft_dft (fun j => (y j : ℂ))) 0
    rw [ZMod.dft_apply_zero] at h
    rw [h]
    simp
  -- Parseval-type swap of the two sums
  have h1 : ∑ j, (y j : ℂ) * ZMod.dft b j
      = ∑ k, b k * ZMod.dft (fun j => (y j : ℂ)) k := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm k j]
    ring
  rw [h1, ← h3]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ E
  · rw [hE k hk]
    simp
  · simp [b, hk]
