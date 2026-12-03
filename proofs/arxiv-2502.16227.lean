import OMAStatements.S_arxiv_2502_16227
import Mathlib

/-!
Exchanging the two sums shows that pairing y with the transform of b equals pairing b with the
transform of y. That transform vanishes on E and b is 1 off E, so the pairing is the sum of the
transform of y, which is n times y 0 by Fourier inversion at zero.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ hvan b
  have h1 : ∑ j, (y j : ℂ) * ZMod.dft b j
      = ∑ k, b k * ZMod.dft (fun j => (y j : ℂ)) k := by
    simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm j k]
    ring
  have h2 : ∑ k, b k * ZMod.dft (fun j => (y j : ℂ)) k
      = ∑ k, ZMod.dft (fun j => (y j : ℂ)) k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ E
    · rw [hvan k hk, mul_zero]
    · simp only [b, hk, if_false, one_mul]
  have h3 : ∑ k, ZMod.dft (fun j => (y j : ℂ)) k = (n : ℂ) * (y 0 : ℂ) := by
    have h := congr_fun (ZMod.dft_dft (fun j => (y j : ℂ))) 0
    rw [ZMod.dft_apply_zero] at h
    rw [h, neg_zero, smul_eq_mul]
  rw [h1, h2, h3]
