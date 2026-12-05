import OMAStatements.S_arxiv_2502_16227
import Mathlib

private lemma swap {n : ℕ} [NeZero n] (f g : ZMod n → ℂ) :
    ∑ j, f j * ZMod.dft g j = ∑ k, g k * ZMod.dft f k := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm, mul_left_comm]

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16227.main := by
  intro n _ _ E _ _ y _ _ _ h b
  rw [swap]
  have H : ∀ k, b k * ZMod.dft (fun j => (y j : ℂ)) k = ZMod.dft (fun j => (y j : ℂ)) k := by
    intro k
    by_cases hk : k ∈ E
    · rw [show b k = -1 by simp [b, hk], h k hk, mul_zero]
    · simp [b, hk]
  simp only [H]
  rw [← ZMod.dft_apply_zero]
  rw [ZMod.dft_dft]
  simp only [Pi.zero_apply, neg_zero, nsmul_eq_mul]
  trivial
