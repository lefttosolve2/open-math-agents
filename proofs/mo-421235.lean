import OMAStatements.S_mo_421235
import Mathlib

/-!
The sample takes the values 1, -1, 0, 0, so its mean is 0 and its second moment is 1/2.
A constant sample of size n+1 has empirical second moment s^2, and s^2 is 1 or 0, which
differs from 1/2 by exactly 1/2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, OMA.S_mo_421235.sample]
  · have h0 : OMA.S_mo_421235.sample 0 = 1 := by
      unfold OMA.S_mo_421235.sample; rw [if_pos (by decide)]
    have h1 : OMA.S_mo_421235.sample 1 = -1 := by
      unfold OMA.S_mo_421235.sample; rw [if_neg (by decide), if_pos (by decide)]
    have h2 : OMA.S_mo_421235.sample 2 = 0 := by
      unfold OMA.S_mo_421235.sample; rw [if_neg (by decide), if_neg (by decide)]
    have h3 : OMA.S_mo_421235.sample 3 = 0 := by
      unfold OMA.S_mo_421235.sample; rw [if_neg (by decide), if_neg (by decide)]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num
  · intro n w
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel_left₀ _ (by positivity)]
    fin_cases w <;> norm_num [OMA.S_mo_421235.sample]
