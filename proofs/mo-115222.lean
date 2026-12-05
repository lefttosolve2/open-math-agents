import OMAStatements.S_mo_115222
import Mathlib

/-!
If `z e = 0`, every term of `degree z (I e)` is a nonnegative multiple of an off-diagonal
entry, so the degree is nonnegative, contradicting negativity. If `z` vanishes off `e`,
then `z = single e (z e)` and `degree z H = z e * H e`, contradicting the hypothesis on `H`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_115222.main := by
  intro P I hI e H special hneg hH z hz1 hz2
  classical
  unfold OMA.S_mo_115222.degree at *
  constructor
  · intro he
    have h0 : 0 ≤ z.sum (fun i m => (m : ℤ) * I e i) := by
      unfold Finsupp.sum
      apply Finset.sum_nonneg
      intro i hi
      have hie : e ≠ i := by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hi) he
      exact mul_nonneg (Nat.cast_nonneg _) (hI e i hie)
    linarith
  · by_contra hc
    have hz : z = Finsupp.single e (z e) := by
      ext j
      by_cases hj : j = e
      · subst hj
        simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
        by_contra h
        exact hc ⟨j, hj, h⟩
    rw [hz, Finsupp.sum_single_index (by simp)] at hz2
    exact hH (z e) hz2.symm
