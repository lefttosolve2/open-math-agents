import OMAStatements.S_mo_365264
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_365264

theorem OMA.solution : type_of% @OMA.S_mo_365264.main := by
  intro R _ n u v hu hv
  have term_zero (i j k : Fin (n + 1)) (h : k < i ∨ j < k) :
      u i k * v k j = 0 := by
    rcases h with h | h
    · rw [hu.2 i k h, zero_mul]
    · rw [hv.2 k j h, mul_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu.1 i, hv.1 i, one_mul]
    · intro k _ hk
      exact term_zero i i k (lt_or_gt_of_ne hk)
    · simp
  · intro i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k < i
    · exact term_zero i j k (Or.inl hk)
    · exact term_zero i j k (Or.inr (lt_of_lt_of_le hji (le_of_not_gt hk)))
  · unfold superdiagSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hab : i.castSucc < i.succ := by
      change i.val < i.val + 1
      omega
    have hne := ne_of_lt hab
    rw [Matrix.mul_apply]
    calc
      _ = ∑ k : Fin (n + 1),
          ((if k = i.castSucc then v i.castSucc i.succ else 0) +
            (if k = i.succ then u i.castSucc i.succ else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases ha : k = i.castSucc
        · subst k
          simp [hne, hu.1]
        by_cases hb : k = i.succ
        · subst k
          simp [hne.symm, hv.1]
        simp only [ha, hb, if_false, zero_add]
        apply term_zero
        by_cases hk : k < i.castSucc
        · exact Or.inl hk
        · right
          have hak : i.castSucc < k :=
            lt_of_le_of_ne (le_of_not_gt hk) (Ne.symm ha)
          have hbk : i.succ ≤ k := by
            change i.val < k.val at hak
            change i.val + 1 ≤ k.val
            omega
          exact lt_of_le_of_ne hbk (Ne.symm hb)
      _ = _ := by simp [Finset.sum_add_distrib, add_comm]
