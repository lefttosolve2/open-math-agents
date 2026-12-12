import OMAStatements.S_mo_365264
import Mathlib

open OMA.S_mo_365264 in
theorem OMA.solution : type_of% @OMA.S_mo_365264.main := by
  intro R _ n u v hu hv
  have hdiag : ∀ i, (u * v) i i = 1 := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu.1, hv.1, mul_one]
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with h | h
      · rw [hu.2 i k h, zero_mul]
      · rw [hv.2 k i h, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hlow : ∀ i j, j < i → (u * v) i j = 0 := by
    intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : k < i
    · rw [hu.2 i k h, zero_mul]
    · have : j < k := lt_of_lt_of_le hij (not_lt.mp h)
      rw [hv.2 k j this, mul_zero]
  refine ⟨⟨hdiag, hlow⟩, ?_⟩
  unfold superdiagSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mul_apply, Finset.sum_eq_add i.castSucc i.succ]
  · rw [hu.1, hv.1, one_mul, mul_one, add_comm]
  · exact (Fin.castSucc_lt_succ (i := i)).ne
  · intro c _ hc
    rcases hc with ⟨h1, h2⟩
    by_cases h : c < i.castSucc
    · rw [hu.2 _ c h, zero_mul]
    · have : i.succ < c := by
        rw [Fin.lt_def] at h ⊢
        simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
        have h1' : c.val ≠ i.val := fun e => h1 (Fin.ext (by simp [e]))
        have h2' : c.val ≠ i.val + 1 := fun e => h2 (Fin.ext (by simp [e]))
        omega
      rw [hv.2 c _ this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h
