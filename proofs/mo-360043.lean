import OMAStatements.S_mo_360043
open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_360043.main := by
  intro Y I l w L e b u du m weight len cont deriv poly entry rapid error localBound
  have pos (i) := lt_of_lt_of_le zero_lt_one (weight i)
  have improve (k j : ℕ) : ∃ C > (0:ℝ), ∀ y i t, t ∈ Icc 0 (L y i) →
      u j y i t * w i ^ k ≤ C * w i ^ m := by
    induction k generalizing j with
    | zero => simpa using poly j
    | succ k ih =>
      obtain ⟨C,hC,h⟩ := ih (j+1)
      obtain ⟨A,hA,h0⟩ := entry j (k+1)
      refine ⟨A+C,add_pos hA hC,?_⟩
      intro y i t ht
      let D := (A+C) * w i ^ m / w i ^ (k+1)
      have p := pow_pos (pos i) (k+1)
      have q := pow_pos (pos i) k
      have one : 1 ≤ w i ^ m := one_le_pow₀ (weight i)
      have start : u j y i 0 ≤ D := by
        rw [show D = _ from rfl, le_div_iff₀ p]
        exact (h0 y i).trans ((le_add_of_nonneg_right hC.le).trans
          (le_mul_of_one_le_right (add_pos hA hC).le one))
      have bound : u j y i t ≤ D := by
        refine image_le_of_deriv_right_lt_deriv_boundary (cont j y i)
          (fun s hs => (deriv j y i s hs).1) (B := fun _ => D) (B' := fun _ => 0)
          start (fun s => hasDerivAt_const s D) ?_ ht
        intro s hs equal
        refine lt_of_le_of_lt (deriv j y i s hs).2 (sub_neg.mpr ?_)
        apply lt_of_mul_lt_mul_right _ q.le
        have eq : w i * u j y i s * w i ^ k = (A+C) * w i ^ m := by
          rw [equal, mul_comm (w i) D, mul_assoc, ← pow_succ']
          exact div_mul_cancel₀ _ p.ne'
        rw [eq]
        exact lt_of_le_of_lt (h y i s ⟨hs.1, hs.2.le⟩)
          (mul_lt_mul_of_pos_right (lt_add_of_pos_left _ hA) (pow_pos (pos i) m))
      exact (le_div_iff₀ p).mp bound
  intro N ε hε
  obtain ⟨C,_,bound⟩ := improve (N+1+m) 0
  obtain ⟨B,_,hb⟩ := rapid (N+1)
  filter_upwards [localBound N (2*(C+B)/ε) ε hε] with y low
  intro i
  rcases le_or_gt (w i) (2*(C+B)/ε) with h | h
  · exact low i h
  have est := bound y i (L y i) ⟨len y i, le_rfl⟩
  rw [pow_add, ← mul_assoc] at est
  have tail := le_of_mul_le_mul_right est (pow_pos (pos i) m)
  have high := mul_le_mul_of_nonneg_right (error y i) (pow_pos (pos i) (N+1)).le
  have small : e y i * w i ^ (N+1) ≤ 2*(C+B) := by
    rw [mul_assoc, add_mul] at high
    exact high.trans (mul_le_mul_of_nonneg_left (add_le_add tail (hb i)) (by norm_num))
  apply lt_of_mul_lt_mul_right _ (pos i).le
  rw [mul_assoc, ← pow_succ]
  exact lt_of_le_of_lt small (by rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp h)
