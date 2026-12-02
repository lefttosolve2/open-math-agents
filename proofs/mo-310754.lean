import OMAStatements.S_mo_310754
import Mathlib

open OMA.S_mo_310754

theorem OMA.solution : type_of% @OMA.S_mo_310754.main := by
  intro α X hα0 hα1 hX0 _ hrec ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    rintro rfl
    linarith
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  set r : ℝ := Real.sqrt α
  have hr0 : 0 ≤ r := Real.sqrt_nonneg α
  have hr1 : r < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hr_sq : r ^ 2 = α := Real.sq_sqrt hα0.le
  have hgeom : ∀ m : ℕ, X (k' + 1 + m) = 2 * r ^ m ∧ X (k' + 1 + (m + 1)) = 2 * r ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simpa using hk, ?_⟩
      have h2 := hrec k'
      rw [show k' + 1 + 1 = k' + 2 by omega, h2, hk]
      have harg : α * (2 : ℝ) ^ 2 + ((2 : ℝ) ^ 2 - α * X k' ^ 2) * (2 - 2) ^ 2 / (2 : ℝ) ^ 2 =
          (2 * r) ^ 2 := by
        rw [← hr_sq]
        ring
      rw [harg, Real.sqrt_sq (by linarith)]
      ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h2 := hrec (k' + 1 + m)
      rw [show k' + 1 + (m + 1 + 1) = k' + 1 + m + 2 by omega, h2]
      rw [show k' + 1 + m + 1 = k' + 1 + (m + 1) by omega, ih.2, ih.1]
      have hzero : (2 * r ^ (m + 1)) ^ 2 - α * (2 * r ^ m) ^ 2 = 0 := by
        rw [← hr_sq]
        ring
      rw [hzero, zero_mul, zero_div, add_zero]
      have harg : α * (2 * r ^ (m + 1)) ^ 2 = (2 * r ^ (m + 2)) ^ 2 := by
        rw [← hr_sq]
        ring
      rw [harg, Real.sqrt_sq (by positivity)]
  have htend : Filter.Tendsto (fun m : ℕ => X (m + (k' + 1))) Filter.atTop (nhds 0) := by
    have heq : (fun m : ℕ => X (m + (k' + 1))) = fun m : ℕ => 2 * r ^ m := by
      funext m
      rw [add_comm]
      exact (hgeom m).1
    rw [heq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (2 : ℝ)
  exact (Filter.tendsto_add_atTop_iff_nat (k' + 1)).mp htend
