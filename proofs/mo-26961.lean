import OMAStatements.S_mo_26961

/-! Inverting the occupation profile in Rob Grey's MathOverflow question 26961.
Balance across each edge gives expected net rightward traffic one. -/

open Filter
open OMA.S_mo_26961

theorem OMA.solution : type_of% @OMA.S_mo_26961.main := by
  intro L p m hp hm
  have out (n j : ℕ) (hj : L ≤ j) : visits L p n j = 0 := by
    cases n <;> simp [visits, Nat.not_lt.mpr hj]
  have nn (n j : ℕ) : 0 ≤ visits L p n j := by
    induction n generalizing j with
    | zero => simp [visits]
    | succ n ih =>
      by_cases hj : j < L
      · rw [visits, if_pos hj]
        apply add_nonneg
        · split_ifs with hz
          · subst j
            exact add_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr (hp 0 hj).2) (ih 0))
          · exact mul_nonneg (hp (j-1) (by omega)).1.le (ih _)
        · by_cases hk : j+1 < L
          · exact mul_nonneg (sub_nonneg.mpr (hp _ hk).2) (ih _)
          · rw [out n (j+1) (by omega), mul_zero]
      · rw [out (n+1) j (by omega)]
  have mn (j : ℕ) : 0 ≤ m j := ge_of_tendsto' (hm j) (fun n => nn n j)
  have mout (j : ℕ) (hj : L ≤ j) : m j = 0 := by
    apply tendsto_nhds_unique (hm j)
    simpa only [out _ j hj] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  have shift (j : ℕ) : Tendsto (fun n => visits L p (n+1) j) atTop (nhds (m j)) :=
    (hm j).comp (tendsto_add_atTop_nat 1)
  have flux (j : ℕ) (hj : j < L) : p j * m j = 1 + (1-p (j+1)) * m (j+1) := by
    induction j with
    | zero =>
      have e : m 0 = (1 + (1-p 0)*m 0) + (1-p 1)*m 1 := by
        apply tendsto_nhds_unique (shift 0)
        simp only [visits, if_pos hj, if_true, Nat.zero_add]
        exact (tendsto_const_nhds.add (tendsto_const_nhds.mul (hm 0))).add (tendsto_const_nhds.mul (hm 1))
      linarith
    | succ j ih =>
      have hprev := ih (by omega)
      have e : m (j+1) = p j * m j + (1-p (j+1+1))*m (j+1+1) := by
        apply tendsto_nhds_unique (shift (j+1))
        simp only [visits, if_pos hj, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        exact (tendsto_const_nhds.mul (hm j)).add (tendsto_const_nhds.mul (hm _))
      linarith
  intro j hj
  have nonneg : 0 ≤ (1 - p (j+1)) * m (j+1) := by
    by_cases hk : j+1 < L
    · exact mul_nonneg (sub_nonneg.mpr (hp _ hk).2) (mn _)
    · rw [mout _ (by omega), mul_zero]
  have h := flux j hj
  have nz : m j ≠ 0 := by
    intro z
    rw [z, mul_zero] at h
    linarith
  exact (eq_div_iff nz).2 h
