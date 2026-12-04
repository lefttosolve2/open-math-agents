import OMAStatements.S_mo_293371

open OMA.S_mo_293371 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_293371.main := by
  have h₂ : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₅ : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs₂ := Real.sqrt_nonneg 2
  have hs₅ := Real.sqrt_nonneg 5
  have h₁ : 1 ≤ Real.sqrt 2 := by nlinarith
  have step (y : ℝ) (hy : Real.sqrt 2 ≤ y) : Real.sqrt 2 ≤ f y := by
    by_cases ht : 2 ≤ y
    · rw [f, if_pos ht]
      exact Real.sqrt_le_sqrt ht
    · rw [f, if_neg ht]
      have hd : 0 < 2 - y := by linarith
      apply hy.trans ((le_div_iff₀ hd).2 ?_)
      nlinarith [mul_nonneg (show 0 ≤ y by linarith) (show 0 ≤ y - 1 by linarith)]
  have lower (n : ℕ) : Real.sqrt 2 ≤ x n := by
    induction n with
    | zero =>
      change Real.sqrt 2 ≤ (1 + Real.sqrt 5) / 2
      have ha : 2 ≤ Real.sqrt 5 := by nlinarith
      have hb : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
      linarith
    | succ n ih =>
      simpa only [x, Function.iterate_succ_apply'] using step (x n) ih
  refine ⟨fun n _ => lower n, not_lt_of_ge ((by linarith : 0 ≤ Real.sqrt 2).trans (lower 11)), ?_⟩
  intro h
  have hz : Real.sqrt 2 ≤ 0 :=
    isClosed_Ici.mem_of_tendsto h (Eventually.of_forall lower)
  linarith
