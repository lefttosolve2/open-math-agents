import OMAReductions.R_oeis_a242857_R1
-- Step oeis-a242857.R1.H2: hypothesis H2 of reduction oeis-a242857.R1
-- Credit: @ehsanmok

theorem OMA.solution : OMA.R_oeis_a242857_R1.H2 := by
  intro n
  have hnt : ∀ m : ℕ, ¬ (GenContFract.of Real.pi).TerminatedAt m := by
    intro m hm
    obtain ⟨q, hq⟩ := (GenContFract.terminates_iff_rat Real.pi).1 ⟨m, hm⟩
    exact irrational_pi ⟨q, hq.symm⟩
  have hden : ∀ m : ℕ, (1 : ℝ) ≤ (GenContFract.of Real.pi).dens m := by
    intro m
    have h := GenContFract.succ_nth_fib_le_of_nth_den (v := Real.pi) (n := m)
      (Or.inr (hnt (m - 1)))
    have h1 : (1 : ℝ) ≤ (Nat.fib (m + 1) : ℝ) := by
      exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos m)
    linarith
  have habs := GenContFract.abs_sub_convs_le (v := Real.pi) (hnt (n - 1))
  have hd0 := hden (n - 1)
  have hd1 := hden (n - 1 + 1)
  have hle : 1 / ((GenContFract.of Real.pi).dens (n - 1) *
      (GenContFract.of Real.pi).dens (n - 1 + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hb := abs_le.1 (habs.trans hle)
  have hpi := Real.pi_gt_three
  show (GenContFract.of Real.pi).convs (n - 1) ≠ 0
  intro h0
  rw [h0] at hb
  linarith [hb.2]
