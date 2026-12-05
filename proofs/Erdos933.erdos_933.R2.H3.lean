import OMAReductions.R_Erdos933_erdos_933_R2

-- Step Erdos933.erdos_933.R2.H3: hypothesis H3 of reduction Erdos933.erdos_933.R2
-- Credit: @eraZnus
-- H3 := (∀ C : ℝ, ∃ᶠ n : ℕ in atTop,     C * (n : ℝ) * Real.log (n : ℝ) <       (((2 : ℕ) ^ Erdos933.k n * (3 : ℕ) ^ Erdos933.l n : ℕ) : ℝ)) →   atTop.limsup (fun n : ℕ ↦     ((((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) /       ((n : ℝ) * Real.log (n : ℝ))) : EReal)) = ⊤

open Filter

theorem OMA.solution : OMA.R_Erdos933_erdos_933_R2.H3 := by
  intro h
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hfreq : ∃ᶠ n : ℕ in atTop, ((y + 1 : ℝ) : EReal) ≤
      ((((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) /
        ((n : ℝ) * Real.log (n : ℝ))) : EReal) := by
    refine ((h (y + 1)).and_eventually (eventually_ge_atTop 2)).mono ?_
    rintro n ⟨hn, hn2⟩
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hpos : 0 < (n : ℝ) * Real.log n :=
      mul_pos (by linarith) (Real.log_pos (by linarith))
    have key : y + 1 ≤ ((2 ^ Erdos933.k n * 3 ^ Erdos933.l n : ℕ) : ℝ) /
        ((n : ℝ) * Real.log (n : ℝ)) := by
      rw [le_div_iff₀ hpos, ← mul_assoc]
      exact hn.le
    rw [← EReal.coe_mul, ← EReal.coe_div]
    exact EReal.coe_le_coe_iff.mpr key
  calc ((y : ℝ) : EReal) < ((y + 1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (lt_add_one y)
    _ ≤ _ := le_limsup_of_frequently_le' hfreq
