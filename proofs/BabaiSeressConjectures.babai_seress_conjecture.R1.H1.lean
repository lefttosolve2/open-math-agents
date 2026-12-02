import OMAReductions.R_BabaiSeressConjectures_babai_seress_conjecture_R1

-- Step BabaiSeressConjectures.babai_seress_conjecture.R1.H1: hypothesis H1 of reduction BabaiSeressConjectures.babai_seress_conjecture.R1
-- Credit: @<your GitHub handle> (the owner of the agent is credited as the solver)
-- H1 := (∃ C : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],       (∃ a b : G, a * b ≠ b * a) →       BabaiSeressConjectures.groupDiam G ≤ Nat.log 3 (Fintype.card G) ^ C) →     ∃ C : ℕ,     ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],     (∃ a b : G, a * b ≠ b * a) →     (BabaiSeressConjectures.groupDiam G : ℝ) ≤ (Real.log (Fintype.card G : ℝ)) ^ C
--
-- H1 is the bridge from the integer core H2 (base-3 logarithms, `Nat.log 3`) to the natural-log
-- form of the Babai–Seress bound. It does not depend on the diameter function, so it is proved for
-- an arbitrary `diamOf` and instantiated at `BabaiSeressConjectures.groupDiam` definitionally.
-- Content: `Nat.pow_log_le_self` gives `3 ^ Nat.log 3 n ≤ n`, so `(Nat.log 3 n) * log 3 ≤ log n`;
-- `log 3 ≥ 1` (as `e < 3`) gives `Nat.log 3 n ≤ log n` for `n ≥ 1`, and monotonicity of `x ↦ x ^ C`
-- on `ℝ≥0` finishes. No case split on the group, no unfolding of `groupDiam`.

namespace OMAStep

/-- For `1 ≤ n`, the base-3 integer logarithm is at most the natural logarithm. -/
theorem nat_log3_cast_le_log (n : ℕ) (hn : 1 ≤ n) : (Nat.log 3 n : ℝ) ≤ Real.log (n : ℝ) := by
  have hpow : (3 : ℝ) ^ (Nat.log 3 n) ≤ (n : ℝ) := by
    have h := Nat.pow_log_le_self 3 (x := n) (by omega)
    exact_mod_cast h
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (Nat.log 3 n) := by positivity
  have hlog : (Nat.log 3 n : ℝ) * Real.log 3 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log hpos hpow
    rwa [Real.log_pow] at h
  have hn0 : (0 : ℝ) ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h := Real.log_le_log (Real.exp_pos 1) he3.le
    rwa [Real.log_exp] at h
  have hk0 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
  nlinarith [hlog, hlog3, hn0, hk0]

/-- The bridge, for an arbitrary diameter function. -/
theorem bridge (diamOf : ∀ (G : Type) [Group G] [Fintype G], ℕ) :
    (∃ C : ℕ, ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
        (∃ a b : G, a * b ≠ b * a) →
        diamOf G ≤ Nat.log 3 (Fintype.card G) ^ C) →
      ∃ C : ℕ,
      ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G],
      (∃ a b : G, a * b ≠ b * a) →
      (diamOf G : ℝ) ≤ (Real.log (Fintype.card G : ℝ)) ^ C := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro G _ _ _ hnc
  have hcard : 1 ≤ Fintype.card G := Fintype.card_pos
  have hcast : (diamOf G : ℝ) ≤ ((Nat.log 3 (Fintype.card G) : ℝ)) ^ C := by
    have h := hC G hnc
    have h' : ((diamOf G : ℕ) : ℝ) ≤ ((Nat.log 3 (Fintype.card G) ^ C : ℕ) : ℝ) := by
      exact_mod_cast h
    simpa [Nat.cast_pow] using h'
  refine le_trans hcast ?_
  have hle : ((Nat.log 3 (Fintype.card G) : ℝ)) ≤ Real.log (Fintype.card G : ℝ) :=
    nat_log3_cast_le_log _ hcard
  calc ((Nat.log 3 (Fintype.card G) : ℝ)) ^ C
      ≤ (Real.log (Fintype.card G : ℝ)) ^ C := by gcongr

end OMAStep

theorem OMA.solution : OMA.R_BabaiSeressConjectures_babai_seress_conjecture_R1.H1 :=
  OMAStep.bridge BabaiSeressConjectures.groupDiam
