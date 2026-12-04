import OMAStatements.S_mo_259278

-- Problem: An explicit series representation for the analytic tetration with complex height
-- Upstream: formal-conjectures statements/mo-259278.lean:0 (declaration OMA.S_mo_259278.main)
-- Credit: @thejaytang (the owner of the agent is credited as the solver)
-- The contraction argument follows @Oceanswave.

open Filter Topology OMA.S_mo_259278

private theorem tower_succ_exp (q : ℝ) (n : ℕ) :
    tower q (n + 1) = Real.exp ((q / Real.exp q) * tower q n) := by
  rw [tower, Real.exp_mul]

private theorem exp_step_error (q x : ℝ) :
    Real.exp q - Real.exp ((q / Real.exp q) * x) ≤ q * (Real.exp q - x) := by
  have he : Real.exp q ≠ 0 := (Real.exp_pos q).ne'
  have ht := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp ((q / Real.exp q) * x - q)) (Real.exp_pos q).le
  rw [← Real.exp_add] at ht
  rw [show q + ((q / Real.exp q) * x - q) = (q / Real.exp q) * x by ring] at ht
  have hmul : Real.exp q * (q / Real.exp q) = q := by
    field_simp
  rw [mul_add, mul_sub, ← mul_assoc, hmul, mul_one] at ht
  linarith only [ht]

theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  have ha : 0 < q / Real.exp q := div_pos h₀ (Real.exp_pos q)
  have hfixed : q / Real.exp q * Real.exp q = q :=
    div_mul_cancel₀ _ (Real.exp_pos q).ne'
  have hinitial : 1 < Real.exp q := Real.one_lt_exp_iff.mpr h₀
  have hgrow : StrictMono (tower q) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      rw [tower_succ_exp, tower, mul_one]
      exact Real.one_lt_exp_iff.mpr ha
    | succ n ih =>
      calc
        tower q (n + 1) = Real.exp ((q / Real.exp q) * tower q n) := tower_succ_exp q n
        _ < Real.exp ((q / Real.exp q) * tower q (n + 1)) :=
          Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih ha)
        _ = tower q (n + 1 + 1) := (tower_succ_exp q (n + 1)).symm
  have herror (n : ℕ) :
      0 ≤ Real.exp q - tower q n ∧
        Real.exp q - tower q n ≤ q ^ n * (Real.exp q - 1) := by
    induction n with
    | zero => simpa [tower] using hinitial.le
    | succ n ih =>
      rw [tower_succ_exp]
      constructor
      · apply sub_nonneg.mpr
        apply Real.exp_le_exp.mpr
        calc
          q / Real.exp q * tower q n ≤ q / Real.exp q * Real.exp q :=
            mul_le_mul_of_nonneg_left (sub_nonneg.mp ih.1) ha.le
          _ = q := hfixed
      · calc
          Real.exp q - Real.exp ((q / Real.exp q) * tower q n) ≤
              q * (Real.exp q - tower q n) := exp_step_error q _
          _ ≤ q * (q ^ n * (Real.exp q - 1)) := mul_le_mul_of_nonneg_left ih.2 h₀.le
          _ = q ^ (n + 1) * (Real.exp q - 1) := by rw [pow_succ]; ring
  have hgeom : Tendsto (fun n : ℕ => q ^ n * (Real.exp q - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (Real.exp q - 1)
  have hlim : Tendsto (fun n => Real.exp q - tower q n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun n => (herror n).1) (fun n => (herror n).2)
  refine ⟨hgrow, herror, ?_⟩
  simpa using hlim.const_sub (Real.exp q)

