import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_R1

theorem OMA.solution : OMA.R_ErdosUlamProblem_erdos_ulam_problem_R1.H1 := by
  intro k T hk box
  let s := Real.sqrt (k : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hk)
  apply Metric.dense_iff.mpr
  intro X ε hε
  have bounds (l r : ℝ) (h : l < r) :
      ∃ a b : ℚ, l < a ∧ a < b ∧ (b : ℝ) < r := by
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn h
    obtain ⟨b, hab, hb⟩ := exists_rat_btwn ha'
    exact ⟨a, b, ha, by exact_mod_cast hab, hb⟩
  obtain ⟨a, b, ha, hab, hb⟩ :=
    bounds (X 0 - ε / 2) (X 0 + ε / 2) (by linarith)
  obtain ⟨c, d, hc, hcd, hd⟩ :=
    bounds ((X 1 - ε / 2) / s) ((X 1 + ε / 2) / s) ((div_lt_div_iff_of_pos_right hs).2 (by linarith))
  obtain ⟨p, hp, hpa, hpb, hpc, hpd⟩ := box a b c d hab hcd
  let Y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ) * s]
  have h₀ : Y 0 = (p.1 : ℝ) := rfl
  have h₁ : Y 1 = (p.2 : ℝ) * s := rfl
  refine ⟨Y, ?_, p, hp, h₀, h₁⟩
  change dist Y X < ε
  have xlo := ha.trans (show (a : ℝ) < p.1 by exact_mod_cast hpa)
  have xhi := (show (p.1 : ℝ) < b by exact_mod_cast hpb).trans hb
  have ylo := (div_lt_iff₀ hs).mp (hc.trans (show (c : ℝ) < p.2 by exact_mod_cast hpc))
  have yhi := (lt_div_iff₀ hs).mp ((show (p.2 : ℝ) < d by exact_mod_cast hpd).trans hd)
  have close (x y : ℝ) (lo : y - ε / 2 < x) (hi : x < y + ε / 2) :
      dist x y ^ 2 < (ε / 2) ^ 2 := by
    rw [Real.dist_eq]
    apply (sq_lt_sq' (by linarith [abs_nonneg (x-y)]) (abs_lt.mpr ⟨by linarith, by linarith⟩))
  have xclose := close _ _ xlo xhi
  have yclose := close _ _ ylo yhi
  have e := EuclideanSpace.dist_sq_eq Y X
  rw [Fin.sum_univ_two, h₀, h₁] at e
  nlinarith [sq_nonneg (ε / 2)]
