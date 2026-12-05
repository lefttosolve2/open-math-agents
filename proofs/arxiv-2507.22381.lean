import OMAStatements.S_arxiv_2507_22381

-- Problem: Interrelation among Solvable Potentials and Extensions of SWKB Quantization Condition
-- Upstream: formal-conjectures statements/arxiv-2507.22381.lean:0 (declaration OMA.S_arxiv_2507_22381.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_22381.main := by
  intro n ω hω
  simp only
  set a : ℝ := Real.sqrt (2 * (n : ℝ) / ω) with ha_def
  have hn_nn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hrad : 0 ≤ 2 * (n : ℝ) / ω := by positivity
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = 2 * (n : ℝ) / ω := by
    rw [ha_def, sq, ← Real.sqrt_mul hrad, Real.sqrt_mul_self hrad]
  have heq : ∀ z : ℝ, Real.sqrt (2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2) =
               ω * Real.sqrt (a ^ 2 - z ^ 2) := by
    intro z
    have h1 : 2 * (n : ℝ) * ω - ω ^ 2 * z ^ 2 = ω ^ 2 * (a ^ 2 - z ^ 2) := by
      rw [ha_sq]; field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg ω), Real.sqrt_sq hω.le]
  rw [intervalIntegral.integral_congr (fun z _ => heq z)]
  rw [intervalIntegral.integral_const_mul]
  by_cases hn : n = 0
  · subst hn
    simp [ha_def]
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ha_pos : 0 < a := by
    rw [ha_def]; exact Real.sqrt_pos.mpr (by positivity)
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hintegrand : ∀ z : ℝ, Real.sqrt (a ^ 2 - z ^ 2) =
      a * Real.sqrt (1 - (a⁻¹ * z) ^ 2) := by
    intro z
    have hh : a ^ 2 - z ^ 2 = a ^ 2 * (1 - (a⁻¹ * z) ^ 2) := by
      field_simp
    rw [hh, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha_nn]
  rw [intervalIntegral.integral_congr (fun z _ => hintegrand z)]
  rw [intervalIntegral.integral_const_mul]
  have ha_inv_ne : a⁻¹ ≠ 0 := inv_ne_zero ha_ne
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sqrt (1 - x^2)) ha_inv_ne]
  have hm1 : a⁻¹ * (-a) = -1 := by field_simp
  have h1 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha_ne
  rw [hm1, h1]
  rw [integral_sqrt_one_sub_sq]
  rw [inv_inv]
  simp only [smul_eq_mul]
  have heq2 : ω * (a * (a * (Real.pi / 2))) = ω * a^2 * (Real.pi / 2) := by ring
  rw [heq2, ha_sq]
  field_simp
