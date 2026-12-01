import OMAStatements.S_mo_114493

open OMA.S_mo_114493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  let f : Fin 1 → (Fin 2 → ℂ) → ℂ := fun _ z => 1 - z 0
  have coord (z : Fin 2 → ℂ) (hz : z ∈ Metric.ball 0 1) : ‖z 0‖ < 1 :=
    lt_of_le_of_lt (norm_le_pi_norm z 0) (mem_ball_zero_iff.mp hz)
  have hf (i : Fin 1) : BddHol (f i) := by
    constructor
    · dsimp only [f]; fun_prop
    · refine ⟨2, fun z hz => ?_⟩
      have hh := norm_sub_le (1 : ℂ) (z 0)
      rw [norm_one] at hh
      change ‖1 - z 0‖ ≤ 2
      linarith [coord z hz]
  have hn (z : Fin 2 → ℂ) (hz : z ∈ Metric.ball 0 1) : ∃ i, f i z ≠ 0 := by
    refine ⟨0, sub_ne_zero.mpr ?_⟩
    intro he
    have hh := coord z hz
    rw [← he, norm_one] at hh
    exact lt_irrefl _ hh
  obtain ⟨g, hg, hfg⟩ := h 2 (by decide) 1 f hf hn
  obtain ⟨M, hM⟩ := (hg 0).2
  let D := |M| + 2
  have hD : 1 < D := by dsimp [D]; linarith [abs_nonneg M]
  have hDp : 0 < D := by linarith
  let t := 1 / D
  have ht : 0 < t := one_div_pos.mpr hDp
  have ht' : t < 1 := (div_lt_one hDp).mpr hD
  let z : Fin 2 → ℂ := fun _ => ((1 - t : ℝ) : ℂ)
  have hz : z ∈ Metric.ball 0 1 := by
    rw [mem_ball_zero_iff]
    dsimp only [z]
    rw [pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    linarith
  have he := hfg z hz
  rw [Fin.sum_univ_one] at he
  have hs : 1 - z 0 = (t : ℂ) := by simp [z]
  change (1 - z 0) * g 0 z = 1 at he
  rw [hs] at he
  have hnrm := congrArg norm he
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_one] at hnrm
  dsimp only [t] at hnrm
  field_simp [ne_of_gt hDp] at hnrm
  have hb := hM z hz
  dsimp [D] at hnrm
  linarith [le_abs_self M]
