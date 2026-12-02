import OMAStatements.S_mo_314180

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_314180.main := by
  rintro ⟨f, hf, hfq⟩
  have ha : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ha
  have hfin := hf.continuousAt.tendsto.comp hb
  have hl (n : ℕ) : (n : ℝ) + 1 ≤ f (1 / ((n : ℝ) + 1)) := by
    have he := hfq ((n : ℤ) + 1) 1 (by omega) isCoprime_one_right
    push_cast at he
    rw [he]
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    nlinarith
  have hinf := tendsto_atTop_mono hl ha
  exact not_tendsto_atTop_of_tendsto_nhds hfin hinf
