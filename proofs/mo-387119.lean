import OMAStatements.S_mo_387119

open Filter Topology Complex

theorem OMA.solution : type_of% @OMA.S_mo_387119.main := by
  refine ⟨fun z => Complex.exp (-z ^ 2), by fun_prop, ?_, ?_⟩
  · intro t n
    by_cases hn : n = 0
    · subst n
      have hzero : (fun x : ℝ => ‖Complex.exp (-((x : ℂ) + (t : ℂ) * I) ^ 2)‖ *
          (0 : ℝ) ^ x) =ᶠ[atTop] (fun _ => 0) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        simp [Real.zero_rpow hx.ne']
      simpa using (tendsto_const_nhds (x := (0 : ℝ))).congr' hzero.symm
    have hfn : (fun x : ℝ => ‖Complex.exp (-((x : ℂ) + (t : ℂ) * I) ^ 2)‖ * (n : ℝ) ^ x) =
        fun x => Real.exp (t ^ 2 - x ^ 2 + x * Real.log n) := by
      funext x
      rw [Complex.norm_exp, Real.rpow_def_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn), ← Real.exp_add]
      congr 1
      simp [pow_two, Complex.mul_re, Complex.mul_im]
      ring
    rw [hfn]
    apply Real.tendsto_exp_atBot.comp
    refine tendsto_atBot.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop (Real.log n + 1), eventually_ge_atTop (0 : ℝ),
      eventually_ge_atTop (t ^ 2 - b)] with x hx hx0 hb
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  · intro σ
    exact ⟨((σ + 1 : ℝ) : ℂ), by simp, Complex.exp_ne_zero _⟩
