import OMAStatements.S_mo_129506
open OMA.S_mo_129506
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_129506.main := by
  intro Ω _ P _ α X f T hT h
  have ht : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have hexp (s : ℝ) (hs : 0 < s) :
      P.real {ω | Real.exp s < f (X (T / 2) ω)} = Real.exp (s * (-α)) * s := by
    have hs' : 1 < Real.exp s := by simpa using Real.exp_lt_exp.mpr hs
    simpa only [Real.rpow_def_of_pos (Real.exp_pos s), Real.log_exp] using h (T / 2) ht (Real.exp s) hs'
  have hc : ContinuousAt (fun s : ℝ => Real.exp (s * (-α)) * s) 0 := by
    fun_prop
  have hb : ∀ᶠ s in nhds (0 : ℝ), Real.exp (s * (-α)) * s < Real.exp (-α) := by
    apply hc.eventually_lt continuousAt_const
    simpa using Real.exp_pos (-α)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hb
  let s : ℝ := min ε 1 / 2
  have hs : 0 < s := half_pos (lt_min hε zero_lt_one)
  have hsε : s < ε := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_left _ _)
  have hs1 : s < 1 := (half_lt_self (lt_min hε zero_lt_one)).trans_le (min_le_right _ _)
  have hsmall : Real.exp (s * (-α)) * s < Real.exp (-α) := by
    apply hball
    simpa [Real.dist_eq, abs_of_pos hs] using hsε
  have hm :
      P.real {ω | Real.exp 1 < f (X (T / 2) ω)} ≤
        P.real {ω | Real.exp s < f (X (T / 2) ω)} := by
    refine measureReal_mono ?_ (measure_ne_top P _)
    intro ω hω
    exact (Real.exp_lt_exp.mpr hs1).trans hω
  rw [hexp 1 zero_lt_one, hexp s hs, one_mul, mul_one] at hm
  exact hsmall.not_ge hm
