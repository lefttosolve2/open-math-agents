import OMAStatements.S_mo_386490

open OMA.S_mo_386490 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_386490.main := by
  intro p hp
  let f := fun x : ℝ => min |x| 1
  let μ := Measure.dirac (1/2:ℝ)
  let ν := Measure.dirac (0:ℝ)
  have hp0 : 0 < p := by linarith
  have hpow : 1/p ≤ 1 := (div_le_iff₀ hp0).mpr (by linarith)
  have hf : Continuous f := continuous_abs.min continuous_const
  refine ⟨μ,ν,f,inferInstance,inferInstance,?_,integrable_dirac (by simp),
    integrable_dirac (by simp),?_⟩
  · intro x y
    have hlip : |f x-f y| ≤ dist x y := by
      have h := abs_min_sub_min_le_max |x| (1:ℝ) |y| 1
      simp only [sub_self, abs_zero] at h
      rw [Real.dist_eq]
      exact h.trans (max_le (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _))
    have hb (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 :=
      ⟨le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩
    by_cases h : dist x y ≤ 1
    · apply hlip.trans
      nth_rw 1 [← Real.rpow_one (dist x y)]
      exact Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h (by positivity) hpow
    · have he : |f x-f y| ≤ 1 := abs_le.mpr
        ⟨by linarith [(hb x).1,(hb y).2],by linarith [(hb x).2,(hb y).1]⟩
      exact he.trans (Real.one_le_rpow (le_of_not_ge h) (by positivity))
  · let γ := Measure.dirac ((1/2:ℝ), (0:ℝ))
    have hm : γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν := by simp [γ,μ,ν]
    have hw : WpPow p μ ν ≤
        ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂γ :=
      (iInf_le _ γ).trans (iInf_le _ hm)
    rw [show γ = Measure.dirac ((1/2:ℝ),(0:ℝ)) from rfl,lintegral_dirac] at hw
    refine hw.trans_lt ?_
    dsimp [μ,ν]
    rw [integral_dirac,integral_dirac]
    simp only [f,Real.dist_eq,sub_zero,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      abs_zero, min_eq_left (by norm_num : (1/2:ℝ) ≤ 1),min_eq_left zero_le_one]
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1/2)).mpr
    nth_rw 2 [← Real.rpow_one (1/2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp
